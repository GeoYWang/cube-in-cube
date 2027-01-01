// engine.cpp -- searches for a certificate (NOT trusted: everything it writes is verified by checker.cpp).
//
// Lagrangian branch and bound.   Unknown U in R^{n x m}, U^T U = I, sum_i c_i |U_ji| <= T for every row j, U in a box B.
// For every symmetric Lam and omega>=0:   tr Lam + omega*need = sum_j [ u_j Lam u_j^T ] + omega*need <= sum_j M_j ,
//   M_j = max { u Lam u^T + omega*min(cap,T-|u|_c) : u in B_j, |u|_c <= T }.
// A box with  D(Lam,omega) = tr Lam + omega*need - sum_j M_j > 0  contains no solution.  M_j is attained at a finite list of points when
//   Lam_ii >= 0  and  |Lam_ik| <= (Lam_ii c_k/c_i + Lam_kk c_i/c_k)/2   (convexity along the edge directions), see oracle().
// (Lam,omega) is found by column generation (dual = distribution of points per row with second moment I).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <string>
#include <chrono>
#include <algorithm>
#include <cstdint>
#include <csignal>
using std::vector;
static const int MM=8, NN=10, RR=48;
static double PEN=10.0; static const double TOLD=1e-6; static int NORM=0; static double SM[16]; static int M,H,n,m,d,typ; static double T,need,cap; static double c[MM];
static int pi_[64],pk_[64],pid[MM][MM];
static int NK=0; static double KW[64],KV[64];   // type 2 with NK>0: the reward of a row is -P(|u|_c), P piecewise linear and nondecreasing with nodes (KW,KV)
static inline double Pn(double w){ if(w<=KW[0])return KV[0]; if(w>=KW[NK-1])return KV[NK-1]; int a=0; while(w>KW[a+1])a++; return KV[a]+(w-KW[a])*(KV[a+1]-KV[a])/(KW[a+1]-KW[a]); }
static inline double Pinv(double y){ if(y>=KV[NK-1])return 1e9; if(y<KV[0])return -1; int a=NK-2; while(KV[a]>y)a--; return KW[a]+(KV[a+1]>KV[a]?(y-KV[a])*(KW[a+1]-KW[a])/(KV[a+1]-KV[a]):0); }  // largest w with P(w)<=y
static inline double sfun(double w){ return NK? -Pn(w) : std::min(cap,T-w); }
static volatile sig_atomic_t stopf=0; static void onsig(int){stopf=1;}
struct Pt{ double u[MM]; double s; };
static double FB[MM][MM+1]; static bool KEEP=false;        // s = min(cap,T-|u|_c) (type 2)
// ---------- oracle: exact maximum over the candidate vertices
static double oracle(const double L[MM][MM],double om,const double*l,const double*h,double*ub,double thr=1e300){
  double best=-1e300; double cd[MM][3]; int nc[MM];
  for(int i=0;i<m;i++){ nc[i]=0; cd[i][nc[i]++]=l[i]; if(h[i]>l[i]) cd[i][nc[i]++]=h[i]; if(l[i]<0&&h[i]>0) cd[i][nc[i]++]=0.0; }
  double S[MM+1],Q[MM+1],G[MM+1][MM]; double v[MM]; int ix[MM];
  for(int f=0;f<m;f++){ double bf=-1e300; double*uf=FB[f];
    int o[MM],k=0; for(int i=0;i<m;i++) if(i!=f) o[k++]=i;
    int lev=0; S[0]=0;Q[0]=0; for(int i=0;i<m;i++)G[0][i]=0; ix[0]=0;
    while(lev>=0){
      if(lev==m-1){ // free coordinate f
        double r=(T-S[lev])/c[f]; double a=std::max(l[f],-r),b=std::min(h[f],r);
        if(a<=b){ double gf=G[lev][f],q0=Q[lev];
          auto tryv=[&](double x){ double val=q0+x*(L[f][f]*x+gf); if(om>0) val+=om*sfun(S[lev]+c[f]*fabs(x)); if(KEEP&&val>bf){bf=val; for(int i=0;i<m-1;i++)uf[o[i]]=v[o[i]]; uf[f]=x; uf[m]=val;} if(val>best){best=val; for(int i=0;i<m-1;i++)ub[o[i]]=v[o[i]]; ub[f]=x;} };
          
          tryv(a); if(b>a)tryv(b);
          if(om>0){ if(a<0&&b>0)tryv(0.0); if(NK){ for(int kn=1;kn+1<NK;kn++){ double r2=(KW[kn]-S[lev])/c[f]; if(r2>0){ if(r2>a&&r2<b)tryv(r2); if(-r2>a&&-r2<b)tryv(-r2); } } } else { double r2=(T-cap-S[lev])/c[f]; if(r2>0){ if(r2>a&&r2<b)tryv(r2); if(-r2>a&&-r2<b)tryv(-r2); } } } }
        if(best>thr) return best;
        lev--; continue; }
      int i=o[lev]; if(ix[lev]>=nc[i]){ lev--; continue; }
      double x=cd[i][ix[lev]++]; double s=S[lev]+c[i]*fabs(x); if(s>T) continue;
      v[i]=x; S[lev+1]=s; Q[lev+1]=Q[lev]+x*(L[i][i]*x+G[lev][i]);
      for(int t=lev+1;t<m-1;t++) G[lev+1][o[t]]=G[lev][o[t]]+2*L[o[t]][i]*x; G[lev+1][f]=G[lev][f]+2*L[f][i]*x;
      lev++; ix[lev]=0; }
  }
  return best; }
static double FBS[NN][MM][MM+1];
// ---------- master problem (dense revised simplex)
struct Col{ double a[RR]; double cost; int row; Pt p; };   // row>=0: point of row j;  -1: auxiliary
struct Master{
  int R; vector<Col> C; int bas[RR]; double Bi[RR][RR],xb[RR],y[RR]; vector<char> inb; long piv=0;
  void colpoint(Col&q,int j,const Pt&p){ for(int r=0;r<R;r++)q.a[r]=0; for(int t=0;t<d;t++) q.a[t]=(pi_[t]==pk_[t]?1.0:2.0)*p.u[pi_[t]]*p.u[pk_[t]]*(pi_[t]==pk_[t]?1.0:0.5); q.a[d+j]=1; if(typ==1)q.a[d+n+j]=p.s; q.cost=typ==2?-p.s:0;q.row=j;q.p=p; }
  // rows t<d : sum E[u_i u_k] (>= 1 on the diagonal through a free surplus, = 0 off the diagonal up to convexity columns);  dual variable for (ik), i<k is 2*Lam_ik
  int is0=0; void init(){ R=d+n+(typ==1?n:0); C.clear(); 
    for(int i=0;i<m;i++){ Col q; memset(&q,0,sizeof q); q.a[pid[i][i]]=1;q.cost=PEN;q.row=-1;C.push_back(q); q.a[pid[i][i]]=-1;q.cost=0;C.push_back(q); }
    for(int t=0;t<d;t++) if(pi_[t]!=pk_[t]) for(int s=0;s<2;s++){ Col q; memset(&q,0,sizeof q); int i=pi_[t],k=pk_[t]; q.a[t]=s?-1:1; q.a[pid[i][i]]=-c[k]/c[i]; q.a[pid[k][k]]=-c[i]/c[k]; q.cost=0;q.row=-1; C.push_back(q); }
    is0=(int)C.size(); if(typ==1){ Col q; memset(&q,0,sizeof q); for(int j=0;j<n;j++)q.a[d+n+j]=NORM?-SM[j]:-1; q.cost=-1;q.row=-1;C.push_back(q); for(int j=0;j<n;j++){ memset(&q,0,sizeof q); q.a[d+n+j]=-1;q.cost=0;q.row=-1;C.push_back(q);} } }
  // dual feasibility of the pair columns: +-y_t - (c_k/c_i) y_ii - (c_i/c_k) y_kk <= 0  <=>  |2 Lam_ik| <= Lam_ii c_k/c_i + Lam_kk c_i/c_k
  bool factor(){ double A[RR][2*RR]; for(int r=0;r<R;r++){ for(int k=0;k<R;k++){A[r][k]=C[bas[k]].a[r];A[r][R+k]=r==k;} }
    for(int k=0;k<R;k++){ int p=k; for(int r=k+1;r<R;r++) if(fabs(A[r][k])>fabs(A[p][k]))p=r; if(fabs(A[p][k])<1e-11)return false; if(p!=k) for(int q=0;q<2*R;q++)std::swap(A[p][q],A[k][q]); double iv=1/A[k][k]; for(int q=k;q<2*R;q++)A[k][q]*=iv; for(int r=0;r<R;r++) if(r!=k&&A[r][k]!=0){ double f=A[r][k]; for(int q=k;q<2*R;q++)A[r][q]-=f*A[k][q]; } }
    for(int r=0;r<R;r++)for(int k=0;k<R;k++)Bi[r][k]=A[r][R+k]; return true; }
  double b(int r){ if(r<d) return pi_[r]==pk_[r]?1.0:0.0; if(r<d+n) return 1.0; return 0.0; }
  void primal(){ for(int r=0;r<R;r++){ double s=0; for(int k=0;k<R;k++) s+=Bi[r][k]*b(k); xb[r]=s; } }
  void duals(){ for(int k=0;k<R;k++){ double s=0; for(int r=0;r<R;r++) s+=C[bas[r]].cost*Bi[r][k]; y[k]=s; } }
  void start(const int*first){ // first[j]: column index of a point of row j
    double res[RR]; for(int r=0;r<R;r++)res[r]=b(r); for(int j=0;j<n;j++){ bas[d+j]=first[j]; for(int r=0;r<R;r++)res[r]-=C[first[j]].a[r]; }
    int off=2*m; double add[MM]; for(int i=0;i<m;i++)add[i]=0;
    int cc=off; for(int t=0;t<d;t++) if(pi_[t]!=pk_[t]){ int s=res[t]<0; bas[t]=cc+s; int i=pi_[t],k=pk_[t]; add[i]+=fabs(res[t])*c[k]/c[i]; add[k]+=fabs(res[t])*c[i]/c[k]; cc+=2; }
    for(int i=0;i<m;i++){ double r=res[pid[i][i]]+add[i]; bas[pid[i][i]]=2*i+(r<0); }
    if(typ==1) for(int j=0;j<n;j++) bas[d+n+j]=is0+1+j;
    inb.assign(C.size(),0); for(int r=0;r<R;r++)inb[bas[r]]=1; factor(); primal(); duals(); }
  double obj(){ double s=0; for(int r=0;r<R;r++) s+=C[bas[r]].cost*xb[r]; return s; }
  // simplex until no column of the pool prices out;  returns false on numerical trouble
  bool solve(int maxit){ int since=0; for(int it=0;it<maxit;it++){
      double bestrc=-1e-9; int e=-1; for(size_t q=0;q<C.size();q++) if(!inb[q]){ double z=C[q].cost; const double*a=C[q].a; for(int r=0;r<R;r++) z-=y[r]*a[r]; if(z<bestrc){bestrc=z;e=(int)q;} }
      if(e<0) return true;
      double w[RR]; for(int r=0;r<R;r++){ double s=0; for(int k=0;k<R;k++) s+=Bi[r][k]*C[e].a[k]; w[r]=s; }
      double th=1e300; int lv=-1; for(int r=0;r<R;r++) if(w[r]>1e-9){ double q=std::max(xb[r],0.0)/w[r]; if(q<th-1e-13||(q<th+1e-13&&lv>=0&&w[r]>w[lv])){th=q;lv=r;} }
      if(lv<0) return false;
      double pvt=w[lv]; for(int k=0;k<R;k++) Bi[lv][k]/=pvt; for(int r=0;r<R;r++) if(r!=lv&&w[r]!=0){ double f=w[r]; for(int k=0;k<R;k++) Bi[r][k]-=f*Bi[lv][k]; xb[r]-=f*th; } xb[lv]=th;
      for(int k=0;k<R;k++) y[k]+=bestrc*Bi[lv][k];
      inb[bas[lv]]=0; inb[e]=1; bas[lv]=e; piv++;
      if(++since>=60){ since=0; if(!factor())return false; primal(); duals(); } }
    return true; }
};
// ---------- bound propagation (outward rounding to the grid 2^-24 plus one step)
static const double GR=16777216.0; static inline double gdn(double x){ return (std::floor(x*GR)-1)/GR; } static inline double gup(double x){ return (std::ceil(x*GR)+1)/GR; }
static vector<int> dq,dp,oa,ob; 
static bool fbbt(double*lo,double*hi,int rounds){
  const int N=n*m; const double MINC=1.0/16384,e=1e-12; double mn[NN*MM],mx[NN*MM],S[NN];
  auto setl=[&](int q,double v,double&ch){ v=gdn(v); if(v>lo[q]+MINC){ch+=v-lo[q];lo[q]=v;} };
  auto seth=[&](int q,double v,double&ch){ v=gup(v); if(v<hi[q]-MINC){ch+=hi[q]-v;hi[q]=v;} };
  auto upd=[&](int q){ mx[q]=std::max(fabs(lo[q]),fabs(hi[q])); mn[q]=(lo[q]<0&&hi[q]>0)?0.0:std::min(fabs(lo[q]),fabs(hi[q])); };
  for(int it=0;it<rounds;it++){ double ch=0; for(int q=0;q<N;q++){ if(lo[q]>hi[q])return false; upd(q); }
    double tot=0; for(int j=0;j<n;j++){ double s=0; for(int i=0;i<m;i++) s+=c[i]*mn[j*m+i]; S[j]=s; if(s>T+e)return false; if(typ==2) tot+=sfun(s); }
    if(typ==2&&tot<need-e) return false;
    for(int j=0;j<n;j++){ double Tj=T; if(typ==2){ if(NK){ double y=-(need-(tot-sfun(S[j]))); Tj=std::min(T,Pinv(y+1e-12)); } else Tj=T-std::max(0.0,need-(tot-std::min(cap,T-S[j]))); } double s=S[j],s2=0; for(int i=0;i<m;i++) s2+=mn[j*m+i]*mn[j*m+i]; if(s>Tj+e||s2>1+e)return false;
      for(int i=0;i<m;i++){ int q=j*m+i; double b=std::min((Tj-s)/c[i]+mn[q],std::sqrt(std::max(0.0,1-s2+mn[q]*mn[q]))); seth(q,b+e,ch); setl(q,-b-e,ch); if(lo[q]>hi[q])return false; } }
    for(size_t t=0;t<dq.size();t++){ int q=dq[t],p=dp[t]; double v=std::max(lo[q],-hi[q]); if(v>lo[p]){ if(v>lo[p]+MINC)ch+=v-lo[p]; lo[p]=v; } if(hi[q]>hi[p])hi[q]=hi[p]; if(lo[q]<-hi[p])lo[q]=-hi[p]; }
    for(size_t t=0;t<oa.size();t++){ int a=oa[t],b=ob[t]; if(lo[b]>lo[a])lo[a]=lo[b]; if(hi[a]<hi[b])hi[b]=hi[a]; }
    for(int q=0;q<N;q++){ if(lo[q]>hi[q])return false; upd(q); }
    for(int i=0;i<m;i++){ double s=0,SS=0; for(int j=0;j<n;j++){ s+=mn[j*m+i]*mn[j*m+i]; SS+=mx[j*m+i]*mx[j*m+i]; } if(s>1+e||SS<1-e)return false;
      for(int j=0;j<n;j++){ int q=j*m+i; double b=std::sqrt(std::max(0.0,1-s+mn[q]*mn[q])); seth(q,b+e,ch); setl(q,-b-e,ch);
        double l2=1-(SS-mx[q]*mx[q])-e; if(l2>1e-6){ double r=std::sqrt(l2)-e; if(hi[q]<r) seth(q,-r,ch); if(lo[q]>-r) setl(q,r,ch); } if(lo[q]>hi[q])return false; } }
    for(int p=0;p<m;p++) for(int q=p+1;q<m;q++){ double sl=0,su=0,pl[NN],pu[NN];
      for(int j=0;j<n;j++){ int a=j*m+p,b=j*m+q; double v1=lo[a]*lo[b],v2=lo[a]*hi[b],v3=hi[a]*lo[b],v4=hi[a]*hi[b]; pl[j]=std::min(std::min(v1,v2),std::min(v3,v4)); pu[j]=std::max(std::max(v1,v2),std::max(v3,v4)); sl+=pl[j];su+=pu[j]; }
      if(sl>e||su<-e)return false;
      for(int j=0;j<n;j++){ double ql=std::max(pl[j],-(su-pu[j])-e),qu=std::min(pu[j],-(sl-pl[j])+e); if(ql>qu+e)return false;
        for(int k=0;k<2;k++){ int u=j*m+(k?q:p),v=j*m+(k?p:q); if(lo[v]>1e-3||hi[v]<-1e-3){ double d1=ql/lo[v],d2=ql/hi[v],d3=qu/lo[v],d4=qu/hi[v]; setl(u,std::min(std::min(d1,d2),std::min(d3,d4))-1e-9,ch); seth(u,std::max(std::max(d1,d2),std::max(d3,d4))+1e-9,ch); if(lo[u]>hi[u])return false; } } } }
    if(ch<1e-2)break; }
  for(int q=0;q<N;q++) if(lo[q]>hi[q])return false; return true; }

// ---------- row rule: box in which, for every U, one elimination of the active row i gains >= 1  (P: nodes PT, values PV in the scale of column norms)
static int RK=0; static double RLAM,RS,RHO,PT[64],PV[64],PMS,CU[MM]; static long nrow_=0;
static inline double Pt_(double z){ if(z<=0) return PV[0]; if(z>=1) return PV[RK-1]; int a=0; while(z>PT[a+1]) a++; return PV[a]+(z-PT[a])*(PV[a+1]-PV[a])/(PT[a+1]-PT[a]); }
static double mindrop(double g0,double g1,double d){ if(d<=0) return 0; double m=std::min(Pt_(g0)-Pt_(g0-d),Pt_(g1)-Pt_(g1-d)); for(int k=0;k<RK;k++){ if(PT[k]>g0&&PT[k]<g1) m=std::min(m,Pt_(PT[k])-Pt_(PT[k]-d)); double z=PT[k]+d; if(z>g0&&z<g1) m=std::min(m,Pt_(z)-Pt_(PT[k])); } return m; }
static bool goodrow(const double*lo,const double*hi,int i){
  static const double E=1e-9; double a[NN],b[NN],r0[NN],r1[NN]; const double t=RS*sqrt(0.5);
  for(int j=0;j<n;j++){ double sm=0,bg=0; for(int v=0;v<m;v++){ double l=lo[j*m+v],h=hi[j*m+v],B=std::max(fabs(l),fabs(h)),S=(l<0&&h>0)?0.0:std::min(fabs(l),fabs(h)); if(v==i){a[j]=RS*S;b[j]=std::min(1.0,RS*B);} else {sm+=c[v]*S;bg+=CU[v]*B;} } r0[j]=RS*sm; r1[j]=std::min(RS*bg,1-a[j]); if(r1[j]<r0[j]) r1[j]=r0[j]; }
  int C[NN],nC=0; for(int j=0;j<n;j++) if(b[j]>0.2) C[nC++]=j;
  auto tail=[&](int l,int k,double V){ double s1=0; for(int r=0;r<n;r++) if(r!=l&&r!=k) s1+=mindrop(std::min(1.0,r0[r]+a[r]),std::min(1.0,r1[r]+b[r]),a[r]*(1-V)); double q=RLAM-b[k]*b[k]-(l>=0?b[l]*b[l]:0); double s2=q>0?PMS*(1-V)*sqrt(q):0; return std::max(s1,s2); };
  for(int x=0;x<nC;x++){ int k=C[x]; { double V=r1[k]/(RS+a[k]); if(V<1-E&&Pt_(r0[k]+a[k])+tail(-1,k,V)>=1+E) return true; }
    for(int y=0;y<nC;y++) if(y!=x){ int l=C[y]; if(a[l]>=t-RHO&&a[k]>=t-RHO&&b[l]<=t+RHO&&b[k]<=t+RHO) return true; if(b[l]*b[l]>RLAM-1e-3) continue; double hl=sqrt(RLAM-b[l]*b[l]); double V=(r1[k]+r1[l]*b[l]/hl)/(hl+a[k]); if(!(V<1-E)) continue;
      double Qk=Pt_(r0[k]+a[k]), tl=tail(l,k,V); if(Qk+tl+PV[RK-1]-PV[0]<1) continue; double need_=1+E-Qk-tl;                     // need P(R+x)-P(R s/h) >= need_ on the (x,R) rectangle of column l
      const int G1=6; bool ok=true; for(int u=0;u<G1&&ok;u++) for(int v=0;v<G1&&ok;v++){ double x0=a[l]+(b[l]-a[l])*u/G1,x1=a[l]+(b[l]-a[l])*(u+1)/G1,q0=r0[l]+(r1[l]-r0[l])*v/G1,q1=std::min(r0[l]+(r1[l]-r0[l])*(v+1)/G1,1-x0); if(q0>1-x0+1e-12) continue; double z=q1*RS/sqrt(RLAM-x1*x1); if(z>1) {ok=false;break;} if(Pt_(std::min(1.0,q0+x0))-Pt_(z)<need_) ok=false; }
      if(ok) return true; } }
  return false; }

struct Node{ double lo[NN*MM],hi[NN*MM]; vector<std::pair<int,Pt>> pool; double L[MM][MM],om[NN]; int dep; };
static double slackval(const double*u){ double s=0; for(int i=0;i<m;i++)s+=c[i]*fabs(u[i]); return NK? -Pn(s) : std::max(0.0,std::min(cap,T-s)); }
int main(int argc,char**argv){
  // lag problem.bin tlim worker nworkers splitdepth shave clip logfile|- [maxnodes] [rule]
  FILE*f=fopen(argv[1],"rb"); if(!f){perror(argv[1]);return 2;} int hd[24]; if(fread(hd,4,24,f)!=24)return 2; M=hd[0];H=hd[1];n=hd[2];m=hd[3];typ=hd[4]; int nd=hd[5],no=hd[6],nb=hd[7],ng=hd[8],ngi=hd[9]; int N=n*m; d=m*(m+1)/2;
  double D3[4]; if(fread(D3,8,4,f)!=4)return 2; T=D3[0];need=D3[1];cap=D3[2]; vector<double> cv(m),lo0(N),hi0(N),bl((size_t)nb*N),bh((size_t)nb*N),gw(ngi),gt(ng); vector<int> gp(ng+1),gi(ngi); dq.resize(nd);dp.resize(nd);oa.resize(no);ob.resize(no);
  auto rdd=[&](vector<double>&v){ if(v.size()&&fread(v.data(),8,v.size(),f)!=v.size())exit(2); }; auto rdi=[&](vector<int>&v){ if(v.size()&&fread(v.data(),4,v.size(),f)!=v.size())exit(2); };
  rdd(cv);rdd(lo0);rdd(hi0);rdd(bl);rdd(bh);rdi(dq);rdi(dp);rdi(oa);rdi(ob);rdi(gp);rdi(gi);rdd(gw);rdd(gt); NK=hd[10]; if(NK){ if(fread(KW,8,NK,f)!=(size_t)NK||fread(KV,8,NK,f)!=(size_t)NK)return 2; } RK=hd[11]; if(RK){ double z3[3]; if(fread(z3,8,3,f)!=3||fread(PT,8,RK,f)!=(size_t)RK||fread(PV,8,RK,f)!=(size_t)RK) return 2; RLAM=z3[0];RHO=z3[1];RS=sqrt(RLAM); for(int v=0;v<m;v++) CU[v]=v<M?1.0:sqrt(1-1/RLAM)+1e-15; PMS=1e9; for(int z=0;z+1<RK;z++) PMS=std::min(PMS,(PV[z+1]-PV[z])/(PT[z+1]-PT[z])); } fclose(f); for(int i=0;i<m;i++)c[i]=cv[i]; if(typ==1) cap=2*T;
  { int t=0; for(int i=0;i<m;i++)for(int k=i;k<m;k++){pi_[t]=i;pk_[t]=k;pid[i][k]=pid[k][i]=t++;} }
  double tlim=atof(argv[2]); int wk=atoi(argv[3]),nw=atoi(argv[4]),sd=atoi(argv[5]); int shave=atoi(argv[6]); double clip=atof(argv[7]); FILE*lg=std::string(argv[8])=="-"?nullptr:fopen(argv[8],"wb"); if(lg) setvbuf(lg,nullptr,_IOFBF,1<<22); long maxn=argc>9?atol(argv[9]):(1L<<60); int rule=argc>10?atoi(argv[10]):0; double shf=argc>11?atof(argv[11]):0.25; int fbr=argc>12?atoi(argv[12]):4; int maxround=argc>13?atoi(argv[13]):60; double gaptol=argc>14?atof(argv[14]):0.05; if(argc>15) PEN=atof(argv[15]); if(argc>16) NORM=atoi(argv[16]);
  FILE*db=getenv("DBG")?fopen(getenv("DBG"),"wb"):nullptr; long dbk=getenv("DBK")?atol(getenv("DBK")):100;
  signal(SIGTERM,onsig);signal(SIGINT,onsig);
  vector<Node> st; Node root; memcpy(root.lo,lo0.data(),8*N);memcpy(root.hi,hi0.data(),8*N); memset(root.L,0,sizeof root.L); for(int i=0;i<m;i++)root.L[i][i]=1; for(int j=0;j<NN;j++)root.om[j]=typ==2?1.0:1.0/n; root.dep=0; st.push_back(root);
  long nodes=0,leaf=0,quick=0,nfb=0,loc=0,blk=0,bad=0,skip=0,cnt=0,maxd=0,norc=0,nround=0,nshv=0,trouble=0,piv=0; double prog=0,minm=1e9; auto t0=std::chrono::steady_clock::now(); auto el=[&]{return std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();}; double lastp=0; bool timed=false;
  Master mp; double u[MM];
  auto certify=[&](Node&nd,const double L[MM][MM],const double*om,double D){ leaf++; minm=std::min(minm,D); prog+=ldexp(1.0,-nd.dep); if(lg){ int8_t k=1; fwrite(&k,1,1,lg); for(int t=0;t<d;t++) fwrite(&L[pi_[t]][pk_[t]],8,1,lg); fwrite(om,8,n,lg);} if(db&&leaf%dbk==0){ double dd=nd.dep; fwrite(&dd,8,1,db);fwrite(&D,8,1,db);fwrite(nd.lo,8,N,db);fwrite(nd.hi,8,N,db);} };
  while(!st.empty()){
    if(stopf||nodes>=maxn||((nodes&15)==0&&el()>tlim)){timed=true;break;}
    if(el()-lastp>60){lastp=el();printf("{\"sec\":%.0f,\"nodes\":%ld,\"leaf\":%ld,\"loc\":%ld,\"rowx\":%ld,\"blk\":%ld,\"bad\":%ld,\"stack\":%zu,\"prog\":%.6f}\n",lastp,nodes,leaf,loc,nrow_,blk,bad,st.size(),prog);fflush(stdout);}
    Node nd=std::move(st.back()); st.pop_back(); nodes++; maxd=std::max(maxd,(long)nd.dep);
    if(nd.dep==sd&&nw>1){ long id=cnt++; if(id%nw!=wk){ skip++; if(lg){int8_t k=4;fwrite(&k,1,1,lg);} prog+=ldexp(1.0,-nd.dep); continue; } }
    int reps=0;
   again:
    if(!fbbt(nd.lo,nd.hi,fbr)){ nfb++; prog+=ldexp(1.0,-nd.dep); if(lg){int8_t k=5;fwrite(&k,1,1,lg);} continue; }
    { bool kill=false; int kg=-1; for(int g=0;g<ng&&!kill;g++){ double S=0; for(int k=gp[g];k<gp[g+1]&&S<gt[g];k++){ int q=gi[k]; double a=std::max(fabs(nd.lo[q]),fabs(nd.hi[q])); S+=gw[k]*a*a; } if(S<gt[g]-1e-9){kill=true;kg=g;} } if(kill){ blk++; prog+=ldexp(1.0,-nd.dep); if(lg){int8_t k=6;int32_t g4=kg;fwrite(&k,1,1,lg);fwrite(&g4,4,1,lg);} continue; } }
    { int inb=-1; for(int b=0;b<nb&&inb<0;b++){ bool ok=true; for(int q=0;q<N;q++) if(nd.lo[q]<bl[(size_t)b*N+q]||nd.hi[q]>bh[(size_t)b*N+q]){ok=false;break;} if(ok)inb=b; } if(inb>=0){ loc++; prog+=ldexp(1.0,-nd.dep); if(lg){int8_t k=2;int32_t g4=inb;fwrite(&k,1,1,lg);fwrite(&g4,4,1,lg);} continue; } }
    if(RK){ int gi_=-1; for(int i=0;i<M&&gi_<0;i++) if(goodrow(nd.lo,nd.hi,i)) gi_=i; if(gi_>=0){ nrow_++; prog+=ldexp(1.0,-nd.dep); if(lg){int8_t k=8,r8=(int8_t)gi_;fwrite(&k,1,1,lg);fwrite(&r8,1,1,lg);} continue; } }
    // quick test with the inherited multipliers
    double Mj[NN]; Pt np[NN]; double bestD=-1e300,bL[MM][MM],bom[NN]; 
    auto evalD=[&](const double L[MM][MM],const double*om){ double D=typ==2?need:0; for(int i=0;i<m;i++)D+=L[i][i]; for(int j=0;j<n;j++){ KEEP=true; for(int f=0;f<m;f++)FB[f][m]=-1e300; Mj[j]=oracle(L,om[j],nd.lo+j*m,nd.hi+j*m,np[j].u); KEEP=false; memcpy(FBS[j],FB,sizeof FB[0]*m); np[j].s=slackval(np[j].u); D-=Mj[j]; norc++; } return D; };
    double D=evalD(nd.L,nd.om); bestD=D; memcpy(bL,nd.L,sizeof bL); memcpy(bom,nd.om,sizeof bom);
    if(D>TOLD){ quick++; certify(nd,nd.L,nd.om,D); continue; }
    // master
    if(NORM) for(int j=0;j<n;j++){ double s0=0; for(int i=0;i<m;i++){ double a=nd.lo[j*m+i],b=nd.hi[j*m+i]; if(!(a<0&&b>0)) s0+=c[i]*std::min(fabs(a),fabs(b)); } SM[j]=std::max(T-s0,1e-4); if(NORM==2) SM[j]=std::min(SM[j],0.1); if(NORM==3) SM[j]=sqrt(SM[j]); }
    mp.init(); int first[NN]; for(int j=0;j<n;j++){ Col q; mp.colpoint(q,j,np[j]); first[j]=(int)mp.C.size(); mp.C.push_back(q); }
    for(auto&pr:nd.pool){ int j=pr.first; bool in=true; for(int i=0;i<m;i++) if(pr.second.u[i]<nd.lo[j*m+i]-1e-12||pr.second.u[i]>nd.hi[j*m+i]+1e-12){in=false;break;} if(in){ Col q; mp.colpoint(q,j,pr.second); mp.C.push_back(q);} }
    mp.start(first); bool pruned=false,ok=true; double L[MM][MM],om[NN]; double val=0;
    for(int rd=0;rd<maxround;rd++){ nround++; ok=mp.solve(400); if(!ok)break; val=mp.obj();
      for(int t=0;t<d;t++) L[pi_[t]][pk_[t]]=L[pk_[t]][pi_[t]]=(pi_[t]==pk_[t]?mp.y[t]:0.5*mp.y[t]); for(int j=0;j<n;j++) om[j]=typ==2?1.0:std::max(0.0,mp.y[d+n+j]); for(int i=0;i<m;i++) if(L[i][i]<0)L[i][i]=0;
      // clip off-diagonals to the convexity condition (guards against rounding)
      for(int i=0;i<m;i++)for(int k=i+1;k<m;k++){ double lim=0.5*(L[i][i]*c[k]/c[i]+L[k][k]*c[i]/c[k])*(1-1e-12); if(fabs(L[i][k])>lim) L[i][k]=L[k][i]=L[i][k]>0?lim:-lim; }
      D=evalD(L,om); if(D>bestD){bestD=D;memcpy(bL,L,sizeof bL);memcpy(bom,om,sizeof bom);} if(D>TOLD){pruned=true;break;} if(D>=val+(typ==2?need:0)-gaptol*std::max(1e-6,-(val+(typ==2?need:0)))) break;
      // stabilised second separation point
      bool added=false; for(int j=0;j<n;j++){ double th=mp.y[d+j]; if(Mj[j]>-th+1e-9){ Col q; mp.colpoint(q,j,np[j]); mp.C.push_back(q); mp.inb.push_back(0); added=true;
          int nk=0; const double*kp[MM]; kp[nk++]=np[j].u; for(int f=0;f<m;f++) if(FBS[j][f][m]>-th+1e-9){ bool dup=false; for(int a=0;a<nk&&!dup;a++){ double df=0; for(int x=0;x<m;x++)df+=fabs(kp[a][x]-FBS[j][f][x]); if(df<1e-9)dup=true; } if(dup)continue; kp[nk++]=FBS[j][f]; Pt p; memcpy(p.u,FBS[j][f],8*m); p.s=slackval(p.u); mp.colpoint(q,j,p); mp.C.push_back(q); mp.inb.push_back(0); } } }
      if(!added) break;
    }
    piv+=mp.piv; mp.piv=0;
    if(pruned){ certify(nd,L,om,D); continue; }
    if(!ok) trouble++;
    // distribution per row
    vector<std::pair<int,Pt>> pool; vector<double> wt; for(int r=0;r<mp.R;r++){ const Col&q=mp.C[mp.bas[r]]; if(q.row>=0&&mp.xb[r]>1e-9){ pool.push_back({q.row,q.p}); wt.push_back(mp.xb[r]); } }
    // Lagrangian shaving with the multipliers of the best bound found
    if(shave>0&&reps<shave&&ok){ bool ch=false; vector<int16_t> sq; vector<int8_t> ss_; vector<double> sc_; const double (*LL)[MM]=bL; const double*omm=bom; double M0[NN],D0=typ==2?need:0; for(int i=0;i<m;i++)D0+=LL[i][i]; double uu[MM]; for(int j=0;j<n;j++){M0[j]=oracle(LL,omm[j],nd.lo+j*m,nd.hi+j*m,uu);D0-=M0[j];norc++;}
      if(D0>TOLD){ certify(nd,LL,omm,D0); continue; }
      static double ex[NN][24][MM],exv[NN][24]; int nex[NN]; for(int j=0;j<n;j++)nex[j]=0; bool dead=false; for(int j=0;j<n&&!dead;j++)for(int i=0;i<m&&!dead;i++){ int q=j*m+i; for(int s=0;s<2;s++){ double w=nd.hi[q]-nd.lo[q]; if(w<1.0/256)break; double cut= s==0? nd.lo[q]+shf*w : nd.hi[q]-shf*w; cut=std::round(cut*GR)/GR; double sv= s==0? nd.hi[q]:nd.lo[q]; if(s==0)nd.hi[q]=cut; else nd.lo[q]=cut; double thr=D0+M0[j]-TOLD; bool hit=false; for(size_t a=0;a<pool.size()&&!hit;a++) if(pool[a].first==j){ const double*pu=pool[a].second.u; if(s==0?pu[i]<=cut:pu[i]>=cut){ double vq=omm[j]*pool[a].second.s; for(int x=0;x<m;x++){ double g=0; for(int y=0;y<m;y++) g+=LL[x][y]*pu[y]; vq+=pu[x]*g; } if(vq>thr) hit=true; } }
            for(int a=0;a<nex[j]&&!hit;a++){ const double*pu=ex[j][a]; if(s==0?pu[i]<=cut:pu[i]>=cut){ bool in=true; for(int x=0;x<m;x++) if(pu[x]<nd.lo[j*m+x]||pu[x]>nd.hi[j*m+x]){in=false;break;} if(in&&exv[j][a]>thr) hit=true; } }
            if(hit){ if(s==0)nd.hi[q]=sv; else nd.lo[q]=sv; continue; }
            double Mn=oracle(LL,omm[j],nd.lo+j*m,nd.hi+j*m,uu,thr); norc++; if(Mn>thr&&nex[j]<24){ memcpy(ex[j][nex[j]],uu,8*m); exv[j][nex[j]]=Mn; nex[j]++; } double Dn=D0+M0[j]-Mn; if(s==0)nd.hi[q]=sv; else nd.lo[q]=sv;
            if(Dn>TOLD){ // slab contains no solution: remove it
              if(lg){ sq.push_back((int16_t)q); ss_.push_back((int8_t)s); sc_.push_back(cut); }
              if(s==0)nd.lo[q]=cut; else nd.hi[q]=cut; ch=true; nshv++; double Mo=oracle(LL,omm[j],nd.lo+j*m,nd.hi+j*m,uu); norc++; D0+=M0[j]-Mo; M0[j]=Mo; if(D0>TOLD){dead=true;break;} } } }
      if(lg&&sq.size()){ int8_t k=7; int32_t cn=(int32_t)sq.size(); fwrite(&k,1,1,lg); for(int t=0;t<d;t++) fwrite(&LL[pi_[t]][pk_[t]],8,1,lg); fwrite(omm,8,n,lg); fwrite(&cn,4,1,lg); for(int a=0;a<cn;a++){ fwrite(&sq[a],2,1,lg); fwrite(&ss_[a],1,1,lg); fwrite(&sc_[a],8,1,lg); } }
      if(dead){ certify(nd,LL,omm,D0); continue; }
      if(ch){ reps++; nd.pool=pool; memcpy(nd.L,LL,sizeof nd.L); memcpy(nd.om,omm,sizeof nd.om); goto again; } }
    // branching
    double wmax=0; int qw=0; for(int q=0;q<N;q++) if(nd.hi[q]-nd.lo[q]>wmax){wmax=nd.hi[q]-nd.lo[q];qw=q;}
    if(wmax<1.0/8192){ bad++; if(getenv("SHOWBAD")&&bad<=atoi(getenv("SHOWBAD"))){ for(int q=0;q<N;q++)fprintf(stderr,"%.6f ",0.5*(nd.lo[q]+nd.hi[q])); fprintf(stderr,"\n"); } prog+=ldexp(1.0,-nd.dep); if(lg){int8_t k=3;fwrite(&k,1,1,lg);} continue; }
    int bq=-1; double bpt=0,bs=0; const double (*LL)[MM]=bL;
    // only intervals of at least a quarter of the largest width are split: otherwise a few short intervals are divided again and again while the long ones stay, and the tree explodes
    if(ok) for(int j=0;j<n;j++){ int ids[RR],k=0; double tw=0; for(size_t a=0;a<pool.size();a++) if(pool[a].first==j){ids[k++]=(int)a;tw+=wt[a];} if(k<2)continue;
      for(int i=0;i<m;i++){ int q=j*m+i; double w=nd.hi[q]-nd.lo[q]; if(w<std::max(1.0/1024,wmax/4))continue; std::sort(ids,ids+k,[&](int a,int b){return pool[a].second.u[i]<pool[b].second.u[i];});
        if(rule==0||rule>=3){ double wl=0,ml[MM],mr[MM]; for(int t=0;t<m;t++){ml[t]=0;mr[t]=0;for(int a=0;a<k;a++)mr[t]+=wt[ids[a]]*pool[ids[a]].second.u[t];}
          for(int a=0;a+1<k;a++){ wl+=wt[ids[a]]; for(int t=0;t<m;t++){ double z=wt[ids[a]]*pool[ids[a]].second.u[t]; ml[t]+=z;mr[t]-=z; } double x0=pool[ids[a]].second.u[i],x1=pool[ids[a+1]].second.u[i]; if(x1-x0<1e-6)continue; double wr=tw-wl; if(wl<1e-9||wr<1e-9)continue; double dd[MM],s=0; for(int t=0;t<m;t++)dd[t]=ml[t]/wl-mr[t]/wr; for(int t=0;t<m;t++)for(int v=0;v<m;v++)s+=dd[t]*LL[t][v]*dd[v]; s*=wl*wr;
            double pt=0.5*(x0+x1); if(rule>=4) pt=0.5*pt+0.25*(nd.lo[q]+nd.hi[q]); pt=std::min(std::max(pt,nd.lo[q]+clip*w),nd.hi[q]-clip*w); if(rule==3||rule==5){ double xx=(pt-nd.lo[q])/w; s*=4*xx*(1-xx); } if(rule==6){ double xx=(pt-nd.lo[q])/w; s*=sqrt(4*xx*(1-xx)); } if(rule==7) s*=pow(std::max(w,0.02),-0.3); if(s>bs){bs=s;bq=q;bpt=pt;} } }
        else { double mu[MM]; for(int t=0;t<m;t++){mu[t]=0;for(int a=0;a<k;a++)mu[t]+=wt[ids[a]]*pool[ids[a]].second.u[t]/tw;} double g=0; for(int v=0;v<m;v++){ double cv=0; for(int a=0;a<k;a++)cv+=wt[ids[a]]/tw*(pool[ids[a]].second.u[i]-mu[i])*(pool[ids[a]].second.u[v]-mu[v]); g+=fabs(LL[i][v])*fabs(cv)*(v==i?1:2); } double s=g*pow(std::max(w,0.02),rule==1?-0.3:0.0); double pt=0.5*mu[i]+0.25*(nd.lo[q]+nd.hi[q]); pt=std::min(std::max(pt,nd.lo[q]+clip*w),nd.hi[q]-clip*w); if(s>bs){bs=s;bq=q;bpt=pt;} } } }
    if(bq<0){ bq=qw; bpt=0.5*(nd.lo[qw]+nd.hi[qw]); }
    bpt=std::round(bpt*GR)/GR; if(!(bpt>nd.lo[bq]&&bpt<nd.hi[bq])) bpt=0.5*(nd.lo[bq]+nd.hi[bq]);
    if(lg){ int8_t k=0;int16_t qq=bq;fwrite(&k,1,1,lg);fwrite(&qq,2,1,lg);fwrite(&bpt,8,1,lg); }
    Node a; memcpy(a.lo,nd.lo,sizeof a.lo);memcpy(a.hi,nd.hi,sizeof a.hi); a.pool=pool; memcpy(a.L,LL,sizeof a.L); memcpy(a.om,bom,sizeof a.om); a.dep=nd.dep+1; Node b=a; a.hi[bq]=bpt; b.lo[bq]=bpt; st.push_back(std::move(a)); st.push_back(std::move(b));
  }
  if(lg)fclose(lg); if(db)fclose(db);
  printf("{\"done\":%s,\"sec\":%.1f,\"nodes\":%ld,\"leaf\":%ld,\"quick\":%ld,\"fb\":%ld,\"loc\":%ld,\"rowx\":%ld,\"blk\":%ld,\"bad\":%ld,\"skip\":%ld,\"maxdepth\":%ld,\"rounds\":%ld,\"orc\":%ld,\"piv\":%ld,\"shv\":%ld,\"trouble\":%ld,\"left\":%zu,\"prog\":%.6f,\"minmargin\":%.3e}\n",timed?"false":"true",el(),nodes,leaf,quick,nfb,loc,nrow_,blk,bad,skip,maxd,nround,norc,piv,nshv,trouble,st.size(),prog,minm);
  return 0; }
