// checker.cpp plus an optional dump of every k-th certificate and of all row records (used by recheck.py and rowrule_test.py), and an optional list of points that are followed through the tree (extremal.py); the logic is unchanged
// checker.cpp -- independent verification of a branch-and-bound certificate stream (no optimisation code in here).
//
// Unknown: U in R^{n x m} with U^T U = I.  u_j is row j of U and |u|_c = sum_i c_i |u_i|  (weights c_i in (0,1]).
// PASS means: every such U in the root box with
//    (A)  |u_j|_c <= T for every j,
//    (B)  |U_q| <= U_p for all (q,p) in DOM   and   U_a >= U_b for all (a,b) in ORD       (canonical relations),
//    (C)  [type 2 only]  sum_j min(cap, T-|u_j|_c) >= need,   or, if the file contains a potential P (NK>0):  sum_j P(|u_j|_c) <= -need
// lies in one of the listed local boxes, or violates one of the listed "block" conditions (if the problem file has any), or has an active row to which the
// row rule applies (if the problem file contains its data; see goodrow below).
//
// Why a certificate (Lam, om) proves that a box B is empty:   for symmetric Lam and om = 1 (type 2)
//    tr Lam + need  <=  tr(Lam U^T U) + sum_j min(cap,T-|u_j|_c)  =  sum_j [ u_j Lam u_j^T + min(cap,T-|u_j|_c) ]  <=  sum_j M_j ,
//    M_j = max{ u Lam u^T + min(cap,T-|u|_c) : u in B_j, |u|_c <= T }.      So  D = tr Lam + need - sum_j M_j > 0  is a contradiction.
// If Lam_ii >= 0 and 2|Lam_ik| <= Lam_ii c_k/c_i + Lam_kk c_i/c_k, the function under the maximum is convex along the coordinate directions and along
// the directions that keep |u|_c constant within an orthant (up to the concave kinks at u_i=0 and |u|_c=T-cap).  Hence the maximum is attained at a
// point all of whose coordinates but one (f) lie in {l_i, h_i, 0}, and u_f is an end point of its interval or one of the kinks.
//
// Arithmetic: box corners, cuts, T, c, cap, need are dyadic numbers, exact in double.  All |u_i| <= 1.  Every value computed in rowmax has an absolute
// error below 1e-13*(1+om+sum|Lam|); interval ends for u_f are enlarged by 1e-12, which changes values by less than 3e-12*(1+om+sum|Lam|).
// ERR = 1e-11*(1+om+sum|Lam|) is added to every row maximum.
// Bounds found by propagation are rounded outwards to multiples of 2^-24 plus one further step (6e-8), with tolerance 1e-12 in every test.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <cstdint>
#include <algorithm>
typedef long double ld; using std::vector; using std::max; using std::min;
static int M,H,n,m,type_,N,d; static double T,need,cap; static vector<double> c;
static vector<int> dq,dp,oa,ob;                       // DOM pairs (q,p), ORD pairs (a,b)
static vector<double> lbl,lbh; static int nb;         // local boxes
static int NK=0; static vector<double> KW,KV;           // potential form of type 2: the reward of a row is -P(|u|_c), P nondecreasing, piecewise linear with nodes (KW,KV)
static double Pn(double w){ if(w<=KW[0]) return KV[0]; if(w>=KW[NK-1]) return KV[NK-1]; int a=0; while(w>KW[a+1]) a++; return KV[a]+(w-KW[a])*(KV[a+1]-KV[a])/(KW[a+1]-KW[a]); }
static double Pinv(double y){ if(y>=KV[NK-1]) return 1e9; if(y<KV[0]) return -1; int a=NK-2; while(KV[a]>y) a--; return KW[a]+(KV[a+1]>KV[a]?(y-KV[a])*(KW[a+1]-KW[a])/(KV[a+1]-KV[a]):0); }   // largest w with P(w)<=y
static double reward(double w){ return NK? -Pn(w) : min(cap,T-w); }
static vector<int> gp,gi; static vector<double> gw,gt; static int ng;   // block conditions: sum gw*U^2 >= gt is known to hold
struct Box{ double l[80],h[80]; int depth; bool empty; };

// ---- the row rule.  X is the matrix with columns x_j = s*(row j of U) (hub row: scaled by sqrt(lam-1)); a pure column with entry 0 in all active rows may exist in addition.
// goodrow(B,i) = true implies: for every U in B with column norms g_j = |x_j|_1 <= 1, one of the eliminations of the active row i (entries x_j >= 0 after sign changes),
//   E1(k):   V = R_k/(s+x_k),                       new norms R_r + V x_r (r != k),
//   E2(l,k): h = sqrt(lam-x_l^2),  V = (R_k + R_l x_l/h)/(h+x_k),   new norms R_l s/h  and  R_r + V x_r (r != l,k),          R_r = g_r - x_r,
// has V <= 1, new norms <= 1 and  sum P(old norms) - sum P(new norms) >= 1.     P: nondecreasing, piecewise linear with nodes PT and values PV.
// Bounds: x_r in [a_r,b_r], R_r in [p_r,q_r].  V is increasing in R_k, R_l, x_l and decreasing in x_k.  A column r != l,k gains at least the minimum of P(g)-P(g-a_r(1-V)) over
// g in [p_r+a_r, min(1,q_r+b_r)]; all these columns together gain at least (min slope of P)*(1-V)*sqrt(lam-x_l^2-x_k^2).   Column l gains P(R_l+x_l)-P(R_l s/h): grid of 6 x 6 cells.
// If x_l and x_k both lie in [t-RHO,t+RHO], t = sqrt(lam/2), the statement is the Local Row Lemma.  All comparisons have a slack of 5e-10; rounding errors are below 1e-13.
static int RK=0; static double LAM,RSQ,RHO; static vector<double> PT,PV; static double SLOPE;
static vector<double> cu;                                   // the weights again; c_hub is rounded down in the file, cu_hub = sqrt(1-1/lam)+1e-15 is not: upper bounds for column norms need it
static double Pval(double z){ if(z<=0) return PV[0]; if(z>=1) return PV[RK-1]; int a=0; while(z>PT[a+1]) a++; return PV[a]+(z-PT[a])*(PV[a+1]-PV[a])/(PT[a+1]-PT[a]); }
static double least_drop(double g0,double g1,double dd){                             // min of P(g)-P(g-dd) for g in [g0,g1]: attained at an end or where g or g-dd is a node
  if(dd<=0) return 0; double v=min(Pval(g0)-Pval(g0-dd),Pval(g1)-Pval(g1-dd));
  for(int z=0;z<RK;z++) for(double g:{PT[z],PT[z]+dd}) if(g>g0&&g<g1) v=min(v,Pval(g)-Pval(g-dd));
  return v; }
static bool goodrow(const Box&B,int i){
  const double need1=1+5e-10; vector<double> a(n),b(n),p(n),q(n); const double t=RSQ*sqrt(0.5);
  for(int j=0;j<n;j++){ double lo=0,up=0; for(int v=0;v<m;v++){ double l=B.l[j*m+v],h=B.h[j*m+v],big=max(fabs(l),fabs(h)),sml=(l<0&&h>0)?0.0:min(fabs(l),fabs(h));
      if(v==i){ a[j]=RSQ*sml; b[j]=min(1.0,RSQ*big); } else { lo+=c[v]*sml; up+=cu[v]*big; } }
    p[j]=RSQ*lo; q[j]=max(p[j],min(RSQ*up,1-a[j])); }
  auto others=[&](int l,int k,double V){ double s1=0,rest=LAM-b[k]*b[k]-(l>=0?b[l]*b[l]:0); for(int r=0;r<n;r++) if(r!=l&&r!=k) s1+=least_drop(min(1.0,p[r]+a[r]),min(1.0,q[r]+b[r]),a[r]*(1-V)); return max(s1,rest>0?SLOPE*(1-V)*sqrt(rest):0.0); };
  for(int k=0;k<n;k++){
    double V=q[k]/(RSQ+a[k]); if(V<=1-1e-9&&Pval(p[k]+a[k])+others(-1,k,V)>=need1) return true;
    for(int l=0;l<n;l++){ if(l==k) continue;
      if(a[l]>=t-RHO&&a[k]>=t-RHO&&b[l]<=t+RHO&&b[k]<=t+RHO) return true;
      if(b[l]*b[l]>LAM-1e-3) continue;
      double h=sqrt(LAM-b[l]*b[l]); V=(q[k]+q[l]*b[l]/h)/(h+a[k]); if(V>1-1e-9) continue;
      double rest=need1-Pval(p[k]+a[k])-others(l,k,V); bool ok=true;
      for(int u=0;u<6&&ok;u++) for(int v=0;v<6&&ok;v++){ double x0=a[l]+(b[l]-a[l])*u/6,x1=a[l]+(b[l]-a[l])*(u+1)/6,r0=p[l]+(q[l]-p[l])*v/6,r1=min(p[l]+(q[l]-p[l])*(v+1)/6,1-x0);
        if(r0>1-x0+1e-12) continue;                                                  // norm > 1 in the whole cell
        double z=r1*RSQ/sqrt(LAM-x1*x1); if(z>1||Pval(min(1.0,r0+x0))-Pval(z)<rest) ok=false; }
      if(ok) return true; } }
  return false; }

static bool admissible(const double*L,const double*om){
  for(int i=0;i<m;i++){ if(!(L[i*m+i]>=0)) return false;
    for(int k=i+1;k<m;k++){ ld r=(ld)L[i*m+i]*c[k]/c[i]+(ld)L[k*m+k]*c[i]/c[k]; if((ld)2*fabsl((ld)L[i*m+k])>r) return false; } }
  for(int j=0;j<n;j++){ if(!(om[j]>=0)) return false; if(type_==2&&om[j]!=1.0) return false; }
  return true; }

static double errbound(const double*L,double om){ double s=1+om; for(int i=0;i<m*m;i++) s+=fabs(L[i]); return 1e-11*s; }

static double rowmax(const double*L,double om,const double*l,const double*h){      // upper bound for M_j
  double cand[8][3]; int nc[8]; double best=-1e300;
  for(int i=0;i<m;i++){ nc[i]=0; cand[i][nc[i]++]=l[i]; if(h[i]>l[i]) cand[i][nc[i]++]=h[i]; if(l[i]<0&&h[i]>0) cand[i][nc[i]++]=0.0; }
  for(int f=0;f<m;f++){
    long tot=1; for(int i=0;i<m;i++) if(i!=f) tot*=nc[i];
    for(long code=0;code<tot;code++){
      double u[8]; long r=code; double S=0;
      for(int i=0;i<m;i++) if(i!=f){ u[i]=cand[i][r%nc[i]]; r/=nc[i]; S+=c[i]*fabs(u[i]); }
      if(S>T+1e-12) continue;
      double R=max(0.0,(T-S)/c[f])+1e-12, a=max(l[f],-R), b=min(h[f],R); if(a>b) continue;
      double q0=0,g=0;                                                             // u Lam u^T = q0 + 2 g x + Lam_ff x^2  with x=u_f
      for(int i=0;i<m;i++) if(i!=f){ double s=0; for(int t=0;t<m;t++) if(t!=f) s+=L[i*m+t]*u[t]; q0+=u[i]*s; g+=L[f*m+i]*u[i]; }
      double xs[140]; int nx=0; xs[nx++]=a; xs[nx++]=b;
      if(om>0){ if(a<0&&b>0) xs[nx++]=0; for(int z=0;z<(NK?NK:1);z++){ double k=((NK?KW[z]:T-cap)-S)/c[f]; if(k>-1e-12){ if(k>a&&k<b) xs[nx++]=k; if(-k>a&&-k<b) xs[nx++]=-k; } } }
      for(int t=0;t<nx;t++){ double x=xs[t], v=q0+x*(2*g+L[f*m+f]*x); if(om>0) v+=om*reward(S+c[f]*fabs(x)); if(v>best) best=v; } } }
  return best+errbound(L,om); }

static double Dlow(const double*L,const double*om,const Box&B,double*Mj){           // lower bound for D
  double D=type_==2?need:0; for(int i=0;i<m;i++) D+=L[i*m+i];
  for(int j=0;j<n;j++){ Mj[j]=rowmax(L,om[j],B.l+j*m,B.h+j*m); D-=Mj[j]; }
  return D-errbound(L,1.0); }

// ---- interval propagation of (A), (B), (C), U^T U = I and |u_j|_2 <= 1
static const double GRID=16777216.0, MINC=1.0/16384;
static double rdn(ld x){return (double)((floorl(x*GRID)-1)/GRID);}  static double rup(ld x){return (double)((ceill(x*GRID)+1)/GRID);}
static bool propagate(Box&B,int rounds){                                            // false: the box contains no solution
  double*l=B.l,*h=B.h; const ld e=1e-12L; ld change=0;
  auto lower=[&](int q,ld v){ double w=rdn(v); if(w>l[q]+MINC){ change+=w-l[q]; l[q]=w; } };
  auto upper=[&](int q,ld v){ double w=rup(v); if(w<h[q]-MINC){ change+=h[q]-w; h[q]=w; } };
  vector<ld> big(N),sml(N);                                                         // sml <= |U_q| <= big
  auto refresh=[&]{ for(int q=0;q<N;q++){ big[q]=max(fabs(l[q]),fabs(h[q])); sml[q]=(l[q]<0&&h[q]>0)?0.0L:(ld)min(fabs(l[q]),fabs(h[q])); } };
  auto bad=[&]{ for(int q=0;q<N;q++) if(l[q]>h[q]) return true; return false; };
  for(int it=0;it<rounds;it++){ change=0; if(bad()) return false; refresh();
    vector<ld> S(n); ld tot=0;                                                      // S_j <= |u_j|_c ;  tot >= sum of capped slacks
    for(int j=0;j<n;j++){ ld s=0; for(int i=0;i<m;i++) s+=(ld)c[i]*sml[j*m+i]; S[j]=s; if(s>T+e) return false; if(type_==2) tot+=reward((double)s); }
    if(type_==2&&tot<need-e) return false;
    for(int j=0;j<n;j++){ ld Tj=T; if(type_==2){ if(NK) Tj=min((ld)T,(ld)Pinv((double)(-(need-(tot-reward((double)S[j]))))+1e-11)+1e-11L); else Tj=T-max(0.0L,need-(tot-min((ld)cap,T-S[j]))); }                       // slack that row j must have
      ld s2=0; for(int i=0;i<m;i++) s2+=sml[j*m+i]*sml[j*m+i]; if(S[j]>Tj+e||s2>1+e) return false;
      for(int i=0;i<m;i++){ int q=j*m+i; ld b=min((Tj-S[j])/c[i]+sml[q],sqrtl(max(0.0L,1-s2+sml[q]*sml[q]))); upper(q,b+e); lower(q,-b-e); if(l[q]>h[q]) return false; } }
    for(size_t t=0;t<dq.size();t++){ int q=dq[t],p=dp[t]; double v=max(l[q],-h[q]); if(v>l[p]){ if(v>l[p]+MINC) change+=v-l[p]; l[p]=v; } if(h[q]>h[p]) h[q]=h[p]; if(l[q]<-h[p]) l[q]=-h[p]; }
    for(size_t t=0;t<oa.size();t++){ int a=oa[t],b=ob[t]; if(l[b]>l[a]) l[a]=l[b]; if(h[a]<h[b]) h[b]=h[a]; }
    if(bad()) return false; refresh();
    for(int i=0;i<m;i++){ ld s=0,G=0; for(int j=0;j<n;j++){ s+=sml[j*m+i]*sml[j*m+i]; G+=big[j*m+i]*big[j*m+i]; } if(s>1+e||G<1-e) return false;   // column i has norm 1
      for(int j=0;j<n;j++){ int q=j*m+i; ld b=sqrtl(max(0.0L,1-s+sml[q]*sml[q])); upper(q,b+e); lower(q,-b-e);
        ld l2=1-(G-big[q]*big[q])-e; if(l2>1e-6L){ ld r=sqrtl(l2)-e; if(h[q]<r) upper(q,-r); if(l[q]>-r) lower(q,r); } if(l[q]>h[q]) return false; } }
    for(int a=0;a<m;a++) for(int b=a+1;b<m;b++){ vector<ld> pl(n),pu(n); ld sl=0,su=0;                                                          // columns a,b are orthogonal
      for(int j=0;j<n;j++){ int x=j*m+a,y=j*m+b; ld v[4]={(ld)l[x]*l[y],(ld)l[x]*h[y],(ld)h[x]*l[y],(ld)h[x]*h[y]}; pl[j]=min(min(v[0],v[1]),min(v[2],v[3])); pu[j]=max(max(v[0],v[1]),max(v[2],v[3])); sl+=pl[j]; su+=pu[j]; }
      if(sl>e||su<-e) return false;
      for(int j=0;j<n;j++){ ld ql=max(pl[j],-(su-pu[j])-e), qu=min(pu[j],-(sl-pl[j])+e); if(ql>qu+e) return false;
        for(int k=0;k<2;k++){ int u=j*m+(k?b:a), v=j*m+(k?a:b); if(l[v]>1e-3||h[v]<-1e-3){ ld w[4]={ql/l[v],ql/h[v],qu/l[v],qu/h[v]};
            lower(u,min(min(w[0],w[1]),min(w[2],w[3]))-1e-9L); upper(u,max(max(w[0],w[1]),max(w[2],w[3]))+1e-9L); if(l[u]>h[u]) return false; } } } }
    if(change<1e-2L) break; }
  return !bad(); }

static FILE*g; template<class X> static bool get(X*p,size_t k){ return fread(p,sizeof(X),k,g)==k; }
int main(int argc,char**argv){                     // checker problem.lag stream splitdepth nworkers rounds coverfile
  if(argc<7){ printf("usage: checker problem stream splitdepth nworkers rounds coverfile\n"); return 2; }
  FILE*f=fopen(argv[1],"rb"); int hd[24]; if(!f||fread(hd,4,24,f)!=24) return 2;
  M=hd[0];H=hd[1];n=hd[2];m=hd[3];type_=hd[4];nb=hd[7];ng=hd[8];N=n*m;d=m*(m+1)/2; if(m>8||n>16||N>80) return 2;
  double D3[4]; if(fread(D3,8,4,f)!=4) return 2; T=D3[0];need=D3[1];cap=D3[2]; if(type_==1) cap=2*T;
  auto rd=[&](vector<double>&v,size_t k){ v.resize(k); if(k&&fread(v.data(),8,k,f)!=k) exit(2); }; auto ri=[&](vector<int>&v,size_t k){ v.resize(k); if(k&&fread(v.data(),4,k,f)!=k) exit(2); };
  vector<double> lo0,hi0; rd(c,m);rd(lo0,N);rd(hi0,N);rd(lbl,(size_t)nb*N);rd(lbh,(size_t)nb*N);ri(dq,hd[5]);ri(dp,hd[5]);ri(oa,hd[6]);ri(ob,hd[6]);ri(gp,ng+1);ri(gi,hd[9]);rd(gw,hd[9]);rd(gt,ng); NK=hd[10]; if(NK<0||NK>64) return 2; rd(KW,NK);rd(KV,NK); for(int z=0;z+1<NK;z++) if(!(KW[z+1]>KW[z]&&KV[z+1]>=KV[z])) return 2;
  RK=hd[11]; if(RK<0||RK>64) return 2; if(RK){ vector<double> z3; rd(z3,3); LAM=z3[0]; RHO=z3[1]; RSQ=sqrt(LAM); cu=c; for(int v=M;v<m;v++){ cu[v]=sqrt(1-1/LAM)+1e-15; if(!(c[v]<=cu[v])) return 2; } rd(PT,RK); rd(PV,RK); SLOPE=1e9; for(int z=0;z+1<RK;z++){ if(!(PT[z+1]>PT[z]&&PV[z+1]>=PV[z])) return 2; SLOPE=min(SLOPE,(PV[z+1]-PV[z])/(PT[z+1]-PT[z])); } SLOPE-=1e-12; }
  fclose(f);
  for(int q=0;q<N;q++) if(!(lo0[q]>=-1&&hi0[q]<=1)) return 2;
  g=fopen(argv[2],"rb"); if(!g) return 2; setvbuf(g,nullptr,_IOFBF,1<<22); int sd=atoi(argv[3]),nw=atoi(argv[4]),rounds=atoi(argv[5]); FILE*cv=fopen(argv[6],"w");
  vector<Box> st; Box r; memcpy(r.l,lo0.data(),8*N);memcpy(r.h,hi0.data(),8*N); r.depth=0;r.empty=false; st.push_back(r);
  long rowx=0,nodes=0,leaf=0,loc=0,blk=0,inf=0,cuts=0,skip=0,fail=0,odd=0; int maxdepth=0; double minm=1e9, L[64],om[16],Mj[16]; vector<double> tri(d);
  auto multipliers=[&]()->bool{ if(!get(tri.data(),d)||!get(om,n)) return false; int t=0; for(int i=0;i<m;i++) for(int k=i;k<m;k++) L[i*m+k]=L[k*m+i]=tri[t++]; return true; };
  auto err=[&](const char*s){ fail++; if(fail<20) printf("node %ld: %s\n",nodes,s); };
  auto cover=[&](char t,const Box&B){ fprintf(cv,"%c",t); for(int q=0;q<N;q++) fprintf(cv," %.17g %.17g",B.l[q],B.h[q]); fprintf(cv,"\n"); };
  bool broken=false; FILE*dump=argc>8?fopen(argv[7],"wb"):nullptr; long every=argc>8?atol(argv[8]):0,seen=0;           // TEST VERSION: every k-th certificate is written to a file
  auto put=[&](const Box&X,double Dv){ if(dump&&(seen++%every)==0){ fwrite(X.l,8,N,dump); fwrite(X.h,8,N,dump); fwrite(tri.data(),8,d,dump); fwrite(om,8,n,dump); fwrite(&Dv,8,1,dump); } };
  FILE*rdump=argc>9?fopen(argv[9],"wb"):nullptr;                                                                                    // and every row record
  vector<double> pt; if(argc>10){ FILE*pf=fopen(argv[10],"rb"); double x; while(pf&&fread(&x,8,1,pf)==1) pt.push_back(x); if(pf) fclose(pf); }   // points that are followed through the tree (see extremal.py)
  auto inside=[&](const Box&X,int a){ if(X.empty) return false; for(int q=0;q<N;q++) if(!(pt[(size_t)a*N+q]>=X.l[q]&&pt[(size_t)a*N+q]<=X.h[q])) return false; return true; };
  long npt=pt.size()/N,lost=0,inloc=0,inrow=0; vector<vector<int>> sp(1); for(int a=0;a<npt;a++){ if(inside(r,a)) sp[0].push_back(a); else lost++; }
  auto follow=[&](const Box&X,const vector<int>&P,const char*s){ for(int a:P) if(!inside(X,a)){ lost++; err(s); } };
  while(!st.empty()&&!broken){ Box B=st.back(); st.pop_back(); nodes++; vector<int> P=sp.back(); sp.pop_back(); maxdepth=max(maxdepth,B.depth); const Box B0=B; bool fresh=true,first=true;
    for(bool open=true;open;){ int8_t k; if(!get(&k,1)){ err("stream ended early"); broken=true; break; }
      if(k==4){ if(!(first&&nw>1&&B.depth==sd)) err("skip record at a wrong place"); skip++; cover('S',B0); break; }           // left to another worker
      if(first&&nw>1&&B.depth==sd) cover('P',B0);
      if(fresh&&!B.empty){ B.empty=!propagate(B,rounds); follow(B,P,"a followed point is lost in the propagation"); } first=false; fresh=false;
      switch(k){
      case 8: { int8_t r; if(!get(&r,1)||r<0||r>=M||RK==0){ err("bad row record"); broken=true; open=false; break; } rowx++; inrow+=P.size(); if(!B.empty&&!goodrow(B,r)) err("row not excluded"); if(rdump&&!B.empty){ double rr=r; fwrite(&rr,8,1,rdump); fwrite(B.l,8,N,rdump); fwrite(B.h,8,N,rdump); } open=false; break; }
      case 5: inf++; if(!B.empty) err("not empty by propagation"); open=false; break;
      case 6: { int32_t G; if(!get(&G,1)||G<0||G>=ng){ err("bad block record"); broken=true; open=false; break; } blk++; double S=0; for(int a=gp[G];a<gp[G+1];a++){ int q=gi[a]; double x=max(fabs(B.l[q]),fabs(B.h[q])); S+=gw[a]*x*x; }
          if(!B.empty&&!(S<gt[G]-1e-10)) err("block condition not violated"); open=false; break; }
      case 2: { int32_t G; if(!get(&G,1)||G<0||G>=nb){ err("bad local record"); broken=true; open=false; break; } loc++; bool in=true; for(int q=0;q<N;q++) if(B.l[q]<lbl[(size_t)G*N+q]||B.h[q]>lbh[(size_t)G*N+q]) in=false; if(!B.empty&&!in) err("not inside the local box"); inloc+=P.size(); open=false; break; }
      case 1: { if(!multipliers()){ err("truncated"); broken=true; open=false; break; } leaf++; open=false; if(!P.empty()){ lost+=P.size(); err("a followed point is in a leaf with a certificate"); } if(B.empty) break; double D=Dlow(L,om,B,Mj); if(!admissible(L,om)) err("multipliers not admissible"); if(!(D>0)) err("leaf certificate fails"); minm=min(minm,D); put(B,D); break; }
      case 7: { int32_t cn; if(!multipliers()||!get(&cn,1)||cn<0){ err("truncated"); broken=true; open=false; break; } fresh=true; bool ok=admissible(L,om); if(!ok&&!B.empty) err("multipliers not admissible"); double E=errbound(L,1.0), D=B.empty?0:Dlow(L,om,B,Mj);
          for(int a=0;a<cn;a++){ int16_t q; int8_t side; double x; if(!get(&q,1)||!get(&side,1)||!get(&x,1)||q<0||q>=N){ err("truncated"); broken=true; open=false; break; } if(B.empty) continue; cuts++; int j=q/m;
            if(side==0?x<B.l[q]:x>B.h[q]){ odd++; continue; }                                                                 // nothing to remove
            if(side==0?x>B.h[q]:x<B.l[q]){ odd++; x=side==0?B.h[q]:B.l[q]; }
            Box C=B; if(side==0) C.h[q]=x; else C.l[q]=x;                                                                   // the slab that is removed: U_q <= x (side 0) or U_q >= x (side 1)
            double Dn=D+Mj[j]-rowmax(L,om[j],C.l+j*m,C.h+j*m)-E; if(!(Dn>0)) err("cut not justified"); minm=min(minm,Dn); put(C,Dn);
            if(side==0) B.l[q]=x; else B.h[q]=x; double Mo=rowmax(L,om[j],B.l+j*m,B.h+j*m); D+=Mj[j]-Mo-E; Mj[j]=Mo; }
          follow(B,P,"a followed point is removed by a cut"); break; }
      case 0: { int16_t q; double pt; if(!get(&q,1)||!get(&pt,1)||q<0||q>=N||!(pt==pt)){ err("bad split record"); broken=true; open=false; break; } Box a=B,b=B; a.h[q]=min(a.h[q],pt); b.l[q]=max(b.l[q],pt); a.depth=b.depth=B.depth+1; st.push_back(a); st.push_back(b); { vector<int> Pa,Pb; for(int z:P){ bool ia=inside(a,z),ib=inside(b,z); if(ia) Pa.push_back(z); if(ib) Pb.push_back(z); if(!ia&&!ib) lost++; } sp.push_back(Pa); sp.push_back(Pb); } open=false; break; }   // the children cover B
      default: err("unresolved box or unknown record"); open=false; if(k!=3) broken=true; } }
    if(fail>100) break; if((nodes&0x3ffff)==0){ printf("checked %ld nodes, open %zu, fails %ld\n",nodes,st.size(),fail); fflush(stdout); } }
  char x; if(!broken&&fread(&x,1,1,g)==1) err("unused records"); fclose(cv); if(dump) fclose(dump); if(rdump) fclose(rdump); if(argc>10) printf("points %ld: in the local boxes %ld, in leaves closed by the row rule %ld, lost %ld\n",npt,inloc,inrow,lost); bool pass=!fail&&st.empty()&&!broken;
  printf("%s nodes %ld leaves %ld cuts %ld local %ld rows %ld block %ld empty %ld skipped %ld maxdepth %d mismatches %ld fails %ld min margin %.3e\n",pass?"PASS":"FAIL",nodes,leaf,cuts,loc,rowx,blk,inf,skip,maxdepth,odd,fail,minm); return pass?0:1; }
