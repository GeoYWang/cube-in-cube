// rowlemma.cpp -- rigorous check of the Row Lemma (two-parameter form) for a given potential P.
//
// Row Lemma.  Let sum x_l^2 = lam, 0 <= x_l <= g_l <= 1, x_1 = max x_l <= astar.  Then one of the eliminations E(k), E2(l,k) satisfies
//      sum_l P(g_l) - sum_l P(g'_l) >= 1   and all g'_l <= 1.
//   E(k):     V = (g_k-x_k)/(s+x_k) <= 1,  column k disappears,  g'_r = g_r - x_r(1-V).                                  (s = sqrt(lam))
//   E2(l,k):  h = sqrt(lam-x_l^2), V = (g_k-x_k+(g_l-x_l)x_l/h)/(h+x_k) <= 1, column k disappears, g'_l = (g_l-x_l)s/h, g'_r = g_r - x_r(1-V).
// Since P is nondecreasing, columns r with V <= 1 never lose.  For a box of (x_1,g_1) every cell of (x,g) (another entry of the row) is "good" if one of
// E2(1,l), E2(l,1), E(l) gains 1 on the whole cell without help of the other entries.  If the row has no good entry, E(1) must gain 1:
// P(g_1) + (lower bound of a knapsack problem: sum of psi over bad cells subject to total mass >= lam - x_1^2) >= 1.
// The neighbourhood  x in [NX0,NX1], g >= NG0  of the tight row (t,t;1,1) is treated by hand (Local Row Lemma); if (x_1,g_1) and another (x,g) lie in it, the entry is good.
// Arithmetic: IEEE double.  Every inequality is required with slack EPS = 1e-7; all quantities are evaluated with absolute error < 1e-12.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std;
static double lam,s_; static vector<double> T,Q; static double kmin; static const double EPS=1e-7; static double NX0,NX1,NG0;
static double P(double z){ if(z<=0) return Q[0]; if(z>=1) return Q.back(); int a=int(upper_bound(T.begin(),T.end(),z)-T.begin())-1; if(a>=(int)T.size()-1) return Q.back(); return Q[a]+(z-T[a])*(Q[a+1]-Q[a])/(T[a+1]-T[a]); }
// min over g in [g0,g1] of P(g)-P(g-d)  (piecewise linear in g: breakpoints T_k and T_k+d)
static double mindrop(double g0,double g1,double d){ double m=min(P(g0)-P(g0-d),P(g1)-P(g1-d)); int a=int(upper_bound(T.begin(),T.end(),g0)-T.begin()); for(int k=a;k<(int)T.size()&&T[k]<g1;k++) m=min(m,P(T[k])-P(T[k]-d)); a=int(upper_bound(T.begin(),T.end(),g0-d)-T.begin()); for(int k=a;k<(int)T.size()&&T[k]+d<g1;k++) m=min(m,P(T[k]+d)-P(T[k])); return m; }
static long cells=0;
static double verify(double x0,double x1,double g0,double g1,double D,int nS){          // lower bound for the best gain over the box minus 1
  double sq=sqrt(max(0.0,lam-x1*x1)), hq=sqrt(lam-x0*x0);                                // h_1 in [sq,hq]
  double b1=min(g1-x0,1-x0); if(b1<0) return 9; double V1=b1/(s_+x0); if(V1>1) V1=1; double Pg=P(g0);
  double rho=b1*s_/sq, bx=b1*x1/sq;
  double top=min(x1,hq); int nc=0; while(nc*D<top) nc++;                             // the cells [jD,(j+1)D], j<nc, cover [0,top]
  double xm=0.01,xs=0.1; double S=lam-x1*x1; if(S<=0) return -9; double dS=S/nS; bool nb=x0>=NX0&&x1<=NX1&&g0>=NG0;
  double theta=kmin*(1-V1)/xm; vector<double> psi; vector<int> cap; 
  for(int j=0;j<nc;j++){ double u0=j*D,u1=min(top,(j+1)*D); if(u1<=xm) continue; double d=u0*(1-V1); double hl=sqrt(max(1e-12,lam-u1*u1)); double best=1e9;
    int ng=0; while(u0+ng*D<1) ng++; double pg1=Pg;
    for(int i=0;i<ng;i++){ double v0=u0+i*D,v1=min(1.0,u0+(i+1)*D); cells++; double drop=mindrop(max(v0,u0),v1,d); if(drop>=best) continue; double b=v1-u0,Pv=P(v0); bool good=false;
      if(nb&&u0>=NX0&&u1<=NX1&&v0>=NG0) good=true;
      if(!good&&rho<=1){ double V=(b+bx)/(sq+u0); if(V<=1-EPS&&pg1+Pv-P(rho)>=1+EPS) good=true; }
      if(!good){ double r=b*s_/hl; if(r<=1){ double V=(b1+b*u1/hl)/(hl+x0); if(V<=1-EPS&&pg1+Pv-P(r)>=1+EPS) good=true; } }
      if(!good){ double V=b/(s_+u0); if(V<=1-EPS&&Pv+pg1-P(min(g1,g1-x0*(1-V)))>=1+EPS) good=true; }
      if(!good) best=drop; }
    if(best>1e8) continue; if(u1<=xs) theta=min(theta,best/(u1*u1)); else { psi.push_back(best); cap.push_back((int)ceil(u1*u1/dS+1e-9)); } }
  vector<double> w(nS+1); w[0]=0; for(int q=1;q<=nS;q++){ double m=w[q-1]+theta*dS; for(size_t a=0;a<psi.size();a++) m=min(m,psi[a]+w[max(0,q-cap[a])]); w[q]=m; if(Pg+m>1.2){ for(int r=q;r<=nS;r++)w[r]=m; break; } }
  return Pg+w[nS]-1-EPS; }
static long nbox=0,nver=0,nfail=0; static double worst=1e9;
static void rec(double x0,double x1,double g0,double g1){ if(g1<x0) return; g0=max(g0,x0); nbox++;
  double wd=max(x1-x0,g1-g0); static const double DD[6]={.02,.01,.005,.0025,.00125,.000625}; int lim= wd>.02?1: wd>.01?2: wd>.004?3: wd>.0015?4:5; double v=-9;
  for(int k=0;k<lim;k++){ v=verify(x0,x1,g0,g1,DD[k],k<2?200:k<4?400:1000); nver++; if(v>0) break; if(v<-.05&&wd>.002) break; }
  if(v>0){ worst=min(worst,v); return; }
  if(wd<.0004){ nfail++; if(nfail<20) printf("FAIL box x1 [%.6f,%.6f] g1 [%.6f,%.6f] value %.5f\n",x0,x1,g0,g1,v); return; }
  if(x1-x0>=g1-g0){ double c=.5*(x0+x1); rec(x0,c,g0,g1); rec(c,x1,g0,g1); } else { double c=.5*(g0+g1); rec(x0,x1,g0,c); rec(x0,x1,c,g1); } }
int main(int argc,char**argv){ // rowlemma potential.txt xmin astar NX0 NX1 NG0 [part nparts]
  FILE*f=fopen(argv[1],"r"); int K; if(!f||fscanf(f,"%lf %d",&lam,&K)!=2) return 2; s_=sqrt(lam); T.resize(K);Q.resize(K); for(int i=0;i<K;i++) if(fscanf(f,"%lf %lf",&T[i],&Q[i])!=2) return 2; fclose(f);
  kmin=1e9; for(int i=0;i+1<K;i++){ if(!(T[i+1]>T[i]&&Q[i+1]>=Q[i])) return 2; kmin=min(kmin,(Q[i+1]-Q[i])/(T[i+1]-T[i])); } kmin-=1e-9;
  double xa=atof(argv[2]),xb=atof(argv[3]); NX0=atof(argv[4]);NX1=atof(argv[5]);NG0=atof(argv[6]); int pt=argc>7?atoi(argv[7]):0,np=argc>8?atoi(argv[8]):1;
  vector<double> gx={xa}; int m=(int)ceil((xb-xa)/.02); for(int i=1;i<m;i++) gx.push_back(xa+(xb-xa)*i/m); gx.push_back(NX0);gx.push_back(NX1);gx.push_back(xb); sort(gx.begin(),gx.end()); vector<double> gg; for(int i=0;i<=20;i++) gg.push_back(i/20.0); gg.push_back(NG0); sort(gg.begin(),gg.end());
  long id=0; for(size_t a=0;a+1<gx.size();a++) if(gx[a]>=xa&&gx[a+1]<=xb&&gx[a+1]>gx[a]) for(size_t b=0;b+1<gg.size();b++) if(gg[b+1]>gg[b]&&gg[b+1]>gx[a]) if((id++)%np==pt) rec(gx[a],gx[a+1],gg[b],gg[b+1]);
  printf("%s min slope %.5f boxes %ld evaluations %ld cells %ld smallest certified surplus %.3e failed %ld\n",nfail?"FAIL":"PASS",kmin,nbox,nver,cells,worst,nfail); return nfail?1:0; }
