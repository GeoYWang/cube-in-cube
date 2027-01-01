// fuzz_rows.cpp -- random search for a counterexample to the row lemmas (independent of rowlemma.cpp).     g++ -O2 -std=c++17 -o fuzz_rows fuzz_rows.cpp && ./fuzz_rows potential.txt xmax [starts] [seed]
// Minimises the best gain over all eliminations E1(k), E2(l,k) (computed directly from the formulas) over rows x in R^8 with |x|^2 = lam, 0 <= x_r <= xmax, x_r <= g_r <= 1.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std; static double lam,T[99],Q[99]; static int K; static const int N=8;
static double P(double z){ if(z<=0) return Q[0]; if(z>=1) return Q[K-1]; int a=0; while(z>T[a+1]) a++; return Q[a]+(z-T[a])*(Q[a+1]-Q[a])/(T[a+1]-T[a]); }
static double best(const double*x,const double*g){ double s=sqrt(lam),old=0,b=-9; for(int r=0;r<N;r++) old+=P(g[r]);
  for(int k=0;k<N;k++){ double V=(g[k]-x[k])/(s+x[k]); if(V<=1){ double nw=0; for(int r=0;r<N;r++) if(r!=k) nw+=P(g[r]-x[r]*(1-V)); b=max(b,old-nw); }
    for(int l=0;l<N;l++) if(l!=k){ double h=sqrt(lam-x[l]*x[l]),W=(g[k]-x[k]+(g[l]-x[l])*x[l]/h)/(h+x[k]),z=(g[l]-x[l])*s/h; if(W>1||z>1) continue; double nw=P(z); for(int r=0;r<N;r++) if(r!=k&&r!=l) nw+=P(g[r]-x[r]*(1-W)); b=max(b,old-nw); } }
  return b; }
int main(int argc,char**argv){ FILE*f=fopen(argv[1],"r"); if(!f||fscanf(f,"%lf %d",&lam,&K)!=2) return 2; for(int i=0;i<K;i++) if(fscanf(f,"%lf %lf",T+i,Q+i)!=2) return 2; fclose(f); double xm=atof(argv[2]); long starts=argc>3?atol(argv[3]):2000; mt19937_64 e(argc>4?atol(argv[4]):1); uniform_real_distribution<double> u(0,1); normal_distribution<double> nd;
  double lo=9,X[N],G[N]; long evals=0; vector<double> all;
  auto fit=[&](double*x)->bool{ for(int it=0;it<60;it++){ double s=0; for(int r=0;r<N;r++){ x[r]=min(max(x[r],0.0),xm); s+=x[r]*x[r]; } if(fabs(s-lam)<1e-13) return true; if(s<=0) return false; double c=sqrt(lam/s); for(int r=0;r<N;r++) x[r]*=c; } double s=0,mx=0; for(int r=0;r<N;r++){ s+=x[r]*x[r]; mx=max(mx,x[r]); } return fabs(s-lam)<1e-9&&mx<=xm+1e-9; };
  for(long st=0;st<starts;st++){ double x[N],g[N]; int m0=max(2,(int)ceil(lam/(xm*xm)+1e-9)),m=m0+(int)(u(e)*(N-m0+1)); do{ for(int r=0;r<N;r++) x[r]=r<m?pow(u(e),u(e)<.5?1:.3):0; } while(!fit(x)); for(int r=0;r<N;r++) g[r]=u(e)<.4?1:x[r]+(1-x[r])*u(e); double cur=best(x,g),step=.3;
    for(int it=0;it<6000;it++){ double y[N],h[N]; for(int r=0;r<N;r++){ y[r]=x[r]; h[r]=g[r]; } int c=1+(int)(u(e)*3); for(int q=0;q<c;q++){ int r=(int)(u(e)*N); if(u(e)<.5) y[r]+=step*nd(e); else h[r]+=step*nd(e); if(u(e)<.05) h[r]=1; if(u(e)<.05) y[r]=0; if(u(e)<.05) h[r]=T[(int)(u(e)*K)]; }
      if(!fit(y)) continue; for(int r=0;r<N;r++) h[r]=min(1.0,max(h[r],y[r])); double v=best(y,h); evals++; if(v<=cur){ cur=v; for(int r=0;r<N;r++){ x[r]=y[r]; g[r]=h[r]; } } if(it%200==199) step=max(1e-7,step*.7); }
    all.push_back(cur); if(cur<lo){ lo=cur; for(int r=0;r<N;r++){ X[r]=x[r]; G[r]=g[r]; } } }
  sort(all.begin(),all.end()); printf("%ld local searches, %ld evaluations: smallest best gain %.9f (median %.4f), at x =",starts,evals,lo,all[all.size()/2]); for(int r=0;r<N;r++) printf(" %.4f",X[r]); printf(", g ="); for(int r=0;r<N;r++) printf(" %.4f",G[r]); printf("\n%s\n",lo>=1-1e-9?"ROWS PASS":"ROWS FAIL"); return lo>=1-1e-9?0:1; }
