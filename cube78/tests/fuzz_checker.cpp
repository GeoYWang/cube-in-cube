// fuzz_checker.cpp -- random tests of the two core routines of checker.cpp (interval propagation and row maximum).      g++ -O2 -std=c++17 -o fuzz fuzz_checker.cpp && ./fuzz [trials] [seed]
// propagate: a random U with U^T U = I that satisfies (A), (B), (C) is put into a random box; the routine must keep it.   rowmax: no random point of a box may exceed the bound.
#define main checker_main
#include "../src/checker.cpp"
#undef main
#include <random>
int main(int argc,char**argv){
  long trials=argc>1?atol(argv[1]):200000; std::mt19937_64 g(argc>2?atol(argv[2]):1); std::normal_distribution<double> nd; std::uniform_real_distribution<double> ud(0,1); auto ri=[&](int a,int b){ return a+(int)(ud(g)*(b-a+1)); };
  long lost=0,emptied=0,above=0,points=0,rows=0; double shrink=0,tight=0; long nt=0;
  for(long tr=0;tr<trials;tr++){
    M=ri(1,5);H=ri(0,1);m=M+H;n=ri(m+1,min(9,m+3));N=n*m;d=m*(m+1)/2; type_=2; c.assign(m,1.0); if(H) c[M]=.15+.85*ud(g);
    vector<double> U(N,0.0); for(int i=0;i<m;i++) U[i*m+i]=1;                                             // orthonormal columns: random plane rotations of the first unit vectors
    int nr=ri(1,3*n); for(int r=0;r<nr;r++){ int a=ri(0,n-1),b=ri(0,n-1); if(a==b) continue; double t=nd(g)*(ud(g)<.5?.2:2),co=cos(t),si=sin(t); for(int i=0;i<m;i++){ double x=U[a*m+i],y=U[b*m+i]; U[a*m+i]=co*x+si*y; U[b*m+i]=-si*x+co*y; } }
    vector<double> w(n); double mx=0; for(int j=0;j<n;j++){ w[j]=0; for(int i=0;i<m;i++) w[j]+=c[i]*fabs(U[j*m+i]); mx=max(mx,w[j]); } T=mx*(ud(g)<.5?1:1+ud(g)); cap=T; NK=0; KW.clear(); KV.clear();
    if(ud(g)<.5){ NK=ri(2,8); double x=0,y=ud(g)*.2; for(int z=0;z<NK;z++){ KW.push_back(x); KV.push_back(y); x+=.02+T*ud(g)*2/NK; y+=ud(g)*.4; } need=0; for(int j=0;j<n;j++) need-=Pn(w[j]); need-=1e-13; }
    else { cap=T*ud(g); need=0; for(int j=0;j<n;j++) need+=min(cap,T-w[j]); need-=1e-13; }
    dq.clear();dp.clear();oa.clear();ob.clear(); for(int k=0;k<20;k++){ int a=ri(0,N-1),b=ri(0,N-1); if(a==b) continue; if(fabs(U[a])<=U[b]){ dq.push_back(a);dp.push_back(b);} a=ri(0,N-1);b=ri(0,N-1); if(a!=b&&U[a]>=U[b]){ oa.push_back(a);ob.push_back(b);} }
    Box B; B.depth=0;B.empty=false; double sc=ud(g)<.5?1:.2; for(int q=0;q<N;q++){ auto wd=[&]{ return ud(g)<.1?0.0:sc*2*ud(g)*pow(10,-3*ud(g)*ud(g)); }; B.l[q]=max(-1.0,U[q]-wd()); B.h[q]=min(1.0,U[q]+wd()); }
    const Box B0=B; double v0=0,v1=0;
    if(!propagate(B,ri(1,4))) emptied++; else { for(int q=0;q<N;q++){ if(U[q]<B.l[q]-1e-14||U[q]>B.h[q]+1e-14){ lost++; break; } } for(int q=0;q<N;q++){ v0+=B0.h[q]-B0.l[q]; v1+=B.h[q]-B.l[q]; } if(v0>0) shrink+=1-v1/v0; }
    if(tr%4==0){ double L[64]; for(int i=0;i<m;i++) L[i*m+i]=ud(g)*pow(10,2*ud(g)-1); for(int i=0;i<m;i++) for(int k=i+1;k<m;k++){ double r=.5*(L[i*m+i]*c[k]/c[i]+L[k*m+k]*c[i]/c[k]); L[i*m+k]=L[k*m+i]=r*(2*ud(g)-1)*(1-1e-12); } vector<double> om(n,1.0);
      if(!admissible(L,om.data())) continue; int j=ri(0,n-1); const double*l=B0.l+j*m,*h=B0.h+j*m; double Mx=rowmax(L,1.0,l,h),bs=-1e300; rows++;
      for(int k=0;k<400;k++){ double u[8],S=0; for(int i=0;i<m;i++){ double r=ud(g); u[i]=r<.3?l[i]:r<.6?h[i]:(r<.7&&l[i]<0&&h[i]>0)?0.0:l[i]+(h[i]-l[i])*ud(g); S+=c[i]*fabs(u[i]); }
        if(S>T){ int f=ri(0,m-1); double R=(T-(S-c[f]*fabs(u[f])))/c[f]; if(R<0) continue; double x=u[f]>0?R:-R; if(x<l[f]||x>h[f]) continue; u[f]=x*(1-1e-15); S=T; }      // points on the boundary |u|_c = T
        double s=0; for(int i=0;i<m;i++) for(int t=0;t<m;t++) s+=L[i*m+t]*u[i]*u[t]; s+=reward(S); points++; bs=max(bs,s); if(s>Mx) above++; }
      if(bs>-1e299){ double e=0; for(int i=0;i<m*m;i++) e+=fabs(L[i]); if(Mx-bs<1e-6*(1+e)) tight++; nt++; } } }
  printf("propagation: %ld random cases, solution lost %ld, box wrongly declared empty %ld, mean reduction of the box widths %.1f %%\n",trials,lost,emptied,100*shrink/trials);
  printf("row maximum: %ld boxes, %ld random points, above the bound %ld, bound attained up to 1e-6 in %.0f %% of the boxes\n",rows,points,above,100.0*tight/nt); bool ok=!lost&&!emptied&&!above; printf(ok?"FUZZ PASS\n":"FUZZ FAIL\n"); return ok?0:1; }
