"""Exact re-check of sampled certificates.   python3 recheck.py problem.prob dump.bin [max]
Every record is a box together with multipliers (Lam, om).  Re-implements the test  tr Lam + need - sum_j M_j > 0  in rational arithmetic (no floating point),
and compares M_j with values at random points of the box (floating point; tests the vertex argument itself)."""
import sys, os, struct, itertools, random
sys.path.insert(0,os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),'src'))
from fractions import Fraction as F
from verify_constants import read

def main(prob, dump, mx=10**9):
    P = read(prob); m,n = P['m'],P['n']; N = n*m; d = m*(m+1)//2; b = open(dump,'rb').read(); size = 8*(2*N+d+n+1); T,need,cap,c = P['T'],P['need'],P['cap'],P['c']; KW,KV = P['KW'],P['KV']; NK = len(KW)
    def rew(w):
        if not NK: return min(cap,T-w)
        if w <= KW[0]: return -KV[0]
        if w >= KW[-1]: return -KV[-1]
        a = next(a for a in range(NK-1) if w <= KW[a+1]); return -(KV[a]+(w-KW[a])*(KV[a+1]-KV[a])/(KW[a+1]-KW[a]))
    kinks = KW if NK else [T-cap]; tot = len(b)//size; idx = list(range(tot)); rng = random.Random(1); 
    if tot > mx: idx = sorted(rng.sample(idx,mx))
    worst = None; bad = 0; over = 0
    for r in idx:
        v = struct.unpack('<%dd'%(size//8),b[r*size:(r+1)*size]); lo = [F(x) for x in v[:N]]; hi = [F(x) for x in v[N:2*N]]; tri = [F(x) for x in v[2*N:2*N+d]]; om = [F(x) for x in v[2*N+d:2*N+d+n]]
        L = [[F(0)]*m for _ in range(m)]; t = 0
        for i in range(m):
            for k in range(i,m): L[i][k] = L[k][i] = tri[t]; t += 1
        ok = all(L[i][i] >= 0 for i in range(m)) and all(2*abs(L[i][k]) <= L[i][i]*c[k]/c[i]+L[k][k]*c[i]/c[k] for i in range(m) for k in range(i+1,m)) and all(o == 1 for o in om)
        D = sum(L[i][i] for i in range(m))+need; Lf = [[float(x) for x in q] for q in L]; cf = [float(x) for x in c]; Tf = float(T)
        for j in range(n):
            l = lo[j*m:(j+1)*m]; h = hi[j*m:(j+1)*m]; cand = [sorted({l[i],h[i]}|({F(0)} if l[i] < 0 < h[i] else set())) for i in range(m)]; best = None
            for f in range(m):
                oth = [i for i in range(m) if i != f]
                for u_ in itertools.product(*[cand[i] for i in oth]):
                    S = sum(c[i]*abs(x) for i,x in zip(oth,u_))
                    if S > T: continue
                    R = (T-S)/c[f]; a = max(l[f],-R); e = min(h[f],R)
                    if a > e: continue
                    xs = {a,e}|({F(0)} if a < 0 < e else set())
                    for z in kinks:
                        k = (z-S)/c[f]
                        if k > 0: xs |= {x for x in (k,-k) if a < x < e}
                    q0 = sum(L[i][k]*x*y for i,x in zip(oth,u_) for k,y in zip(oth,u_)); g = sum(L[f][i]*x for i,x in zip(oth,u_))
                    for x in xs:
                        val = q0+2*g*x+L[f][f]*x*x+rew(S+c[f]*abs(x))
                        if best is None or val > best: best = val
            if best is None: best = F(-10**6)                                   # the row box contains no point with |u|_c <= T
            D -= best; bf = float(best); lf = [float(x) for x in l]; hf = [float(x) for x in h]
            for _ in range(200):
                u = [rng.uniform(p,q) if rng.random() < .6 else rng.choice((p,q)) for p,q in zip(lf,hf)]; S = sum(ci*abs(x) for ci,x in zip(cf,u))
                if S <= Tf and sum(Lf[i][k]*u[i]*u[k] for i in range(m) for k in range(m))+float(rew(F(S))) > bf+1e-12: over += 1
        if not (ok and D > 0): bad += 1
        worst = D if worst is None else min(worst,D)
    print('%s: %d of %d dumped certificates re-checked exactly, failures %d, random points above the maximum %d, smallest exact margin %.3e'%(os.path.basename(prob),len(idx),tot,bad,over,float(worst)))
    return bad == 0 and over == 0
if __name__ == '__main__': sys.exit(0 if main(sys.argv[1],sys.argv[2],int(sys.argv[3]) if len(sys.argv) > 3 else 10**9) else 1)
