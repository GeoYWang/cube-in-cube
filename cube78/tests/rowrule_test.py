"""Random test of the row rule.   python3 rowrule_test.py problem.prob rows.bin [boxes] [points]
Every record of rows.bin is an active row and a box that the checker excluded by the row rule.  For random points of the box with sum x_r^2 = lam and column norms <= 1
the gains of all eliminations are computed directly from the formulas; the best one must be >= 1."""
import sys, os, struct, random, math
sys.path.insert(0,os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),'src'))
from verify_constants import read

def main(prob, rows, nb=300, np_=200):
    P = read(prob); m,n = P['m'],P['n']; N = n*m; c = [float(x) for x in P['c']]; lam = float(P['rlam']); s = math.sqrt(lam); T = [float(x) for x in P['PT']]; V = [float(x) for x in P['PV']]; rng = random.Random(3)
    def Pf(z):
        z = min(max(z,0.0),1.0); a = next(a for a in range(len(T)-1) if z <= T[a+1]); return V[a]+(z-T[a])*(V[a+1]-V[a])/(T[a+1]-T[a])
    b = open(rows,'rb').read(); size = 8*(1+2*N); tot = len(b)//size; worst = 9; pts = 0; skipped = 0
    for r in rng.sample(range(tot),min(nb,tot)):
        v = struct.unpack('<%dd'%(1+2*N),b[r*size:(r+1)*size]); i = int(v[0]); lo = v[1:1+N]; hi = v[1+N:]; ab = []
        for j in range(n):
            S = [(0.0 if lo[j*m+k] < 0 < hi[j*m+k] else min(abs(lo[j*m+k]),abs(hi[j*m+k])),max(abs(lo[j*m+k]),abs(hi[j*m+k]))) for k in range(m)]
            ab.append((s*S[i][0],min(1.0,s*S[i][1]),s*sum(c[k]*S[k][0] for k in range(m) if k != i),s*sum(c[k]*S[k][1] for k in range(m) if k != i)))
        for _ in range(np_):
            w = [rng.random()**rng.choice((.2,1,4)) for _ in range(n)]; x_ = lambda th: [a+min(1.0,th*u)*(b_-a) for (a,b_,_,_),u in zip(ab,w)]; f = lambda th: sum(x*x for x in x_(th))-lam
            if f(0.0) > 0 or f(1e6) < 0: skipped += 1; continue
            l,h = 0.0,1e6
            for _ in range(80):
                mid = (l+h)/2
                if f(mid) < 0: l = mid
                else: h = mid
            x = x_(h); R = []
            for (a,b_,p,q),y in zip(ab,x): q1 = min(q,1-y); R.append(None if q1 < p-1e-12 else p+(max(q1,p)-p)*rng.choice((0,1,rng.random())))
            if None in R: skipped += 1; continue
            old = sum(Pf(y+z) for y,z in zip(x,R)); best = -9; pts += 1
            for k in range(n):
                W = R[k]/(s+x[k])
                if W <= 1: best = max(best,old-sum(Pf(R[r_]+W*x[r_]) for r_ in range(n) if r_ != k))
                for l_ in range(n):
                    if l_ == k or x[l_]**2 > lam-1e-6: continue
                    hh = math.sqrt(lam-x[l_]**2); W = (R[k]+R[l_]*x[l_]/hh)/(hh+x[k]); z = R[l_]*s/hh
                    if W <= 1 and z <= 1: best = max(best,old-Pf(z)-sum(Pf(R[r_]+W*x[r_]) for r_ in range(n) if r_ not in (k,l_)))
            worst = min(worst,best)
    print('%s: %d row records, %d random points tested (%d skipped), smallest best gain %.9f'%(os.path.basename(prob),tot,pts,skipped,worst)); return worst >= 1-1e-9
if __name__ == '__main__': sys.exit(0 if main(sys.argv[1],sys.argv[2],*[int(a) for a in sys.argv[3:]]) else 1)
