"""Local lemmas: exact certificates for the local boxes of the problem files.

Let W be an exact image of an extremal (tight) matrix, W^T W = I.  Write U = W + rho*(sigma o E) with max|E| = 1, 0 < rho <= R (sigma: fixed scales).  Then
  (i)   |U_ji| - |W_ji| >= rho*sigma_ji*sgn(W_ji)*E_ji   if W_ji != 0,   and  = rho*sigma_ji*|E_ji|  if W_ji = 0;
  (ii)  U^T U = I gives  | sum_j (W_jp sigma_jq E_jq + W_jq sigma_jp E_jp)/2 | <= (R/4) sum_j sigma_jp sigma_jq (|E_jp|+|E_jq|)       (p != q),
        and for p = q the left side without absolute value lies in  [ -(R/2) sum_j sigma_jp^2 |E_jp| , 0 ].
MAX form (H57):  a lower bound > 0 for the largest first-order norm change proves that some column norm exceeds 1 for every U != W in the box.
SUM form (D1-D4, S2): the change of sum_j P(norm_j) is bounded below with chord slopes of P;  a bound > 0 proves  sum P > M  for every U != W in the box with norms <= 1.
Both are linear programs in (E, Z >= |E|, ...), one for each facet E_k = +-1 (and each sign pattern of the norm changes at kinks of P).  The LP solver only supplies
dual multipliers;  the lower bound itself is computed in exact rational interval arithmetic (weak duality, exact.lp_lower_bound)."""
import sys, os, itertools, struct, math, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import linprog
import data as D
from exact import I, F, isqrt, lp_lower_bound

def read_boxes(fn):
    b = open(fn,'rb').read(); H = struct.unpack('<24i',b[:96]); m,n,nb = H[3],H[2],H[7]; N = n*m; o = 96+8*(4+m+2*N); v = struct.unpack('<%dd'%(2*nb*N),b[o:o+16*nb*N])
    return n,m,[(v[g*N:(g+1)*N],v[(nb+g)*N:(nb+g+1)*N]) for g in range(nb)]

def gram_rows(W, n, m, sig, R, off):
    """rows (dict, 0) meaning sum <= 0 for (ii); variables: E = 0..N-1, Z = N..2N-1, slack variables from off on"""
    N = n*m; rows = []; pairs = [(p,q) for p in range(m) for q in range(p,m)]
    for k,(p,q) in enumerate(pairs):
        d = {}
        for j in range(n):
            for v,w in ((j*m+q,W[j*m+p]*(sig[j*m+q]/2)),(j*m+p,W[j*m+q]*(sig[j*m+p]/2))): d[v] = d[v]+w if v in d else w
        if p == q:
            a = dict(d); b = {v:-w for v,w in d.items()}
            for j in range(n): b[N+j*m+p] = I(-(R/2)*sig[j*m+p]**2)
            a[off+k] = b[off+k] = I(-1); rows += [(a,0),(b,0)]
        else:
            for t in (1,-1):
                a = {v:w*t for v,w in d.items()}; a[off+k] = I(-1)
                for j in range(n):
                    for w_ in (p,q): a[N+j*m+w_] = I(-(R/4)*sig[j*m+p]*sig[j*m+q])
                rows.append((a,0))
    return rows, len(pairs)

def abs_rows(N): return [r for q in range(N) for r in (({q:I(1),N+q:I(-1)},0),({q:I(-1),N+q:I(-1)},0))]

def solve_facets(rows, nv, c, lo, hi, N):
    """smallest certified lower bound over all facets E_k = +-1"""
    A = np.zeros((len(rows),nv))
    for r,(d,_) in enumerate(rows):
        for v,w in d.items(): A[r,v] = float(w.mid())
    cf = [float(x) for x in c]; worst = None
    for k in range(N):
        for t in (1,-1):
            l2 = list(lo); h2 = list(hi); l2[k] = h2[k] = F(t)
            sol = linprog(cf,A_ub=A,b_ub=np.zeros(len(rows)),bounds=[(float(a),float(b)) for a,b in zip(l2,h2)],method='highs')
            lb = lp_lower_bound(c,rows,l2,h2,-sol.ineqlin.marginals)
            if worst is None or lb < worst: worst = lb
    return worst

def max_form(W, n, m, cw, sig, R, pen=10):
    N = n*m; rows = []
    for j in range(n):
        d = {}
        for i in range(m):
            q = j*m+i; w = W[q]; e = cw[i]*sig[q]
            if w.a > 0: d[q] = e
            elif w.b < 0: d[q] = -e
            else: assert w.a == w.b == 0; d[N+q] = e
        d[2*N] = I(-1); rows.append((d,0))
    g,np_ = gram_rows(W,n,m,sig,R,2*N+1); rows += abs_rows(N)+g; nv = 2*N+1+np_; big = F(30*m)
    return solve_facets(rows,nv,[F(0)]*(2*N)+[F(1)]+[F(pen)]*np_,[F(-1)]*N+[F(0)]*N+[-big]+[F(0)]*np_,[F(1)]*(2*N)+[big]*(1+np_),N)

def P_at(x, T, V):                                        # P on an interval that lies in one linear piece
    for a in range(len(T)-1):
        if T[a].b <= x.a and x.b <= T[a+1].a: return V[a]+(x-T[a])*(V[a+1]-V[a])/(T[a+1]-T[a])
    raise ValueError
def slopes(k, dmax, T, V):
    """rational r <= (P(t_k+d)-P(t_k))/d and l >= (P(t_k)-P(t_k-d))/d for 0 < d <= dmax (chord slopes are monotone on each linear piece)"""
    r = l = None; K = len(T)
    if k < K-1:
        c = [(I(V[i]-V[k])/(T[i]-T[k])).a for i in range(k+1,K) if T[i].a <= T[k].b+dmax]; x = T[k]+dmax
        if x.b < T[-1].a: c.append(((P_at(x,T,V)-V[k])/dmax).a)
        r = min(c)
    if k > 0:
        c = [(I(V[k]-V[i])/(T[k]-T[i])).b for i in range(k) if T[i].b >= T[k].a-dmax]; x = T[k]-dmax
        if x.a > T[0].b: c.append(((V[k]-P_at(x,T,V))/dmax).b)
        l = max(c)
    return r,l

def sum_form(W, n, m, norms, R, coef, T, V, pen=300):
    """norms: index of the node of P at which column j of the tight matrix has its norm;  norm of column j = sum_i coef_i |U_ji|;  T,V: nodes and values of P"""
    N = n*m; K = len(T); dmax = F(math.ceil(float(R*m*coef[0].b)*1.0001*10**6),10**6); sig = [F(1)]*N; DEL,EL,SG = 2*N,2*N+n,2*N+2*n; rows = []; info = []
    for j in range(n):
        d = {}
        for i in range(m):
            q = j*m+i; w = W[q]
            if w.a > 0: d[q] = coef[i]
            elif w.b < 0: d[q] = -coef[i]
            else: assert w.a == w.b == 0; d[N+q] = coef[i]
        d[DEL+j] = I(-1); d[EL+j] = I(-1); rows.append((d,0)); info.append(slopes(norms[j],dmax,T,V))
    g,np_ = gram_rows(W,n,m,sig,R,SG); rows += abs_rows(N)+g; nv = SG+np_; kinks = [j for j in range(n) if 0 < norms[j] < K-1]; worst = None
    for pat in itertools.product((1,-1),repeat=len(kinks)):                    # sign of the norm change at the columns whose norm is an inner node
        lo = [F(-1)]*N+[F(0)]*N+[F(-2*m)]*n+[F(0)]*(n+np_); hi = [F(1)]*(2*N)+[F(2*m)]*n+[F(30*m)]*(n+np_); c = [F(0)]*(2*N)+[F(0)]*n+[F(pen)]*(n+np_)
        for j in range(n):
            up = norms[j] == 0 or (norms[j] < K-1 and pat[kinks.index(j)] > 0)  # norm 0 can only grow, norm 1 can only shrink
            if up: lo[DEL+j] = F(0); c[DEL+j] = info[j][0]
            else: hi[DEL+j] = F(0); c[DEL+j] = info[j][1]
        lb = solve_facets(rows,nv,c,lo,hi,N)
        if worst is None or lb < worst: worst = lb
    return worst

def main(d):
    ok = True
    # ---------- H57
    lam = D.lam57; X = D.extremal57(); hub = [r[1:] for r in X[1:]]+[X[0][1:]]; im = D.images(hub,1,lam); n,m,boxes = read_boxes(os.path.join(d,'H57.prob')); cw = [I(1)]*4+[isqrt((I(1)-I(1)/lam).round())]
    R = F(1901,100000); sig = [F(2) if i == 4 else F(1) for j in range(n) for i in range(m)]
    for g,(bl,bh) in enumerate(boxes):
        t = time.time(); cen = [(a+b)/2 for a,b in zip(bl,bh)]; fU,W = min(im,key=lambda u:max(abs(a-b) for a,b in zip(u[0],cen)))
        inside = all(F(a) >= w.b-R*s and F(b) <= w.a+R*s for a,b,w,s in zip(bl,bh,W,sig)); lb = max_form(W,n,m,cw,sig,R); good = inside and lb > 0; ok &= good
        print('H57 box %d: box inside certified region %s, certified lower bound %.4e  %s (%.0fs)'%(g+1,inside,float(lb),'OK' if good else 'FAIL',time.time()-t),flush=True)
    # ---------- D1..D4 and S2
    N68 = [D.node(t) for t in D.NODES]; N58 = [D.node58(t) for t in D.NODES58]; jobs = []
    for M,tight in D.tight68().items(): jobs.append(('D%d'%M,tight,0,D.lam68,[D.s68]*M,N68,D.VALUES,D.NODES,[0,D.NODES.index('z1'),D.NODES.index('z2'),len(N68)-1],F(M),F(66,10000) if M == 4 else F(101,10000)))
    jobs.append(('S2',D.tight58(),1,D.lam58,[D.s58,isqrt((D.lam58-1).round())],N58,D.VALUES58,D.NODES58,[0,1,3],F(2)-F(5,8),F(81,10000)))
    for name,tight,h,lam,coef,T,V,names,cands,total,R in jobs:
        im = [(u,W) for X in tight for u,W in D.images(X,h,lam)]; n,m,boxes = read_boxes(os.path.join(d,name+'.prob'))
        for g,(bl,bh) in enumerate(boxes):
            t = time.time(); cen = [(a+b)/2 for a,b in zip(bl,bh)]; fU,W = min(im,key=lambda u:max(abs(a-b) for a,b in zip(u[0],cen))); inside = all(F(a) >= w.b-R and F(b) <= w.a+R for a,b,w in zip(bl,bh,W)); idx = []
            for j in range(n):
                g_ = sum(abs(float(W[j*m+i].mid()))*float(coef[i].mid()) for i in range(m)); idx.append(min(cands,key=lambda k:abs(float(T[k].mid())-g_))); assert abs(float(T[idx[-1]].mid())-g_) < 1e-12
            assert sum(V[k] for k in idx) == total                                # equality at the tight matrix, exactly
            lb = sum_form(W,n,m,idx,R,coef,T,V); good = inside and lb > 0; ok &= good
            print('%s box %d: column norms at nodes %s, box inside certified region %s, certified lower bound %.4e  %s (%.0fs)'%(name,g+1,[str(names[k]) for k in idx],inside,float(lb),'OK' if good else 'FAIL',time.time()-t),flush=True)
    print('LOCAL LEMMAS','PASS' if ok else 'FAIL'); return ok
if __name__ == '__main__': sys.exit(0 if main(sys.argv[1]) else 1)
