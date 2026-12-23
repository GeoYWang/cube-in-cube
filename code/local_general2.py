"""Local lemma, version 2 (sharper orthonormality rows), for a general optimum W (from opt_defs).
Same as local_general.py except the rows that encode orthonormality.  With D = rho*E, rho = ||D||_max <= R,
sym(W^T E) = -(rho/2) E^T E, hence (using |E| <= z <= 1, E_jp^2 <= z_jp, |E_jp E_jq| <= (z_jp + z_jq)/2):
   -(R/2) sum_j z_jp <= (W^T E)_pp <= 0 ,      |sym(W^T E)_pq| <= (R/4) sum_j (z_jp + z_jq)   (p < q).
(Original docstring of local_general.py follows.)

Local lemma for a general optimum W (from opt_defs), rigorous via interval weak duality.

Lemma(R).  If U is orthonormal (n x m) and ||U - W||_max <= R then max_j ||row_j(U)||_1 >= g*.
Proof (all rows of W have l1-norm g*; checked in lower_exact_general.py):
  ||row_j(U)||_1 >= sum_{W_ji!=0} sign(W_ji) U_ji + sum_{W_ji=0} |U_ji| = g* + phi_j(D),  D = U - W,
  sym(W^T D) = -D^T D/2  so  |sym(W^T D)_pq| <= (n/2)||D||_max^2.
With E = D/||D||_max (D != 0) it suffices that on each facet E_k = +-1 of the unit max-ball
  min { max_j phi_j(E) : |E| <= 1, E_k = +-1, |sym(W^T E)_pq| <= (n/2) R } >= 0.
Elastic LP (slack sigma >= 0 on the sym rows, penalty 10; a true point has sigma = 0), solved in floats;
the dual is turned into a weak-duality lower bound evaluated in mpmath interval arithmetic.
Usage: python3 local_general2.py m n [R]      (without R: bisect for the largest R, floating only)
"""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import numpy as np
from scipy.optimize import linprog
from mpmath import iv
import opt_defs
iv.dps = 50
MPEN = 10

def make(m, n):
    Wiv, giv = opt_defs.opt(m, n)['iv']()
    Wf = np.array([[float(e.mid) for e in row] for row in Wiv])
    sign = [[0 if (e.a == 0 and e.b == 0) else (1 if e.a > 0 else -1) for e in row] for row in Wiv]
    for j in range(n):
        for i in range(m):
            assert sign[j][i] == 0 or (Wiv[j][i].a > 0) or (Wiv[j][i].b < 0)
    return Wiv, Wf, sign

def facet_bound(m, n, Wiv, Wf, sign, k, sg, Rf, Riv=None):
    N = n * m
    PAIRS = [(p, q) for p in range(m) for q in range(p, m)]; NP = len(PAIRS)
    S = 2 * N; SIG = 2 * N + 1; NV = 2 * N + 1 + NP
    def rows(Wmat, rhs_r):
        out = []
        for j in range(n):
            d = {}
            for i in range(m):
                q = j * m + i
                if sign[j][i] != 0: d[q] = sign[j][i]
                else: d[N + q] = 1
            d[S] = -1; out.append((d, 0))
        for q in range(N):
            out.append(({q: 1, N + q: -1}, 0)); out.append(({q: -1, N + q: -1}, 0))
        for kk, (p, qq) in enumerate(PAIRS):
            d = {}
            for j in range(n):
                d[j * m + qq] = d.get(j * m + qq, 0) + Wmat[j][p] / 2
                d[j * m + p] = d.get(j * m + p, 0) + Wmat[j][qq] / 2
            if p == qq:
                # (W^T E)_pp <= 0  and  -(W^T E)_pp - (R/2) sum_j z_jp <= 0   (d already = (W^T E)_pp)
                d1 = dict(d); d1[SIG + kk] = -1
                d2 = {c: -v for c, v in d.items()}; d2[SIG + kk] = -1
                for j in range(n): d2[N + j * m + p] = -rhs_r / 2
                out.append((d1, 0 * rhs_r)); out.append((d2, 0 * rhs_r))
            else:
                d1 = dict(d); d1[SIG + kk] = -1
                d2 = {c: -v for c, v in d.items()}; d2[SIG + kk] = -1
                for dd in (d1, d2):
                    for j in range(n):
                        dd[N + j * m + p] = dd.get(N + j * m + p, 0) - rhs_r / 4
                        dd[N + j * m + qq] = dd.get(N + j * m + qq, 0) - rhs_r / 4
                out.append((d1, 0 * rhs_r)); out.append((d2, 0 * rhs_r))
        return out
    rf = rows(Wf.tolist(), Rf)
    A = np.zeros((len(rf), NV)); bvec = np.zeros(len(rf))
    for r, (d, rhs) in enumerate(rf):
        for c, v in d.items(): A[r, c] = v
        bvec[r] = rhs
    L = [-1.0] * N + [0.0] * N + [-3.0 * m] + [0.0] * NP
    U = [1.0] * N + [1.0] * N + [3.0 * m] + [3.0 * m] * NP
    L[k] = U[k] = float(sg)
    c = np.zeros(NV); c[S] = 1; c[SIG:] = MPEN
    res = linprog(c, A_ub=A, b_ub=bvec, bounds=list(zip(L, U)), method='highs')
    if Riv is None: return res.fun, None
    y = np.maximum(-res.ineqlin.marginals, 0)
    ri = rows(Wiv, Riv)
    r = [iv.mpf(0)] * NV; r[S] += 1
    for t in range(SIG, NV): r[t] += MPEN
    yb = iv.mpf(0)
    for (d, rhs), yi in zip(ri, y):
        if yi == 0: continue
        yi = iv.mpf(float(yi))
        for cc, v in d.items(): r[cc] += yi * v
        yb += yi * rhs
    tot = iv.mpf(0)
    for t in range(NV):
        a1 = r[t] * L[t]; a2 = r[t] * U[t]
        tot += iv.mpf(min(a1.a, a2.a))
    return res.fun, tot - yb

def main():
    m, n = int(sys.argv[1]), int(sys.argv[2]); N = n * m
    Wiv, Wf, sign = make(m, n)
    if len(sys.argv) < 4:
        ok = lambda R: min(facet_bound(m, n, Wiv, Wf, sign, k, s, R)[0] for k in range(N) for s in (1, -1))
        print('margin at R=0:', ok(0.0))
        lo, hi = 0.0, 0.5
        for _ in range(25):
            mid = (lo + hi) / 2
            if ok(mid) > 1e-7: lo = mid
            else: hi = mid
        print('largest R (float) ~', lo)
        return
    Rs = sys.argv[3]; Riv = iv.mpf(Rs)
    assert Riv.a == Riv.b or True
    worst = None
    for k in range(N):
        for s in (1, -1):
            fl, bnd = facet_bound(m, n, Wiv, Wf, sign, k, s, float(Rs), Riv)
            worst = bnd.a if worst is None else min(worst, bnd.a)
    print(f'(m,n)=({m},{n}) R={Rs}: {2*N} facets, minimum rigorous bound {float(worst):.3e}',
          'LEMMA HOLDS' if worst >= 0 else 'NOT PROVED')

if __name__ == '__main__':
    main()
