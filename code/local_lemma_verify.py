"""Rigorous check of the local lemma for g(3,5) with mpmath interval arithmetic.

Lemma.  Let W be the optimum, g* = (2 sqrt2 + sqrt3)/5.  If U is orthonormal and ||U - W||_max <= R
(R = 0.0492), then max_j ||row_j(U)||_1 >= g*.

Proof outline (see REPORT.md): with D = U - W,
  ||row_j(U)||_1 >= g* + phi_j(D),  phi_j(D) = sum_{W_ji != 0} sign(W_ji) D_ji + sum_{W_ji = 0} |D_ji|,
  and sym(W^T D) = -D^T D / 2, so |sym(W^T D)_pq| <= (n/2) ||D||_max^2.
With E = D/||D||_max it suffices that for each of the 30 facets {E_k = +-1} of the unit max-ball
  min { max_j phi_j(E) :  |E| <= 1, E_k = +-1, |sym(W^T E)_pq| <= (n/2) R }  >= 0.
Each facet LP is solved in floating point (elastic form: slack sigma on the sym constraints with
penalty 10, so it is always feasible and a feasible true point has sigma = 0); the dual vector is then
used for a weak-duality bound evaluated in interval arithmetic.  All 30 bounds must be >= 0.
"""
import numpy as np
from scipy.optimize import linprog
from mpmath import iv
iv.dps = 50

n, m = 5, 3; N = n * m
R = iv.mpf('0.0492')
s2, s3 = iv.sqrt(2), iv.sqrt(3)
a = (2 * s3 - s2) / 10; b = 1 / s2 + a
Wiv = [[0, -1 / s2, a], [1 / s2, 0, a], [0, -1 / s2, -a], [0, 0, b], [1 / s2, 0, -a]]
sign = [[0, -1, 1], [1, 0, 1], [0, -1, -1], [0, 0, 1], [1, 0, -1]]
Wf = np.array([[float(x.mid) if not isinstance(x, int) else 0.0 for x in row] for row in Wiv])
PAIRS = [(p, q) for p in range(m) for q in range(p, m)]
NP = len(PAIRS)
# vars: E (N) | z (N) | s | sigma (NP)
S = 2 * N; SIG = 2 * N + 1; NV = 2 * N + 1 + NP
MPEN = 10

def rows(Wmat):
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
    for k, (p, qq) in enumerate(PAIRS):
        d = {}
        for j in range(n):
            d[j * m + qq] = d.get(j * m + qq, 0) + Wmat[j][p] / 2
            d[j * m + p] = d.get(j * m + p, 0) + Wmat[j][qq] / 2
        d1 = dict(d); d1[SIG + k] = -1
        d2 = {c: -v for c, v in d.items()}; d2[SIG + k] = -1
        out.append((d1, n * R / 2 if not isinstance(Wmat[0][1], float) else n * float(R.mid) / 2))
        out.append((d2, n * R / 2 if not isinstance(Wmat[0][1], float) else n * float(R.mid) / 2))
    return out

def facet(k, sg):
    rf = rows(Wf.tolist())
    A = np.zeros((len(rf), NV)); bvec = np.zeros(len(rf))
    for r, (d, rhs) in enumerate(rf):
        for c, v in d.items(): A[r, c] = v
        bvec[r] = rhs
    L = [-1.0] * N + [0.0] * N + [-3.0] + [0.0] * NP
    U = [1.0] * N + [1.0] * N + [3.0] + [3.0] * NP
    L[k] = U[k] = float(sg)
    c = np.zeros(NV); c[S] = 1; c[SIG:] = MPEN
    res = linprog(c, A_ub=A, b_ub=bvec, bounds=list(zip(L, U)), method='highs')
    y = np.maximum(-res.ineqlin.marginals, 0)
    # interval weak-duality bound
    ri = rows(Wiv)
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
        lo_t = r[t] * L[t]; hi_t = r[t] * U[t]
        tot += iv.mpf([min(lo_t.a, hi_t.a), min(lo_t.a, hi_t.a)])
    return res.fun, tot - yb

worst = None
for k in range(N):
    for sg in (1, -1):
        fl, bnd = facet(k, sg)
        print(f'facet E[{k}]={sg:+d}: LP {fl:.6f}  rigorous lower bound [{float(bnd.a):.6f}, {float(bnd.b):.6f}]')
        worst = bnd.a if worst is None else min(worst, bnd.a)
print('minimum rigorous bound over facets:', float(worst), 'LEMMA HOLDS' if worst >= 0 else 'NOT PROVED')
