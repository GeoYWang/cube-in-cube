"""Numerical check of canonical form v2 (bb_canon2): canonicalise W and 20,000 random orthonormal matrices per (m,n)
by the constructive procedure of bb_canon2 and check the v2 rows and the root box root_box(P, g(U)+1e-9)."""
import sys; sys.path.insert(0,'/mnt/project-files/open-problems/cube-in-cube/code')
import numpy as np, bb_rlt, bb_canon2, opt_defs
from fractions import Fraction as F
def canon2(U):
    U = U.copy(); n, m = U.shape
    for k in range(m):
        B = np.abs(U[k:, k:]); j, i = np.unravel_index(np.argmax(B), B.shape); j += k; i += k
        U[[k, j]] = U[[j, k]]; U[:, [k, i]] = U[:, [i, k]]
    rest = U[m:]; idx = np.argsort(-np.abs(rest[:, m-1])); U[m:] = rest[idx]
    if U[0,0] < 0: U[0] *= -1
    for k in range(1, m):
        if U[k-1,k] < 0: U[:, k] *= -1
        if U[k,k] < 0: U[k] *= -1
    for j in range(m, n):
        if U[j,m-1] < 0: U[j] *= -1
    return U
def g(U): return np.abs(U).sum(1).max()
def check(P, U, G):
    lo, hi = bb_canon2.root_box(P, F(G)); u = U.ravel()
    inbox = all(float(lo[q]) - 1e-12 <= u[q] <= float(hi[q]) + 1e-12 for q in range(P['N']))
    feas = not bb_canon2.linear_infeasible(P, u - 1e-12, u + 1e-12)
    dom, order = bb_canon2.canon(P)
    ok = all(abs(u[q]) <= u[p] + 1e-12 for q, p in dom) and all(u[a] >= u[b] - 1e-12 for a, b in order)
    return inbox, feas, ok
for (m, n) in [(4, 6), (3, 5), (3, 7)]:
    P = bb_rlt.setup(m, n)
    W, gs = opt_defs.float_W(m, n); C = canon2(W)
    print((m, n), 'W g', g(C), 'checks at G=g*+1e-9', check(P, C, gs + 1e-9))
    rng = np.random.default_rng(0); bad = 0; cnt = 0
    for t in range(20000):
        # random near-optimal: perturb W by random orthogonal mixing
        A = W + rng.normal(scale=rng.choice([0.01, 0.05, 0.2, 1.0]), size=W.shape)
        Qm, _ = np.linalg.qr(A); Qm = Qm[:, :m]
        signs = rng.choice([-1, 1], size=n)[:, None] * rng.choice([-1, 1], size=m)[None]
        Qm = (Qm * signs)[rng.permutation(n)][:, rng.permutation(m)]
        C = canon2(Qm); G = g(C) + 1e-9
        r = check(P, C, G); cnt += 1
        if not all(r): bad += 1; print('BAD', r, G)
    print((m, n), 'random', cnt, 'bad', bad)
