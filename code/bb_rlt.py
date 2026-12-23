"""Stronger LP relaxation for general (m,n): bb.py rows + rows that use the target T as a constant.

Extra variables a_jk >= |w_jk| for the off-diagonal products w_jk = U_jp U_jq (p < q).
Extra rows (all valid for every orthonormal U in the box with max_j ||row_j(U)||_1 <= T, z = |U|):
  (R1) sum_i w_jii <= 1                                   (rows of U have Euclidean norm <= 1)
  (R2) a_jk >= w_jk, a_jk >= -w_jk
  (R3) w_jpp + sum_{q != p} a_j{pq} <= T z_jp             ((T - sum_i |U_ji|) |U_jp| >= 0, RLT)
  (R4) z_q <= secant of |x| on [l_q, u_q]                 (|x| is convex, so z = |x| lies below the chord)
R1 and R3 carry a common elastic slack E >= 0 with penalty M (so the LP is always feasible).
Use: if the LP value (min t + M sum s) is >= T, no orthonormal U in the box has g(U) < T.
(A U with g(U) < T satisfies all rows with z = |U|, w = products, a = |w|, s = 0, t = g(U).)
"""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import bb

M_PEN = bb.M_PEN

def setup(m, n):
    P = bb.setup(m, n)
    off = [k for k, (p, q) in enumerate(P['PAIRS']) if p != q]
    P['OFF'] = off
    A0 = P['NV']
    P['aid'] = {(j, k): A0 + j * len(off) + t for j in range(n) for t, k in enumerate(off)}
    P['E'] = A0 + n * len(off)          # elastic slack for R1 and R3 (penalised; a true point has E = 0)
    P['NV2'] = P['E'] + 1
    return P

def build_rows(P, lo, hi, T):
    rows = bb.build_rows(P, lo, hi)
    m, n, N, wid, PAIRS, vid, aid = (P[k] for k in ('m', 'n', 'N', 'wid', 'PAIRS', 'vid', 'aid'))
    kidx = {pq: k for k, pq in enumerate(PAIRS)}
    for j in range(n):
        d = {wid(j, kidx[(p, p)]): 1 for p in range(m)}; d[P['E']] = -1
        rows.append((d, 1 + 0 * T))                                                          # R1
    for (j, k), a in aid.items():
        rows.append(({wid(j, k): 1, a: -1}, 0 * T)); rows.append(({wid(j, k): -1, a: -1}, 0 * T))  # R2
    for j in range(n):
        for p in range(m):
            d = {wid(j, kidx[(p, p)]): 1}
            for q in range(m):
                if q != p: d[aid[(j, kidx[(min(p, q), max(p, q))])]] = 1
            d[N + vid(j, p)] = -T; d[P['E']] = -1
            rows.append((d, 0 * T))                                                          # R3
    for q in range(N):
        l, u = lo[q], hi[q]
        al, au = abs(l), abs(u)
        # (u-l) z - (|u|-|l|) x <= |l| (u-l) - (|u|-|l|) l
        rows.append(({N + q: u - l, q: -(au - al)}, al * (u - l) - (au - al) * l))           # R4
    return rows

def var_bounds(P, lo, hi):
    L, U = bb.var_bounds(P, lo, hi)
    L = L + [None] * (P['NV2'] - P['NV']); U = U + [None] * (P['NV2'] - P['NV'])
    for (j, k), a in P['aid'].items():
        w = P['wid'](j, k)
        L[a] = 0 * lo[0]; U[a] = max(abs(L[w]), abs(U[w]))
    L[P['E']] = 0 * lo[0]; U[P['E']] = 4 + 0 * lo[0]
    return L, U

def solve(P, lo, hi, T, want_x=False):
    rows = build_rows(P, lo, hi, T)
    NV = P['NV2']
    ri, ci, vv = [], [], []
    b = np.empty(len(rows))
    for r, (d, rhs) in enumerate(rows):
        for c, v in d.items():
            ri.append(r); ci.append(c); vv.append(v)
        b[r] = rhs
    A = csr_matrix((np.array(vv, dtype=float), (ri, ci)), shape=(len(rows), NV))
    L, U = var_bounds(P, lo, hi)
    c = np.zeros(NV); c[P['T']] = 1; c[P['S0']:P['T']] = M_PEN; c[P['E']] = M_PEN
    res = linprog(c, A_ub=A, b_ub=b, bounds=list(zip(L, U)), method='highs')
    if res.status != 0:
        return (-np.inf, None, None) if want_x else (-np.inf, None)
    if want_x: return res.fun, -res.ineqlin.marginals, res.x
    return res.fun, -res.ineqlin.marginals

def gap_scores(P, lo, hi, x):
    """Branching score per U-coordinate: width * (1e-3 + total McCormick gap of the products it is in)."""
    m, n, N, PAIRS, vid, wid = (P[k] for k in ('m', 'n', 'N', 'PAIRS', 'vid', 'wid'))
    g = np.full(N, 1e-3)
    for j in range(n):
        for k, (p, q) in enumerate(PAIRS):
            a, b = vid(j, p), vid(j, q)
            v = abs(x[wid(j, k)] - x[a] * x[b])
            g[a] += v; g[b] += v
    return (hi - lo) * g
