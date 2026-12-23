"""Canonical form v2 ("pivoted") for the branch-and-bound, any m <= n (2026-12-23). 0-based indices below.

Definition. U (n x m, orthonormal columns) is in canonical form v2 if
  (a) for k = 0..m-1:  U_kk = max{ |U_ji| : j >= k, i >= k }  (so U_kk >= 0);
  (b) U_{k-1,k} >= 0 for k = 1..m-1  (superdiagonal);
  (c) rows m..n-1:  U_{j,m-1} >= 0  and  U_{m,m-1} >= U_{m+1,m-1} >= ... >= U_{n-1,m-1}.
Every U is a signed row/column permutation of one in canonical form (g is invariant under these):
  choose the pivots greedily (a global max-abs entry to (0,0) by a row and a column permutation, then the max-abs entry
  of the block rows>=1, cols>=1 to (1,1) by permutations inside that block, ...), then sort rows m..n-1 by |U_{j,m-1}|.
  Signs (rows r_j, columns c_i, one global sign is free): c_0 = +1; r_0 makes U_00 >= 0; for k = 1..m-1: c_k makes
  U_{k-1,k} >= 0 (r_{k-1} is known), then r_k makes U_kk >= 0; for j >= m: r_j makes U_{j,m-1} >= 0.
Linear consequences used as LP rows (replacing bb.py's canonical rows):
  |U_ji| <= U_kk with k = min(j, i) for every non-pivot (j, i);  U_{k+1,k+1} <= U_kk;  the order in (c).
Root box (root_box(P, G)): valid for every canonical U with g(U) <= G (proofs in the comments there).
"""
from fractions import Fraction as F
import numpy as np
import bb

Q = 2 ** 12
def dy_floor(x): return F(int(np.floor(float(x) * Q)) - 1, Q)
def dy_ceil(x): return F(int(np.ceil(float(x) * Q)) + 1, Q)

def canon(P):
    m, n, vid = P['m'], P['n'], P['vid']
    dom = []   # (q, p): |U_q| <= U_p
    for j in range(n):
        for i in range(m):
            k = min(j, i)
            if (j, i) == (k, k):
                if k > 0: dom.append((vid(k, k), vid(k - 1, k - 1)))
            else:
                dom.append((vid(j, i), vid(k, k)))
    order = [(vid(j, m - 1), vid(j + 1, m - 1)) for j in range(m, n - 1)]   # (a, b): U_a >= U_b
    return dom, order

def static_rows(P):
    """bb.build_rows' static rows with the canonical part replaced (rows 1, 2 identical; then v2 canonical rows)."""
    m, n, N, vid, T = P['m'], P['n'], P['N'], P['vid'], P['T']
    rows = []
    for j in range(n):
        d = {N + vid(j, i): 1 for i in range(m)}; d[T] = -1; rows.append((d, 0))
    for q in range(N):
        rows.append(({q: 1, N + q: -1}, 0)); rows.append(({q: -1, N + q: -1}, 0))
    dom, order = canon(P)
    for q, p in dom:
        rows.append(({q: 1, p: -1}, 0)); rows.append(({q: -1, p: -1}, 0))
    for a, b in order:
        rows.append(({b: 1, a: -1}, 0))
    return rows

def n_static_v1(P):
    m, n, N = P['m'], P['n'], P['N']
    return n + 2 * N + 2 * (N - 1) + (n - 2) + (m - 2)

def replace_static(P, rows_v1):
    """rows of a bb/bb_rlt/bb_rlt2 builder (v1 canonical rows) -> same rows with the v2 canonical rows."""
    return static_rows(P) + rows_v1[n_static_v1(P):]

def linear_infeasible(P, lo, hi):
    """True if no point of the box satisfies the canonical rows. Interval propagation (only max/min/negation of the
    box bounds, so exact in floats): |U_q| <= U_p gives U_p >= max(l_q, -u_q) and -u_p <= U_q <= u_p;
    U_a >= U_b gives U_a >= l_b and U_b <= u_a. Every derived bound holds for every canonical point of the box."""
    dom, order = P.setdefault('c2', canon(P))
    lo = [float(x) for x in lo]; hi = [float(x) for x in hi]
    for it in range(len(lo) + 2):
        ch = False
        for q, p in dom:
            nl = max(lo[q], -hi[q])
            if nl > lo[p]: lo[p] = nl; ch = True
            if hi[p] < hi[q]: hi[q] = hi[p]; ch = True
            if -hi[p] > lo[q]: lo[q] = -hi[p]; ch = True
        for a, b in order:
            if lo[b] > lo[a]: lo[a] = lo[b]; ch = True
            if hi[a] < hi[b]: hi[b] = hi[a]; ch = True
        if any(l > h for l, h in zip(lo, hi)): return True
        if not ch: break
    return False

def root_box(P, G):
    """Exact-rational box containing every canonical-v2 orthonormal U with g(U) <= G."""
    m, n, N, vid = P['m'], P['n'], P['N'], P['vid']
    G = F(G)
    hiG = min(dy_ceil(G), F(1)); assert hiG >= G or hiG == 1      # U_kk <= |row_k|_1 <= G; all |U| <= U_00 <= G
    lop = []
    for k in range(m):
        # block rows k..n-1, cols k..m-1: sum of squares = (m-k) - sum_{j<k} sum_{i>=k} U_ji^2, and for j < k
        # sum_{i>=k} U_ji^2 <= (sum_{i>j} |U_ji|)^2 <= (G - U_jj)^2 <= (G - lo_j)^2 (0 <= G - U_jj <= G - lo_j);
        # each block row: sum_{i>=k} U_ji^2 <= U_kk sum_i |U_ji| <= U_kk G  =>  U_kk >= that / ((n-k) G).
        num = (m - k) - sum((G - lop[j]) ** 2 for j in range(k))
        b = num / ((n - k) * G)
        lk = max(dy_floor(b), F(0)) if b > 0 else F(0)
        assert lk <= hiG and (lk == 0 or lk * (n - k) * G <= num) and all(G - lop[j] >= 0 for j in range(k))
        lop.append(lk)
    lo = [None] * N; hi = [None] * N
    for k in range(m):
        lo[vid(k, k)], hi[vid(k, k)] = lop[k], hiG
    for j in range(n):
        for i in range(m):
            if j == i and j < m: continue
            k = min(j, i)
            if j < i:
                # pivot row j: |U_ji| <= sum_{i'>j} |U_ji'| <= G - U_jj <= G - lo_j
                b = min(dy_ceil(G - lop[j]), hiG); assert b >= G - lop[j] or b == hiG
                lo[vid(j, i)], hi[vid(j, i)] = (F(0) if i == j + 1 else -b), b
            else:
                # below pivot i: sum_{j' > i} U_j'i^2 = 1 - U_ii^2 <= 1 - lo_i^2;
                # column m-1, rows j >= m sorted and >= 0: (j - m + 1) U_{j,m-1}^2 <= 1 - lo_{m-1}^2
                cnt = (j - m + 1) if (i == m - 1 and j >= m) else 1
                b = min(dy_ceil(np.sqrt(float(1 - lop[i] ** 2) / cnt)), hiG)
                assert b * b * cnt >= 1 - lop[i] ** 2 or b == hiG
                lo[vid(j, i)], hi[vid(j, i)] = (F(0) if (i == m - 1 and j >= m) else -b), b
    return lo, hi
