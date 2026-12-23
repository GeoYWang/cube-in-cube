"""Branch and bound for a lower bound on g(m,n) = min_{U^T U=I} max_j ||row_j(U)||_1, with leaf logging.

Proves: every orthonormal n x m matrix U has max row l1-norm >= TARGET, except possibly inside the
local balls (radius R_LOC, max-norm) around the given optimum images, which are handled by the
local lemma.  Hence f(m,n) <= 1/TARGET.

Canonical form (signed row/column permutations, which preserve g):
  U11 = max |U_ji| ;  U21 >= ... >= Un1 >= 0 ;  U12 >= U13 >= ... >= U1m >= 0.
LP relaxation on a box B (all variables bounded, all constraints inequalities):
  vars U (box), z (=|U|) in [0,1], w_jpq (=U_jp U_jq) in [product bounds], t in [0,m], s_pq in [0,2]
  min  t + M * sum s
  s.t. sum_i z_ji <= t ; z >= +-U ; |U_q| <= U11 ; orderings ;
       McCormick envelopes for w ; |sum_j w_jpq - delta_pq| <= s_pq.
Every orthonormal U in B gives a feasible point with s = 0 and objective = max row l1-norm, so
LP value >= TARGET implies g >= TARGET on B.  The dual vector is stored for an exact re-check.
Usage: python3 bb.py m n target_float local_file(or -) R_LOC worker nworkers outprefix
"""
import sys, itertools, time, json
import numpy as np
from scipy.optimize import linprog

M_PEN = 10.0

def setup(m, n):
    N = n * m
    PAIRS = [(p, q) for p in range(m) for q in range(p, m)]
    NP = len(PAIRS)
    vid = lambda j, i: j * m + i
    wid = lambda j, k: 2 * N + j * NP + k
    NW = n * NP
    S0 = 2 * N + NW
    T = S0 + NP
    NV = T + 1
    return dict(m=m, n=n, N=N, PAIRS=PAIRS, NP=NP, vid=vid, wid=wid, NW=NW, S0=S0, T=T, NV=NV)

def build_rows(P, lo, hi):
    """Return list of (dict col->coef, rhs) meaning sum coef*x <= rhs.  Pure functions of the box,
    written so that the verifier can rebuild them in exact arithmetic (same formulas)."""
    m, n, N, PAIRS, vid, wid, S0, T = (P[k] for k in ('m', 'n', 'N', 'PAIRS', 'vid', 'wid', 'S0', 'T'))
    rows = []
    for j in range(n):
        d = {N + vid(j, i): 1 for i in range(m)}; d[T] = -1; rows.append((d, 0))
    for q in range(N):
        rows.append(({q: 1, N + q: -1}, 0)); rows.append(({q: -1, N + q: -1}, 0))
    for q in range(1, N):
        rows.append(({q: 1, 0: -1}, 0)); rows.append(({q: -1, 0: -1}, 0))
    for j in range(1, n - 1):
        rows.append(({vid(j + 1, 0): 1, vid(j, 0): -1}, 0))
    for i in range(1, m - 1):
        rows.append(({vid(0, i + 1): 1, vid(0, i): -1}, 0))
    half = lambda a, b: (a + b) / 2
    for j in range(n):
        for k, (p, q) in enumerate(PAIRS):
            x, y, w = vid(j, p), vid(j, q), wid(j, k)
            lx, ux, ly, uy = lo[x], hi[x], lo[y], hi[y]
            if p == q:
                cs = [lx, ux, half(lx, ux)]
                if lx < 0 < ux: cs.append(0 * lx)
                for cc in cs:
                    rows.append(({x: 2 * cc, w: -1}, cc * cc))
                rows.append(({w: 1, x: -(lx + ux)}, -lx * ux))
            else:
                rows.append(({y: lx, x: ly, w: -1}, lx * ly))
                rows.append(({y: ux, x: uy, w: -1}, ux * uy))
                rows.append(({w: 1, y: -ux, x: -ly}, -ux * ly))
                rows.append(({w: 1, y: -lx, x: -uy}, -lx * uy))
    for k, (p, q) in enumerate(PAIRS):
        dlt = 1 if p == q else 0
        d = {wid(j, k): 1 for j in range(n)}; d[S0 + k] = -1; rows.append((d, dlt))
        d = {wid(j, k): -1 for j in range(n)}; d[S0 + k] = -1; rows.append((d, -dlt))
    return rows

def var_bounds(P, lo, hi):
    m, n, N, PAIRS, vid, wid, S0, T, NV = (P[k] for k in ('m', 'n', 'N', 'PAIRS', 'vid', 'wid', 'S0', 'T', 'NV'))
    L = [None] * NV; U = [None] * NV
    for q in range(N):
        L[q], U[q] = lo[q], hi[q]
        L[N + q], U[N + q] = 0 * lo[q], 1 + 0 * lo[q]
    for j in range(n):
        for k, (p, q) in enumerate(PAIRS):
            x, y = vid(j, p), vid(j, q)
            prods = [lo[x] * lo[y], lo[x] * hi[y], hi[x] * lo[y], hi[x] * hi[y]]
            a, b = min(prods), max(prods)
            if p == q and lo[x] < 0 < hi[x]: a = 0 * a
            L[wid(j, k)], U[wid(j, k)] = a, b
    for k in range(len(PAIRS)):
        L[S0 + k], U[S0 + k] = 0 * lo[0], 2 + 0 * lo[0]
    L[T], U[T] = 0 * lo[0], m + 0 * lo[0]
    return L, U

def linear_infeasible(P, lo, hi):
    m, n, N, vid = P['m'], P['n'], P['N'], P['vid']
    for q in range(1, N):
        if lo[q] > hi[0] or hi[q] < -hi[0]: return True
    for j in range(1, n - 1):
        for k in range(j + 1, n):
            if hi[vid(j, 0)] < lo[vid(k, 0)]: return True
    for i in range(1, m - 1):
        for k in range(i + 1, m):
            if hi[vid(0, i)] < lo[vid(0, k)]: return True
    return False

def solve(P, lo, hi):
    rows = build_rows(P, lo, hi)
    NV = P['NV']
    A = np.zeros((len(rows), NV)); b = np.zeros(len(rows))
    for r, (d, rhs) in enumerate(rows):
        for c, v in d.items(): A[r, c] = v
        b[r] = rhs
    L, U = var_bounds(P, lo, hi)
    c = np.zeros(NV); c[P['T']] = 1; c[P['S0']:P['T']] = M_PEN
    res = linprog(c, A_ub=A, b_ub=b, bounds=list(zip(L, U)), method='highs')
    if res.status != 0:
        return -np.inf, None
    y = -res.ineqlin.marginals      # >= 0 for <= rows
    return res.fun, y

def main():
    m, n = int(sys.argv[1]), int(sys.argv[2])
    target = float(sys.argv[3])
    local_file, R_LOC = sys.argv[4], float(sys.argv[5])
    worker, nworkers, outp = int(sys.argv[6]), int(sys.argv[7]), sys.argv[8]
    P = setup(m, n); N = P['N']
    imgs = np.load(local_file) if local_file != '-' else np.zeros((0, N))
    imgs = imgs.reshape(len(imgs), N)
    lo = np.full(N, -1.0); hi = np.full(N, 1.0)
    lo[0] = 0.4375                      # U11 >= 1/sqrt(n) >= 0.4375 for n <= 5 (checked below)
    assert lo[0] ** 2 * n <= 1
    for j in range(1, n): lo[P['vid'](j, 0)] = 0.0
    for i in range(1, m): lo[P['vid'](0, i)] = 0.0
    roots = [(lo, hi)]
    for _ in range(6):
        new = []
        for (l, h) in roots:
            q = int(np.argmax(h - l)); mid = 0.5 * (l[q] + h[q])
            h1 = h.copy(); h1[q] = mid; l2 = l.copy(); l2[q] = mid
            new += [(l, h1), (l2, h)]
        roots = new
    stack = [bx for k, bx in enumerate(roots) if k % nworkers == worker]
    st = dict(lp=0, leaf_lp=0, leaf_lin=0, leaf_local=0, unresolved=0, min_width=9.0)
    leaves_lp, duals, leaves_local, local_idx, leaves_lin, unres = [], [], [], [], [], []
    t0 = time.time()
    while stack:
        l, h = stack.pop()
        if linear_infeasible(P, l, h):
            st['leaf_lin'] += 1; leaves_lin.append(np.concatenate([l, h])); continue
        if len(imgs):
            inside = np.all((l >= imgs - R_LOC) & (h <= imgs + R_LOC), axis=1)
            if inside.any():
                st['leaf_local'] += 1; leaves_local.append(np.concatenate([l, h]))
                local_idx.append(int(np.argmax(inside))); continue
        val, y = solve(P, l, h); st['lp'] += 1
        if val >= target + 1e-9:
            st['leaf_lp'] += 1; leaves_lp.append(np.concatenate([l, h])); duals.append(y); continue
        wmax = (h - l).max(); st['min_width'] = min(st['min_width'], wmax)
        if wmax < 2e-4:
            st['unresolved'] += 1; unres.append(np.concatenate([l, h])); continue
        q = int(np.argmax(h - l)); mid = 0.5 * (l[q] + h[q])
        h1 = h.copy(); h1[q] = mid; l2 = l.copy(); l2[q] = mid
        stack += [(l, h1), (l2, h)]
        if st['lp'] % 50000 == 0:
            print(json.dumps({**st, 'stack': len(stack), 'sec': round(time.time() - t0)}), flush=True)
    st['sec'] = round(time.time() - t0)
    print(json.dumps(st), flush=True)
    import pickle
    with open(f'{outp}_w{worker}.pkl', 'wb') as fh:
        pickle.dump(dict(m=m, n=n, target=target, R_LOC=R_LOC, local_file=local_file, worker=worker,
                         nworkers=nworkers, leaves_lp=leaves_lp, duals=duals, leaves_local=leaves_local,
                         local_idx=local_idx, leaves_lin=leaves_lin, unresolved=unres), fh)

if __name__ == '__main__':
    main()
