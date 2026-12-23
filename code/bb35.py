"""Branch and bound proving g(3,5) >= g* = (2*sqrt2+sqrt3)/5, i.e. f(3,5) <= 2*sqrt2 - sqrt3.

Search space: orthonormal 5x3 matrices U in canonical form (every U is equivalent to one by
signed row/column permutations, which do not change g):
  U11 = max |U_ji| ;  U21 >= U31 >= U41 >= U51 >= 0 ;  U12 >= U13 >= 0.
A box B (entrywise intervals) is discarded when
  (a) the LP relaxation  min t  s.t.  sum_i |U_ji| <= t, canonical constraints,
      McCormick relaxation of U^T U = I over B   has value >= g*  (or is infeasible), or
  (b) B lies in the max-norm ball of radius R_LOC around a canonical image of the optimum W
      (local lemma, local_radius.py: every orthonormal U there has g(U) >= g*).
Otherwise B is bisected along its widest coordinate.
Usage: python3 bb35.py worker nworkers   (splits the root boxes round-robin)
"""
import sys, itertools, time, json
import numpy as np
from scipy.optimize import linprog

n, m = 5, 3
N = n * m
r2, r3 = np.sqrt(2), np.sqrt(3)
GSTAR = (2 * r2 + r3) / 5
R_LOC = 0.044          # local radius 0.0492 from local_radius.py, with margin
TOL = 1e-9             # LP must exceed g* by this much (float safety; exact re-check separate)

def vid(j, i):
    return j * m + i

def canonical_images():
    a = (2 * r3 - r2) / 10; b = 1 / r2 + a
    W = np.array([[0, -1 / r2, a], [1 / r2, 0, a], [0, -1 / r2, -a], [0, 0, b], [1 / r2, 0, -a]])
    imgs = []
    for rp in itertools.permutations(range(n)):
        for cp in itertools.permutations(range(m)):
            for rs in itertools.product([1, -1], repeat=n):
                for cs in itertools.product([1, -1], repeat=m):
                    V = (np.array(rs)[:, None] * W[list(rp)][:, list(cp)]) * np.array(cs)[None, :]
                    e = 1e-9
                    if V[0, 0] < np.abs(V).max() - e: continue
                    c1 = V[1:, 0]
                    if np.any(c1 < -e) or np.any(np.diff(c1) > e): continue
                    if V[0, 1] < -e or V[0, 2] < -e or V[0, 1] < V[0, 2] - e: continue
                    imgs.append(V)
    imgs = np.unique(np.round(np.array(imgs), 12), axis=0)
    return imgs

# ---- LP skeleton -------------------------------------------------------------------------
# variables: U (N) | z (N) | w (n*6 products, pairs p<=q) | t
PAIRS = [(p, q) for p in range(m) for q in range(p, m)]
NW = n * len(PAIRS)
NV = 2 * N + NW + 1
def wid(j, k):
    return 2 * N + j * len(PAIRS) + k
T = NV - 1

def static_rows():
    A, b = [], []
    for j in range(n):                       # sum_i z_ji - t <= 0
        r = np.zeros(NV); r[[N + vid(j, i) for i in range(m)]] = 1; r[T] = -1; A.append(r); b.append(0)
    for q in range(N):                       # z >= U, z >= -U
        r = np.zeros(NV); r[q] = 1; r[N + q] = -1; A.append(r); b.append(0)
        r = np.zeros(NV); r[q] = -1; r[N + q] = -1; A.append(r); b.append(0)
    for q in range(1, N):                    # |U_q| <= U_11
        r = np.zeros(NV); r[q] = 1; r[0] = -1; A.append(r); b.append(0)
        r = np.zeros(NV); r[q] = -1; r[0] = -1; A.append(r); b.append(0)
    for j in range(1, n - 1):                # U_{j,0} >= U_{j+1,0}
        r = np.zeros(NV); r[vid(j + 1, 0)] = 1; r[vid(j, 0)] = -1; A.append(r); b.append(0)
    r = np.zeros(NV); r[vid(0, 2)] = 1; r[vid(0, 1)] = -1; A.append(r); b.append(0)   # U12 >= U13
    Aeq, beq = [], []
    for k, (p, q) in enumerate(PAIRS):       # sum_j w_jpq = delta
        r = np.zeros(NV); r[[wid(j, k) for j in range(n)]] = 1; Aeq.append(r); beq.append(1.0 if p == q else 0.0)
    return np.array(A), np.array(b), np.array(Aeq), np.array(beq)
A0, b0, Aeq0, beq0 = static_rows()
c_obj = np.zeros(NV); c_obj[T] = 1

def mccormick(lo, hi):
    A, b = [], []
    for j in range(n):
        for k, (p, q) in enumerate(PAIRS):
            x, y, w = vid(j, p), vid(j, q), wid(j, k)
            lx, ux, ly, uy = lo[x], hi[x], lo[y], hi[y]
            if p == q:
                # w >= 2cU - c^2 (tangents), w <= (l+u)U - lu
                for cc in (lx, ux, 0.5 * (lx + ux), 0.0 if lx < 0 < ux else None):
                    if cc is None: continue
                    r = np.zeros(NV); r[x] = 2 * cc; r[w] = -1; A.append(r); b.append(cc * cc)
                r = np.zeros(NV); r[w] = 1; r[x] = -(lx + ux); A.append(r); b.append(-lx * ux)
            else:
                # w >= lx*y + ly*x - lx*ly ; w >= ux*y + uy*x - ux*uy
                r = np.zeros(NV); r[y] = lx; r[x] = ly; r[w] = -1; A.append(r); b.append(lx * ly)
                r = np.zeros(NV); r[y] = ux; r[x] = uy; r[w] = -1; A.append(r); b.append(ux * uy)
                # w <= ux*y + ly*x - ux*ly ; w <= lx*y + uy*x - lx*uy
                r = np.zeros(NV); r[w] = 1; r[y] = -ux; r[x] = -ly; A.append(r); b.append(-ux * ly)
                r = np.zeros(NV); r[w] = 1; r[y] = -lx; r[x] = -uy; A.append(r); b.append(-lx * uy)
    return np.array(A), np.array(b)

def lp_bound(lo, hi):
    Am, bm = mccormick(lo, hi)
    A = np.vstack([A0, Am]); b = np.concatenate([b0, bm])
    bounds = [(lo[q], hi[q]) for q in range(N)] + [(0, None)] * N + [(None, None)] * NW + [(None, None)]
    res = linprog(c_obj, A_ub=A, b_ub=b, A_eq=Aeq0, b_eq=beq0, bounds=bounds, method='highs')
    if res.status == 2:
        return np.inf, None
    if res.status != 0:
        return -np.inf, None
    return res.fun, res.x[:N]

def main():
    worker, nworkers = int(sys.argv[1]), int(sys.argv[2])
    imgs = canonical_images()
    lo = np.full(N, -GSTAR); hi = np.full(N, GSTAR)
    lo[0] = 1 / np.sqrt(5)
    for j in range(1, n): lo[vid(j, 0)] = 0.0
    lo[vid(0, 1)] = 0.0; lo[vid(0, 2)] = 0.0
    # root split: 4 bisections on column-1 entries, then distribute
    roots = [(lo, hi)]
    for _ in range(6):
        new = []
        for (l, h) in roots:
            q = int(np.argmax(h - l)); mid = 0.5 * (l[q] + h[q])
            h1 = h.copy(); h1[q] = mid; l2 = l.copy(); l2[q] = mid
            new += [(l, h1), (l2, h)]
        roots = new
    stack = [bx for k, bx in enumerate(roots) if k % nworkers == worker]
    stats = dict(lp=0, pruned_lp=0, pruned_inf=0, pruned_local=0, min_width=1.0, max_depth_boxes=0)
    t0 = time.time()
    tight = []
    while stack:
        l, h = stack.pop()
        # local lemma
        if len(imgs) and np.any(np.all((l >= imgs.reshape(len(imgs), N) - R_LOC) &
                                       (h <= imgs.reshape(len(imgs), N) + R_LOC), axis=1)):
            stats['pruned_local'] += 1; continue
        val, x = lp_bound(l, h); stats['lp'] += 1
        if val == np.inf:
            stats['pruned_inf'] += 1; continue
        if val >= GSTAR + TOL:
            stats['pruned_lp'] += 1; continue
        wmax = (h - l).max()
        stats['min_width'] = min(stats['min_width'], wmax)
        if wmax < 1e-4:
            tight.append((l.tolist(), h.tolist(), val)); continue
        q = int(np.argmax(h - l)); mid = 0.5 * (l[q] + h[q])
        h1 = h.copy(); h1[q] = mid; l2 = l.copy(); l2[q] = mid
        stack += [(l, h1), (l2, h)]
        if stats['lp'] % 20000 == 0:
            print(json.dumps({**stats, 'stack': len(stack), 'sec': round(time.time() - t0)}), flush=True)
    stats['sec'] = round(time.time() - t0); stats['unresolved'] = len(tight)
    print(json.dumps(stats), flush=True)
    if tight:
        json.dump(tight[:200], open(f'unresolved_w{worker}.json', 'w'))

if __name__ == '__main__':
    main()
