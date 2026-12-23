"""Exact re-check of a branch-and-bound run produced by bb.py (rational arithmetic, no floats).

For each worker file:
 1. Replays the bisection tree from the root boxes with the same deterministic split rule and checks
    that every node reached is either a recorded leaf or is split; so the leaves cover the domain.
 2. LP leaves: rebuilds every LP row exactly from the rational box (bb.build_rows / bb.var_bounds are
    written with +,-,*,/2 only), takes the stored dual vector y rounded to rationals and clipped to
    y >= 0, and computes the weak-duality bound
         min_box (c + A^T y)^T x  -  y^T b
    exactly.  It must be >= G, a rational number with G >= target (checked with interval arithmetic).
 3. Linear-infeasible leaves: re-checked exactly.
 4. Local leaves: box inside [W' - R, W' + R] for the stored optimum image W' (mpmath intervals).
Usage: python3 verify.py G_decimal R_LOC_decimal file1.pkl [file2.pkl ...]
"""
import sys, pickle, itertools
from fractions import Fraction as F
import numpy as np
import mpmath
from mpmath import iv
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import bb

iv.dps = 60

def exact_images(m, n):
    """Optimum W of g(3,5) and its canonical images, as mpmath intervals."""
    s2, s3 = iv.sqrt(2), iv.sqrt(3)
    a = (2 * s3 - s2) / 10; b = 1 / s2 + a
    Wnum = np.array([[0, -1 / np.sqrt(2), 0.2], [1, 0, 1], [0, -1, -1], [0, 0, 1], [1, 0, -1]], dtype=float)
    # symbolic entries: code 0 -> 0, ('h',s) -> s/sqrt2, ('a',s) -> s*a, ('b',s) -> s*b
    sym = [[0, ('h', -1), ('a', 1)], [('h', 1), 0, ('a', 1)], [0, ('h', -1), ('a', -1)], [0, 0, ('b', 1)],
           [('h', 1), 0, ('a', -1)]]
    val = {'h': 1 / s2, 'a': a, 'b': b}
    fl = {'h': 1 / np.sqrt(2), 'a': (2 * np.sqrt(3) - np.sqrt(2)) / 10}
    fl['b'] = fl['h'] + fl['a']
    imgs = {}
    for rp in itertools.permutations(range(n)):
        for cp in itertools.permutations(range(m)):
            for rs in itertools.product([1, -1], repeat=n):
                for cs in itertools.product([1, -1], repeat=m):
                    E = [[None] * m for _ in range(n)]
                    V = np.zeros((n, m))
                    for j in range(n):
                        for i in range(m):
                            e = sym[rp[j]][cp[i]]
                            sg = rs[j] * cs[i]
                            if e == 0:
                                E[j][i] = 0; V[j, i] = 0
                            else:
                                E[j][i] = (e[0], e[1] * sg); V[j, i] = e[1] * sg * fl[e[0]]
                    eps = 1e-9
                    if V[0, 0] < np.abs(V).max() - eps: continue
                    c1 = V[1:, 0]
                    if np.any(c1 < -eps) or np.any(np.diff(c1) > eps): continue
                    if np.any(V[0, 1:] < -eps) or np.any(np.diff(V[0, 1:]) > eps): continue
                    key = tuple(np.round(V.ravel(), 12))
                    imgs[key] = [iv.mpf(0) if e == 0 else e[1] * val[e[0]] for row in E for e in row]
    keys = sorted(imgs)
    return np.array(keys), [imgs[k] for k in keys]

def replay_roots(P):
    N = P['N']; n, m = P['n'], P['m']
    lo = [F(-1)] * N; hi = [F(1)] * N
    lo[0] = F(7, 16)
    for j in range(1, n): lo[P['vid'](j, 0)] = F(0)
    for i in range(1, m): lo[P['vid'](0, i)] = F(0)
    roots = [(lo, hi)]
    for _ in range(6):
        new = []
        for (l, h) in roots:
            new += split(l, h)
        roots = new
    return roots

def split(l, h):
    widths = [h[q] - l[q] for q in range(len(l))]
    wmax = max(widths); q = widths.index(wmax)     # numpy argmax = first maximal index
    mid = (l[q] + h[q]) / 2
    h1 = list(h); h1[q] = mid; l2 = list(l); l2[q] = mid
    return [(l, h1), (list(l2), h)]

def internal_nodes(roots, D, N):
    """Keys of all proper ancestors (in the deterministic bisection tree below the given roots) of the
    stored leaves.  Boxes are dyadic, so float arithmetic here is exact.  A replayed node that is neither a
    leaf nor in this set contains no stored leaf, hence is uncovered (reported at once, no further splitting)."""
    out = set()
    rts = [(np.array([float(x) for x in l]), np.array([float(x) for x in h])) for l, h in roots]
    for kind in ('leaves_lp', 'leaves_local', 'leaves_lin'):
        for arr in D[kind]:
            arr = np.asarray(arr, dtype=float); ll, hh = arr[:N], arr[N:]
            node = next(((l, h) for l, h in rts if np.all(l <= ll) and np.all(hh <= h)), None)
            while node is not None:
                l, h = node
                if np.array_equal(l, ll) and np.array_equal(h, hh): break
                out.add(tuple(l.tolist()) + tuple(h.tolist()))
                q = int(np.argmax(h - l)); mid = 0.5 * (l[q] + h[q])
                h1 = h.copy(); h1[q] = mid; l2 = l.copy(); l2[q] = mid
                node = next(((a, b) for a, b in ((l, h1), (l2, h)) if np.all(a <= ll) and np.all(hh <= b)), None)
    return out

def lp_bound_exact(P, lo, hi, y):
    rows = bb.build_rows(P, lo, hi)
    assert len(rows) == len(y), (len(rows), len(y))
    L, U = bb.var_bounds(P, lo, hi)
    NV = P['NV']
    r = [F(0)] * NV
    r[P['T']] += 1
    for k in range(P['S0'], P['T']): r[k] += F(bb.M_PEN).limit_denominator(1)
    yb = F(0)
    for (d, rhs), yi in zip(rows, y):
        yi = F(float(yi)) if yi > 0 else F(0)
        if yi == 0: continue
        for c, v in d.items(): r[c] += yi * v
        yb += yi * rhs
    tot = F(0)
    for k in range(NV):
        if r[k] == 0: continue
        tot += min(r[k] * L[k], r[k] * U[k])
    return tot - yb

def main():
    G = F(sys.argv[1]); R = F(sys.argv[2])
    files = sys.argv[3:]
    s2, s3 = iv.sqrt(2), iv.sqrt(3)
    gstar = (2 * s2 + s3) / 5
    assert iv.mpf(G.numerator) / G.denominator >= gstar, 'G must be >= g*'
    tot = dict(lp=0, lin=0, local=0, fail=0)
    keys_img, imgs_exact = None, None
    for fn in files:
        D = pickle.load(open(fn, 'rb'))
        m, n = D['m'], D['n']; P = bb.setup(m, n); N = P['N']
        assert not D['unresolved'], 'run has unresolved boxes'
        assert F(D['target']) <= G + F(1, 10**8)
        if keys_img is None and D['leaves_local']:
            keys_img, imgs_exact = exact_images(m, n)
            stored = np.load(D['local_file']).reshape(-1, N)
            # map stored float images to exact ones
            idxmap = [int(np.argmin(np.abs(keys_img - s).max(axis=1))) for s in stored]
            assert all(np.abs(keys_img[idxmap[k]] - stored[k]).max() < 1e-9 for k in range(len(stored)))
        leafset = {}
        def key(l, h):
            return tuple(float(x) for x in l) + tuple(float(x) for x in h)
        for kind in ('leaves_lp', 'leaves_local', 'leaves_lin'):
            for t, arr in enumerate(D[kind]):
                arr = np.asarray(arr)
                leafset[tuple(arr.tolist())] = (kind, t)
        # 1. replay tree; a non-leaf node narrower than every leaf cannot be covered -> failure
        minleafw = min(max(F(float(b)) - F(float(a)) for a, b in zip(arr[:N], arr[N:]))
                       for kind in ('leaves_lp', 'leaves_local', 'leaves_lin') for arr in map(np.asarray, D[kind]))
        roots = replay_roots(P)
        stack = [bx for k, bx in enumerate(roots) if k % D['nworkers'] == D['worker']]
        internal = internal_nodes(stack, D, N)
        seen = 0
        while stack:
            l, h = stack.pop()
            kk = key(l, h)
            if kk in leafset:
                kind, t = leafset.pop(kk); seen += 1
                if kind == 'leaves_lp':
                    bnd = lp_bound_exact(P, l, h, D['duals'][t])
                    if bnd < G: tot['fail'] += 1; print('LP leaf fails', fn, t, float(bnd))
                    tot['lp'] += 1
                elif kind == 'leaves_lin':
                    if not bb.linear_infeasible(P, l, h): tot['fail'] += 1; print('lin leaf fails', fn, t)
                    tot['lin'] += 1
                else:
                    W = imgs_exact[idxmap[D['local_idx'][t]]]
                    ok = all((iv.mpf(l[q].numerator) / l[q].denominator >= W[q] - iv.mpf(R.numerator) / R.denominator) and
                             (iv.mpf(h[q].numerator) / h[q].denominator <= W[q] + iv.mpf(R.numerator) / R.denominator)
                             for q in range(N))
                    if not ok: tot['fail'] += 1; print('local leaf fails', fn, t)
                    tot['local'] += 1
                continue
            if max(h[q] - l[q] for q in range(N)) <= minleafw or kk not in internal:
                # not a leaf and no stored leaf below it in the deterministic tree -> not covered
                tot['fail'] += 1; print('uncovered box', fn, [float(x) for x in l], [float(x) for x in h]); continue
            stack += split(l, h)
        if leafset:
            print('warning: unused leaves', len(leafset))
        print(fn, 'replayed leaves', seen, dict(tot), flush=True)
    print('TOTAL', tot, 'PASS' if tot['fail'] == 0 else 'FAIL')

if __name__ == '__main__':
    main()
