"""Check that fastlp.build / fastlp.bounds give exactly the rows / bounds of bb_rlt.build_rows / bb_rlt.var_bounds
(same row order, same float values) on boxes from a short branch-and-bound dive and on random dyadic boxes,
and compare LP values of fastlp.solve and bb_rlt.solve.  Usage: python3 fastlp_test.py m n nboxes"""
import sys, time
import numpy as np
from fractions import Fraction as F
from scipy.sparse import csr_matrix
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import bb, bb_rlt, bb_general, fastlp

m, n, nb = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
P = bb_rlt.setup(m, n); fastlp.prepare(P); N = P['N']; NV = P['NV2']
T = float(F('0.70181463472205'))
rng = np.random.default_rng(1)
roots = bb_general.root_boxes(P, F(3, 8))
boxes = [r for r in roots]
for _ in range(nb):
    l, h = roots[rng.integers(64)]; l = l.copy(); h = h.copy()
    for _ in range(rng.integers(0, 40)):
        q = rng.integers(N); mid = 0.5 * (l[q] + h[q])
        if rng.random() < 0.5: h[q] = mid
        else: l[q] = mid
    boxes.append((l, h))
bad = 0; dv = 0.0; t_old = t_new = 0.0
for i, (l, h) in enumerate(boxes):
    rows = bb_rlt.build_rows(P, l, h, T)
    ri, ci, vv = [], [], []
    for r, (d, rhs) in enumerate(rows):
        for c, v in d.items(): ri.append(r); ci.append(c); vv.append(v)
    A0 = csr_matrix((np.array(vv, float), (ri, ci)), shape=(len(rows), NV)).toarray()
    b0 = np.array([float(rhs) for d, rhs in rows])
    r1, c1, v1, b1, nr = fastlp.build(P, l, h, T)
    A1 = csr_matrix((v1, (r1, c1)), shape=(nr, NV)).toarray()
    L0, U0 = bb_rlt.var_bounds(P, l, h); L1, U1 = fastlp.bounds(P, l, h)
    ok = nr == len(rows) and np.array_equal(A0, A1) and np.array_equal(b0, b1) \
        and np.array_equal(np.array(L0, float), L1) and np.array_equal(np.array(U0, float), U1)
    if not ok:
        bad += 1; print('MISMATCH box', i, nr, len(rows))
    if i < 300:
        t0 = time.time(); v0, y0, x0 = bb_rlt.solve(P, l, h, T, True); t_old += time.time() - t0
        t0 = time.time(); vf, yf, xf, B = fastlp.solve(P, l, h, T); t_new += time.time() - t0
        if np.isfinite(v0): dv = max(dv, abs(v0 - vf))
print('boxes', len(boxes), 'mismatches', bad, 'max |LP value diff|', dv, 'time old/new (300 LPs)', round(t_old, 2), round(t_new, 2))
print('PASS' if bad == 0 and dv < 1e-7 else 'FAIL')
