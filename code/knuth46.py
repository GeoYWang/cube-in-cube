"""Knuth random-dive tree-size estimate for bb46.py (root box of bb46.root_box, fastlp2, gap split).
Usage: python3 knuth46.py m n T R_LOC dives extra(0/1) seed [roots]"""
import sys, time, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from fractions import Fraction as F
import os, bb, bb_rlt, bb46, fastlp2, bb_canon2
m, n, T, R, dives, extra, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
rng = np.random.default_rng(seed)
P = bb_rlt.setup(m, n); CANON = int(os.environ.get('CANON', '1')); roots = bb46.root_boxes(P, F(T), CANON)
lin_inf = bb.linear_infeasible
if CANON == 2: fastlp2.prepare_canon2(P); lin_inf = bb_canon2.linear_infeasible
sel = [int(x) for x in sys.argv[8].split(',')] if len(sys.argv) > 8 else list(range(64))
if R > 0:
    import opt_defs, images
    Wf, _ = opt_defs.float_W(m, n); imgs, _ = images.canonical_images(Wf)
else: imgs = np.zeros((0, P['N']))
ests = []; t0 = time.time(); nlp = 0
for d in range(dives):
    k = sel[rng.integers(len(sel))]; l, h = roots[k]; w = float(len(sel)); est = 0.0; B = None
    while True:
        est += w
        if lin_inf(P, l, h): break
        if len(imgs) and np.all((l >= imgs - R) & (h <= imgs + R), axis=1).any(): break
        v, y, x, B = fastlp2.solve(P, l, h, T, B, extra); nlp += 1
        if v >= T + 1e-9: break
        if (h - l).max() < 2e-4: est = float('inf'); break
        q = int(np.argmax(bb_rlt.gap_scores(P, l, h, x)))
        mid = 0.5 * (l[q] + h[q])
        if rng.random() < 0.5: h = h.copy(); h[q] = mid
        else: l = l.copy(); l[q] = mid
        w *= 2
    ests.append(est)
e = np.array(ests)
print(sys.argv[1:], 'est %.3g  median-log10 %.2f  max %.3g  LP/s %.0f' % (e.mean(), np.median(np.log10(e)), e.max(), nlp / (time.time() - t0)), flush=True)
