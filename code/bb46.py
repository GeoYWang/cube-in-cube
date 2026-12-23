"""Branch-and-bound for f(4,6) (works for any (m,n)): bb_general_fast.py + two reductions (2026-12-23).

(A) Smaller root box (lemma, valid for every canonical orthonormal U with g(U) <= G, G = exact target):
    m = sum_j |row_j|_2^2 <= sum_j max_i|U_ji| |row_j|_1 <= n U11 G   =>  U11 >= m/(n G) >= lo0;
    U11 <= |row_1|_1 <= G <= hi0;  every |U_ji| <= U11 <= hi0;
    column 1 sorted: (j-1) U_j1^2 <= sum_{k=2..j} U_k1^2 <= 1 - U11^2 <= 1 - lo0^2   (j = 2..n);
    row 1 sorted:    (i-1) U_1i   <= sum_{k=2..i} U_1k   <= G - U11  <= G - lo0      (i = 2..m).
    All bounds are dyadic (multiples of 2^-12), checked in exact rationals in root_box().
(B) Extra LP rows (RELAX=rlt2, module bb_rlt2): w_jpp <= M_q z_q with M_q = min(max(|l_q|,|u_q|), u_0)
    (x^2 <= M|x| for |x| <= M; u_0 bounds U11 = max|U|).
Output format as bb_general_fast.py, plus 'root0' (the root box) and relax='rlt2'; re-checked by verify46.py.
Usage: RELAX=rlt2 SPLIT=gap python3 bb46.py m n target R_LOC outprefix tlim rootsel
"""
import sys, os, time, json, pickle
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import bb, bb_rlt, bb_rlt2, fastlp2, bb_canon2

Q = 2 ** 12

def dy_floor(x): return F(int(np.floor(float(x) * Q)) - 1, Q)
def dy_ceil(x): return F(int(np.ceil(float(x) * Q)) + 1, Q)

def root_box(P, G):
    """Exact-rational root box B0 (lists of Fractions) containing every canonical orthonormal U with g(U) <= G."""
    m, n, N, vid = P['m'], P['n'], P['N'], P['vid']
    G = F(G)
    lo0 = dy_floor(F(m) / (n * G)); assert lo0 * n * G <= m
    hi0 = min(dy_ceil(G), F(1)); assert hi0 >= G or hi0 == 1
    lo = [-hi0] * N; hi = [hi0] * N
    lo[0], hi[0] = lo0, hi0
    for j in range(1, n):
        c = min(dy_ceil(np.sqrt(float(1 - lo0 * lo0) / j)), hi0); assert c * c * j >= 1 - lo0 * lo0 or c == hi0
        lo[vid(j, 0)], hi[vid(j, 0)] = F(0), c
    for i in range(1, m):
        c = min(dy_ceil(float(G - lo0) / i), hi0); assert c * i >= G - lo0 or c == hi0
        lo[vid(0, i)], hi[vid(0, i)] = F(0), c
    return lo, hi

def root_boxes(P, G, canon=1):
    lo, hi = root_box(P, G) if canon == 1 else bb_canon2.root_box(P, G)
    lo = np.array([float(x) for x in lo]); hi = np.array([float(x) for x in hi])
    roots = [(lo, hi)]
    for _ in range(6):
        new = []
        for (l, h) in roots:
            q = int(np.argmax(h - l)); mid = 0.5 * (l[q] + h[q])
            h1 = h.copy(); h1[q] = mid; l2 = l.copy(); l2[q] = mid
            new += [(l, h1), (l2, h)]
        roots = new
    return roots

def main():
    RELAX = os.environ.get('RELAX', 'rlt2'); SPLIT = os.environ.get('SPLIT', 'gap')
    assert RELAX in ('rlt', 'rlt2', 'rlt3')
    m, n = int(sys.argv[1]), int(sys.argv[2])
    target = float(sys.argv[3]); R_LOC = float(sys.argv[4]); outp = sys.argv[5]
    tlim = float(sys.argv[6]); idx = [int(x) for x in sys.argv[7].split(',')]
    Tfix = float(F(sys.argv[3]))
    extra = {'rlt': False, 'rlt2': True, 'rlt3': 3}[RELAX]
    solve = lambda P, l, h, B=None: fastlp2.solve(P, l, h, Tfix, B, extra)
    P = bb_rlt.setup(m, n); N = P['N']
    CANON = int(os.environ.get('CANON', '1'))
    lin_inf = bb.linear_infeasible
    if CANON == 2:
        fastlp2.prepare_canon2(P); lin_inf = bb_canon2.linear_infeasible
    if R_LOC > 0:
        import opt_defs, images, images2
        Wf, _ = opt_defs.float_W(m, n)
        imgs, transf = images.canonical_images(Wf) if CANON == 1 else images2.canonical_images_v2(Wf)
    else:
        imgs, transf = np.zeros((0, N)), []
    roots = root_boxes(P, F(target), CANON)
    stack = [(roots[k][0], roots[k][1], None) for k in idx]
    st = dict(lp=0, leaf_lp=0, leaf_lin=0, leaf_local=0, unresolved=0, min_width=9.0)
    leaves_lp, duals, leaves_local, local_idx, leaves_lin, unres = [], [], [], [], [], []
    splits = []
    t0 = time.time(); timed_out = False
    while stack:
        if time.time() - t0 > tlim or os.path.exists(outp + '.stop'):
            timed_out = True; break
        l, h, Bp = stack.pop()
        if lin_inf(P, l, h):
            st['leaf_lin'] += 1; leaves_lin.append(np.concatenate([l, h])); continue
        if len(imgs):
            inside = np.all((l >= imgs - R_LOC) & (h <= imgs + R_LOC), axis=1)
            if inside.any():
                st['leaf_local'] += 1; leaves_local.append(np.concatenate([l, h]))
                local_idx.append(int(np.argmax(inside))); continue
        val, y, xs, Bc = solve(P, l, h, Bp); st['lp'] += 1
        if val >= target + 1e-9:
            st['leaf_lp'] += 1; leaves_lp.append(np.concatenate([l, h])); duals.append(y.astype(np.float64)); continue
        wmax = (h - l).max(); st['min_width'] = min(st['min_width'], wmax)
        if wmax < 2e-4:
            st['unresolved'] += 1; unres.append(np.concatenate([l, h])); continue
        q = int(np.argmax(h - l)) if (SPLIT == 'widest' or xs is None) else int(np.argmax(bb_rlt.gap_scores(P, l, h, xs)))
        if xs is None: st['lp_fail'] = st.get('lp_fail', 0) + 1
        splits.append(q)
        mid = 0.5 * (l[q] + h[q])
        h1 = h.copy(); h1[q] = mid; l2 = l.copy(); l2[q] = mid
        stack += [(l, h1, Bc), (l2, h, Bc)]
        if st['lp'] % 20000 == 0:
            print(json.dumps({**st, 'stack': len(stack), 'sec': round(time.time() - t0)}), flush=True)
    st['sec'] = round(time.time() - t0); st['timed_out'] = timed_out; st['stack_left'] = len(stack)
    print(json.dumps(st), flush=True)
    with open(f'{outp}_w0.pkl', 'wb') as fh:
        pickle.dump(dict(split=SPLIT, splits=np.array(splits, dtype=np.int16), relax=RELAX, target_str=sys.argv[3], m=m, n=n,
                         target=target, root0='bb46.root_box', canon=CANON, R_LOC=R_LOC, roots=idx, imgs=imgs, transf=transf,
                         leaves_lp=leaves_lp, duals=duals, leaves_local=leaves_local, local_idx=local_idx,
                         leaves_lin=leaves_lin, unresolved=unres, timed_out=timed_out,
                         stack_left=[np.concatenate([l, h]) for l, h, _ in stack]), fh)

if __name__ == '__main__':
    main()
