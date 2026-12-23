"""bb_general.py with a faster LP path (RELAX=rlt only): fastlp.solve (vectorised rows identical to bb_rlt.build_rows,
highspy, warm start from the parent's basis). Same tree logic, same output format; verify_general.py re-checks the
output exactly as for bb_general.py. Usage as bb_general.py (RELAX must be rlt)."""
import sys, time, json, pickle
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import bb

M_PEN = bb.M_PEN
setup = bb.setup
var_bounds = bb.var_bounds
linear_infeasible = bb.linear_infeasible

def build_rows(P, lo, hi):
    rows = bb.build_rows(P, lo, hi)
    m, n, wid, PAIRS = P['m'], P['n'], P['wid'], P['PAIRS']
    diag = [k for k, (p, q) in enumerate(PAIRS) if p == q]
    for j in range(n):
        rows.append(({wid(j, k): 1 for k in diag}, 1))
    return rows

def solve(P, lo, hi):
    rows = build_rows(P, lo, hi)
    NV = P['NV']
    ri, ci, vv = [], [], []
    b = np.empty(len(rows))
    for r, (d, rhs) in enumerate(rows):
        for c, v in d.items():
            ri.append(r); ci.append(c); vv.append(v)
        b[r] = rhs
    A = csr_matrix((np.array(vv, dtype=float), (ri, ci)), shape=(len(rows), NV))
    L, U = var_bounds(P, lo, hi)
    c = np.zeros(NV); c[P['T']] = 1; c[P['S0']:P['T']] = M_PEN
    res = linprog(c, A_ub=A, b_ub=b, bounds=list(zip(L, U)), method='highs')
    if res.status != 0:
        return -np.inf, None
    return res.fun, -res.ineqlin.marginals

def root_boxes(P, lo0):
    N, n, m = P['N'], P['n'], P['m']
    lo = np.full(N, -1.0); hi = np.full(N, 1.0)
    lo[0] = float(lo0)
    assert F(lo0) ** 2 * n <= 1 and float(lo0) == F(lo0)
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
    return roots

def main():
    import os
    global solve, setup
    RELAX = os.environ.get('RELAX', 'plain')
    SPLIT = os.environ.get('SPLIT', 'widest')       # 'gap' needs RELAX=rlt; split indices are logged in DFS order
    m, n = int(sys.argv[1]), int(sys.argv[2])
    target = float(sys.argv[3]); lo0 = F(sys.argv[4]); R_LOC = float(sys.argv[5])
    worker, nworkers, outp = int(sys.argv[6]), int(sys.argv[7]), sys.argv[8]
    tlim = float(sys.argv[9]) if len(sys.argv) > 9 else 1e18
    rootsel = [int(x) for x in sys.argv[10].split(',')] if len(sys.argv) > 10 else None
    if RELAX == 'rlt':
        import bb_rlt
        import fastlp
        Tfix = float(F(sys.argv[3]))
        setup = bb_rlt.setup
        solve = lambda P, l, h, B=None: fastlp.solve(P, l, h, Tfix, B)
    else:
        raise SystemExit('bb_general_fast.py needs RELAX=rlt')
    P = setup(m, n); N = P['N']
    if R_LOC > 0:
        import opt_defs, images
        Wf, _ = opt_defs.float_W(m, n)
        imgs, transf = images.canonical_images(Wf)
    else:
        imgs, transf = np.zeros((0, N)), []
    roots = root_boxes(P, lo0)
    idx = [k for k in range(len(roots)) if k % nworkers == worker] if rootsel is None else rootsel
    stack = [(roots[k][0], roots[k][1], None) for k in idx]
    st = dict(lp=0, leaf_lp=0, leaf_lin=0, leaf_local=0, unresolved=0, min_width=9.0, maxdepth_width=9.0)
    leaves_lp, duals, leaves_local, local_idx, leaves_lin, unres = [], [], [], [], [], []
    splits = []
    t0 = time.time(); timed_out = False
    while stack:
        if time.time() - t0 > tlim or os.path.exists(outp + '.stop'):
            timed_out = True; break
        l, h, Bp = stack.pop()
        if linear_infeasible(P, l, h):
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
        q = int(np.argmax(h - l)) if SPLIT == 'widest' else int(np.argmax(bb_rlt.gap_scores(P, l, h, xs)))
        splits.append(q)
        mid = 0.5 * (l[q] + h[q])
        h1 = h.copy(); h1[q] = mid; l2 = l.copy(); l2[q] = mid
        stack += [(l, h1, Bc), (l2, h, Bc)]
        if st['lp'] % 20000 == 0:
            print(json.dumps({**st, 'stack': len(stack), 'sec': round(time.time() - t0)}), flush=True)
    st['sec'] = round(time.time() - t0); st['timed_out'] = timed_out; st['stack_left'] = len(stack)
    if timed_out:
        st['stack_widths'] = sorted([round(float((h - l).max()), 5) for l, h, _ in stack])[:20]
    print(json.dumps(st), flush=True)
    with open(f'{outp}_w{worker}.pkl', 'wb') as fh:
        pickle.dump(dict(split=SPLIT, splits=np.array(splits, dtype=np.int16), relax=RELAX, target_str=sys.argv[3], m=m, n=n, target=target, lo0=str(lo0), R_LOC=R_LOC, worker=worker, nworkers=nworkers,
                         roots=idx, imgs=imgs, transf=transf, leaves_lp=leaves_lp, duals=duals,
                         leaves_local=leaves_local, local_idx=local_idx, leaves_lin=leaves_lin,
                         unresolved=unres, timed_out=timed_out, stack_left=[np.concatenate([l, h]) for l, h, _ in stack]), fh)

if __name__ == '__main__':
    main()
