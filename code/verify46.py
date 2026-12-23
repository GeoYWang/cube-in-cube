"""verify46.py = verify_general.py adapted to bb46.py runs (2026-12-23): RELAX rlt|rlt2 (rlt2 rows from bb_rlt2), root boxes
from bb46.root_boxes(P, G) (the root box B0 of the lemma in bb46.py, built and asserted in exact rationals).
Original description:
Exact re-check of runs of bb_general.py (any (m,n), RELAX plain|rlt, SPLIT widest|gap).

For each worker file:
 1. Replays the bisection tree below the worker's root boxes: every node popped (same DFS order as the
    run) must be a stored leaf or is split (split index: widest-first rule, or the logged index for 'gap').
    Hence the leaves cover all root boxes, which cover the canonical domain (U11 >= lo0, lo0^2 n <= 1).
    Fails if a node is neither a leaf nor splittable, if leaves or logged splits are left over, or if the
    run timed out / has unresolved boxes.
 2. LP leaves: rebuilds every LP row from the box (same functions as the run), rounds the stored dual
    vector DOWN to a multiple of 2^-60 (so y >= 0 exactly) and evaluates the weak-duality bound
         min_box (c + A^T y)^T x  -  y^T b
    in exact integer arithmetic (all data are dyadic rationals; scaled integrality is asserted, with a
    Fraction fallback).  It must be >= G, G = the exact value of the float target.  (For RELAX=rlt the
    rows contain T = G itself; they are valid for every U with max row l1-norm <= G.)
 3. Linear-infeasible leaves re-checked; local leaves: box inside [V - R, V + R] with V the exact image of
    the optimum (opt_defs, interval arithmetic) under the logged signed permutation, R = lemma radius.
Usage: python3 verify_general.py R_lemma(decimal or 0) file1.pkl [file2.pkl ...]
"""
import sys, pickle, math
from fractions import Fraction as F
import numpy as np
from mpmath import iv
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import bb, bb_general, bb_rlt, bb_rlt2, bb46, bb_canon2

iv.dps = 60
S = 60
TWO_S = 2 ** S

def to_int_scaled(x):
    v = float(x) * TWO_S
    k = math.floor(v)
    if k != v: return None
    return int(k)

def lp_bound(P, lo, hi, y, relax, T):
    if relax == 'rlt3':
        rows = bb_rlt2.build_rows3(P, lo, hi, T); L, U = bb_rlt2.var_bounds(P, lo, hi); NV = P['NV2']
    elif relax == 'rlt2':
        rows = bb_rlt2.build_rows(P, lo, hi, T); L, U = bb_rlt2.var_bounds(P, lo, hi); NV = P['NV2']
    elif relax == 'rlt':
        rows = bb_rlt.build_rows(P, lo, hi, T); L, U = bb_rlt.var_bounds(P, lo, hi); NV = P['NV2']
    else:
        rows = bb_general.build_rows(P, lo, hi); L, U = bb.var_bounds(P, lo, hi); NV = P['NV']
    if P.get('canon') == 2: rows = bb_canon2.replace_static(P, rows)
    assert len(rows) == len(y)
    # costs (scaled by 2^(2S))
    c = [0] * NV
    c[P['T']] = TWO_S * TWO_S
    for k in range(P['S0'], P['T']): c[k] = 10 * TWO_S * TWO_S
    if relax in ('rlt', 'rlt2', 'rlt3'): c[P['E']] = 10 * TWO_S * TWO_S
    r = c; yb = 0
    for (d, rhs), yi in zip(rows, y):
        if not (yi > 0): continue
        yint = math.floor(float(yi) * TWO_S)
        if yint == 0: continue
        for col, v in d.items():
            vi = to_int_scaled(v)
            if vi is None: return lp_bound_fraction(P, lo, hi, y, relax, T)
            r[col] += yint * vi
        ri = to_int_scaled(rhs)
        if ri is None: return lp_bound_fraction(P, lo, hi, y, relax, T)
        yb += yint * ri
    tot = 0
    for k in range(NV):
        if r[k] == 0: continue
        Li, Ui = to_int_scaled(L[k]), to_int_scaled(U[k])
        if Li is None or Ui is None: return lp_bound_fraction(P, lo, hi, y, relax, T)
        tot += min(r[k] * Li, r[k] * Ui)
    return F(tot - yb * TWO_S, TWO_S ** 3)

def lp_bound_fraction(P, lo, hi, y, relax, T):
    lo = [F(float(x)) for x in lo]; hi = [F(float(x)) for x in hi]; T = F(float(T))
    if relax == 'rlt3':
        rows = bb_rlt2.build_rows3(P, lo, hi, T); L, U = bb_rlt2.var_bounds(P, lo, hi); NV = P['NV2']
    elif relax == 'rlt2':
        rows = bb_rlt2.build_rows(P, lo, hi, T); L, U = bb_rlt2.var_bounds(P, lo, hi); NV = P['NV2']
    elif relax == 'rlt':
        rows = bb_rlt.build_rows(P, lo, hi, T); L, U = bb_rlt.var_bounds(P, lo, hi); NV = P['NV2']
    else:
        rows = bb_general.build_rows(P, lo, hi); L, U = bb.var_bounds(P, lo, hi); NV = P['NV']
    r = [F(0)] * NV; r[P['T']] += 1
    for k in range(P['S0'], P['T']): r[k] += 10
    if relax in ('rlt', 'rlt2', 'rlt3'): r[P['E']] += 10
    if P.get('canon') == 2: rows = bb_canon2.replace_static(P, rows)
    yb = F(0)
    for (d, rhs), yi in zip(rows, y):
        if not (yi > 0): continue
        yi = F(math.floor(float(yi) * TWO_S), TWO_S)
        for col, v in d.items(): r[col] += yi * v
        yb += yi * rhs
    return sum((min(r[k] * L[k], r[k] * U[k]) for k in range(NV) if r[k] != 0), F(0)) - yb

def exact_image(Wiv, tr, m, n):
    rp, rs, cp, cs = tr
    return [rs[a] * cs[b] * Wiv[rp[a]][cp[b]] for a in range(n) for b in range(m)]

def main():
    Rl = F(sys.argv[1]); files = sys.argv[2:]
    tot = dict(lp=0, lin=0, local=0, fail=0, minmargin=None)
    for fn in files:
        D = pickle.load(open(fn, 'rb'))
        m, n, relax, split = D['m'], D['n'], D.get('relax', 'plain'), D.get('split', 'widest')
        assert relax in ('rlt', 'rlt2', 'rlt3'); P = bb_rlt.setup(m, n); N = P['N']
        P['canon'] = D.get('canon', 1); lin_inf = bb_canon2.linear_infeasible if P['canon'] == 2 else bb.linear_infeasible
        if D['unresolved'] or D['timed_out']:
            print(fn, 'FAIL: run incomplete (unresolved or timed out)'); tot['fail'] += 1; continue
        T = float(D['target']); G = F(T)
        assert float(F(D['target_str'])) == T and D['root0'] == 'bb46.root_box'
        Wiv = None
        if D['leaves_local']:
            import opt_defs
            assert F(D['R_LOC']) <= Rl, 'R_LOC larger than the proved lemma radius'
            Wiv, giv = opt_defs.opt(m, n)['iv']()
            assert iv.mpf(G.numerator) / G.denominator >= giv, 'local leaves require G >= g*'
        leafset = {}
        for kind in ('leaves_lp', 'leaves_local', 'leaves_lin'):
            for t, arr in enumerate(D[kind]):
                leafset[tuple(np.asarray(arr, dtype=float).tolist())] = (kind, t)
        roots = bb46.root_boxes(P, G, P['canon'])
        stack = [roots[k] for k in D['roots']]
        splits = D.get('splits', []); sp_ptr = 0
        seen = 0
        while stack:
            l, h = stack.pop()
            kk = tuple(l.tolist()) + tuple(h.tolist())
            if kk in leafset:
                kind, t = leafset.pop(kk); seen += 1
                if kind == 'leaves_lp':
                    bnd = lp_bound(P, l, h, D['duals'][t], relax, T)
                    if bnd < G: tot['fail'] += 1; print('LP leaf fails', fn, t, float(bnd - G))
                    mg = float(bnd - G); tot['minmargin'] = mg if tot['minmargin'] is None else min(mg, tot['minmargin'])
                    tot['lp'] += 1
                elif kind == 'leaves_lin':
                    if not lin_inf(P, l, h): tot['fail'] += 1; print('lin leaf fails', fn, t)
                    tot['lin'] += 1
                else:
                    V = exact_image(Wiv, D['transf'][D['local_idx'][t]], m, n)
                    Ri = iv.mpf(Rl.numerator) / Rl.denominator
                    ok = all((iv.mpf(float(l[q])) >= V[q] - Ri) and (iv.mpf(float(h[q])) <= V[q] + Ri) for q in range(N))
                    if not ok: tot['fail'] += 1; print('local leaf fails', fn, t)
                    tot['local'] += 1
                continue
            if split == 'gap':
                if sp_ptr >= len(splits):
                    tot['fail'] += 1; print('uncovered box (no split left)', fn, l.tolist(), h.tolist()); continue
                q = int(splits[sp_ptr]); sp_ptr += 1
            else:
                q = int(np.argmax(h - l))
            if h[q] - l[q] < 1e-4:
                tot['fail'] += 1; print('uncovered box', fn, l.tolist(), h.tolist()); continue
            mid = 0.5 * (l[q] + h[q])
            h1 = h.copy(); h1[q] = mid; l2 = l.copy(); l2[q] = mid
            stack += [(l, h1), (l2, h)]
        if leafset:
            tot['fail'] += 1; print('FAIL: unused leaves', len(leafset))
        if split == 'gap' and sp_ptr != len(splits):
            tot['fail'] += 1; print('FAIL: unused splits', len(splits) - sp_ptr)
        print(fn, 'replayed leaves', seen, dict(tot), flush=True)
    print('TOTAL', tot, 'PASS' if tot['fail'] == 0 else 'FAIL', flush=True)

if __name__ == '__main__':
    main()
