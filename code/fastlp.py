"""Faster LP solve for bb_general_fast.py (RELAX=rlt): vectorised construction of exactly the rows of
bb_rlt.build_rows (same order, same float values; checked by fastlp_test.py) and of bb_rlt.var_bounds, solved with
highspy directly, optionally warm-started from the parent box's basis. Only speed changes: the duals are re-checked
by verify_general.py, which rebuilds every row itself with bb_rlt.build_rows in exact arithmetic."""
import numpy as np
import highspy
from scipy.sparse import csr_matrix
import bb, bb_rlt

M_PEN = bb.M_PEN
INF = highspy.kHighsInf

def prepare(P):
    m, n, N, PAIRS, vid, wid, S0, T, aid, E = (P[k] for k in ('m', 'n', 'N', 'PAIRS', 'vid', 'wid', 'S0', 'T', 'aid', 'E'))
    kidx = {pq: k for k, pq in enumerate(PAIRS)}
    # static rows 1-5 of bb.build_rows (all rhs 0)
    st = []
    for j in range(n):
        d = {N + vid(j, i): 1 for i in range(m)}; d[T] = -1; st.append(d)
    for q in range(N):
        st.append({q: 1, N + q: -1}); st.append({q: -1, N + q: -1})
    for q in range(1, N):
        st.append({q: 1, 0: -1}); st.append({q: -1, 0: -1})
    for j in range(1, n - 1): st.append({vid(j + 1, 0): 1, vid(j, 0): -1})
    for i in range(1, m - 1): st.append({vid(0, i + 1): 1, vid(0, i): -1})
    # trailing rows: block 7, R1, R2, R3 (R3 has the constant -T on z_jp, filled per call); R4 per call
    tr = []; trb = []; r3pos = []
    for k, (p, q) in enumerate(PAIRS):
        dlt = 1 if p == q else 0
        d = {wid(j, k): 1 for j in range(n)}; d[S0 + k] = -1; tr.append(d); trb.append(dlt)
        d = {wid(j, k): -1 for j in range(n)}; d[S0 + k] = -1; tr.append(d); trb.append(-dlt)
    for j in range(n):
        d = {wid(j, kidx[(p, p)]): 1 for p in range(m)}; d[E] = -1; tr.append(d); trb.append(1)
    for (j, k), a in aid.items():
        tr.append({wid(j, k): 1, a: -1}); trb.append(0); tr.append({wid(j, k): -1, a: -1}); trb.append(0)
    for j in range(n):
        for p in range(m):
            d = {wid(j, kidx[(p, p)]): 1}
            for q in range(m):
                if q != p: d[aid[(j, kidx[(min(p, q), max(p, q))])]] = 1
            d[N + vid(j, p)] = None; d[E] = -1; tr.append(d); trb.append(0)
    def flat(rows):
        ri, ci, vv = [], [], []
        for r, d in enumerate(rows):
            for c, v in d.items(): ri.append(r); ci.append(c); vv.append(np.nan if v is None else v)
        return np.array(ri), np.array(ci), np.array(vv, dtype=float)
    P['f_st'] = flat(st); P['f_nst'] = len(st)
    P['f_tr'] = flat(tr); P['f_ntr'] = len(tr); P['f_trb'] = np.array(trb, dtype=float)
    P['f_trT'] = np.isnan(P['f_tr'][2])
    # block 6 indices, in (j, k) order
    X, Y, W, DG = [], [], [], []
    for j in range(n):
        for k, (p, q) in enumerate(PAIRS):
            X.append(vid(j, p)); Y.append(vid(j, q)); W.append(wid(j, k)); DG.append(p == q)
    P['f_X'], P['f_Y'], P['f_W'], P['f_DG'] = np.array(X), np.array(Y), np.array(W), np.array(DG)
    # a_jk bound sources
    P['f_A'] = np.array([a for (j, k), a in aid.items()]); P['f_Aw'] = np.array([wid(j, k) for (j, k), a in aid.items()])
    c = np.zeros(P['NV2']); c[T] = 1; c[S0:T] = M_PEN; c[E] = M_PEN
    P['f_c'] = c
    P['f_ready'] = True

def build(P, lo, hi, T):
    """Returns (ri, ci, vv, b, nrows) equal to bb_rlt.build_rows(P, lo, hi, T)."""
    N = P['N']; X, Y, W, DG = P['f_X'], P['f_Y'], P['f_W'], P['f_DG']
    lx, ux, ly, uy = lo[X], hi[X], lo[Y], hi[Y]
    cross = DG & (lx < 0) & (0 < ux)
    cnt = np.where(DG, 4 + cross, 4)
    off = np.concatenate([[0], np.cumsum(cnt)[:-1]]) + P['f_nst']
    n6 = int(cnt.sum())
    R, C, V, B = [], [], [], []
    # diagonal entries
    d = DG
    o, x, w = off[d], X[d], W[d]; a, u = lx[d], ux[d]; mid = (a + u) / 2; cr = cross[d]
    for t, cc in enumerate((a, u, mid)):
        R += [o + t, o + t]; C += [x, w]; V += [2 * cc, -np.ones_like(cc)]; B.append((o + t, cc * cc))
    oc, xc, wc, ac = o[cr], x[cr], w[cr], a[cr]
    z = 0 * ac
    R += [oc + 3, oc + 3]; C += [xc, wc]; V += [2 * z, -np.ones_like(z)]; B.append((oc + 3, z * z))
    os_ = o + 3 + cr
    R += [os_, os_]; C += [w, x]; V += [np.ones_like(a), -(a + u)]; B.append((os_, -a * u))
    # off-diagonal entries
    e = ~DG
    o, x, y, w = off[e], X[e], Y[e], W[e]; Lx, Ux, Ly, Uy = lx[e], ux[e], ly[e], uy[e]
    one = np.ones_like(Lx)
    R += [o, o, o]; C += [y, x, w]; V += [Lx, Ly, -one]; B.append((o, Lx * Ly))
    R += [o + 1] * 3; C += [y, x, w]; V += [Ux, Uy, -one]; B.append((o + 1, Ux * Uy))
    R += [o + 2] * 3; C += [w, y, x]; V += [one, -Ux, -Ly]; B.append((o + 2, -Ux * Ly))
    R += [o + 3] * 3; C += [w, y, x]; V += [one, -Lx, -Uy]; B.append((o + 3, -Lx * Uy))
    base = P['f_nst'] + n6
    ri0, ci0, vv0 = P['f_st']
    ri1, ci1, vv1 = P['f_tr']
    vv1 = np.where(P['f_trT'], -T, vv1)
    r4 = base + P['f_ntr'] + np.arange(N)
    q = np.arange(N); l, h = lo, hi; al, au = np.abs(l), np.abs(h)
    ri = np.concatenate([ri0] + R + [ri1 + base, r4, r4])
    ci = np.concatenate([ci0] + C + [ci1, N + q, q])
    vv = np.concatenate([vv0] + V + [vv1, h - l, -(au - al)])
    nrows = base + P['f_ntr'] + N
    b = np.zeros(nrows)
    for rr, val in B: b[rr] = val
    b[base:base + P['f_ntr']] = P['f_trb']
    b[r4] = al * (h - l) - (au - al) * l
    return ri, ci, vv, b, nrows

def bounds(P, lo, hi):
    """Equal to bb_rlt.var_bounds(P, lo, hi) (as float arrays)."""
    N, NV2 = P['N'], P['NV2']; X, Y, W, DG = P['f_X'], P['f_Y'], P['f_W'], P['f_DG']
    L = np.zeros(NV2); U = np.zeros(NV2)
    L[:N], U[:N] = lo, hi
    L[N:2 * N] = 0 * lo; U[N:2 * N] = 1
    pr = np.stack([lo[X] * lo[Y], lo[X] * hi[Y], hi[X] * lo[Y], hi[X] * hi[Y]])
    a, b = pr.min(0), pr.max(0)
    a = np.where(DG & (lo[X] < 0) & (0 < hi[X]), 0 * a, a)
    L[W], U[W] = a, b
    S0, T = P['S0'], P['T']
    L[S0:T] = 0; U[S0:T] = 2
    L[T] = 0; U[T] = P['m']
    L[P['f_A']] = 0; U[P['f_A']] = np.maximum(np.abs(L[P['f_Aw']]), np.abs(U[P['f_Aw']]))
    L[P['E']] = 0; U[P['E']] = 4
    return L, U

def solve(P, lo, hi, T, basis=None):
    """Returns (value, y, x, basis); y >= 0 duals of the <= rows (same convention as bb_rlt.solve)."""
    if not P.get('f_ready'): prepare(P)
    ri, ci, vv, b, nr = build(P, lo, hi, T)
    NV = P['NV2']
    A = csr_matrix((vv, (ri, ci)), shape=(nr, NV))
    L, U = bounds(P, lo, hi)
    for attempt in (0, 1):
        h = highspy.Highs(); h.setOptionValue('output_flag', False)
        lp = highspy.HighsLp()
        lp.num_col_ = NV; lp.num_row_ = nr
        lp.col_cost_ = P['f_c']; lp.col_lower_ = L; lp.col_upper_ = U
        lp.row_lower_ = np.full(nr, -INF); lp.row_upper_ = b
        lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
        lp.a_matrix_.start_ = A.indptr; lp.a_matrix_.index_ = A.indices; lp.a_matrix_.value_ = A.data
        lp.a_matrix_.num_col_ = NV; lp.a_matrix_.num_row_ = nr
        h.passModel(lp)
        if attempt == 0 and basis is not None and len(basis.row_status) == nr:
            h.setBasis(basis)
        h.run()
        if h.getModelStatus() == highspy.HighsModelStatus.kOptimal:
            sol = h.getSolution()
            return h.getInfo().objective_function_value, -np.array(sol.row_dual), np.array(sol.col_value), h.getBasis()
        if basis is None: break
    v, y, x = bb_rlt.solve(P, lo, hi, T, True)      # fallback: scipy, as in bb_general
    return v, y, x, None
