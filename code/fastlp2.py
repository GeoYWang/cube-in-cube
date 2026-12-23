"""fastlp.solve with the optional extra rows R5 of bb_rlt2 appended (same order and float values as
bb_rlt2.build_rows; checked by fastlp2_test in this file's __main__)."""
import numpy as np
import highspy
from scipy.sparse import csr_matrix
import fastlp, bb_rlt, bb_rlt2

INF = highspy.kHighsInf

def build(P, lo, hi, T, extra):
    ri, ci, vv, b, nr = fastlp.build(P, lo, hi, T)
    if not extra: return ri, ci, vv, b, nr
    if extra == 3:
        ri, ci, vv, b, nr = build(P, lo, hi, T, True)
        return build3(P, lo, hi, ri, ci, vv, b, nr)
    N, m = P['N'], P['m']
    if 'f2_W' not in P:
        kidx = {pq: k for k, pq in enumerate(P['PAIRS'])}
        P['f2_W'] = np.array([P['wid'](q // m, kidx[(q % m, q % m)]) for q in range(N)])
    q = np.arange(N)
    M = np.minimum(np.maximum(np.abs(lo), np.abs(hi)), hi[0])
    r = nr + q
    ri = np.concatenate([ri, r, r]); ci = np.concatenate([ci, P['f2_W'], N + q])
    vv = np.concatenate([vv, np.ones(N), -M]); b = np.concatenate([b, np.zeros(N)])
    return ri, ci, vv, b, nr + N

def build3(P, lo, hi, ri, ci, vv, b, nr):
    N, m = P['N'], P['m']
    if 'f3_x' not in P:
        X, Y, A = [], [], []
        for (j, k), a in P['aid'].items():
            p, q = P['PAIRS'][k]; X.append(P['vid'](j, p)); Y.append(P['vid'](j, q)); A.append(a)
        P['f3_x'], P['f3_y'], P['f3_a'] = np.array(X), np.array(Y), np.array(A)
    X, Y, A = P['f3_x'], P['f3_y'], P['f3_a']
    al, ah = np.abs(lo), np.abs(hi)
    zu = np.minimum(np.maximum(al, ah), hi[0])
    zl = np.where((lo < 0) & (0 < hi), 0.0, np.minimum(al, ah))
    K = len(A)
    R, C, V, B = [], [], [], []
    r0 = nr + 2 * np.arange(K)
    for t, bd in enumerate((zl, zu)):
        r = r0 + t
        R += [r, r, r]; C += [N + X, N + Y, A]; V += [bd[Y], bd[X], -np.ones(K)]; B.append((r, bd[X] * bd[Y]))
    nr2 = nr + 2 * K
    q = np.arange(N); r0 = nr2 + 3 * q
    for t, c in enumerate((zl, zu, (zl + zu) / 2)):
        r = r0 + t
        R += [r, r]; C += [N + q, P['f2_W']]; V += [2 * c, -np.ones(N)]; B.append((r, c * c))
    nr3 = nr2 + 3 * N
    bb_ = np.zeros(nr3); bb_[:nr] = b
    for rr, val in B: bb_[rr] = val
    return np.concatenate([ri] + R), np.concatenate([ci] + C), np.concatenate([vv] + V), bb_, nr3

def solve(P, lo, hi, T, basis=None, extra=True):
    if not P.get('f_ready'): fastlp.prepare(P)
    ri, ci, vv, b, nr = build(P, lo, hi, T, extra)
    NV = P['NV2']
    A = csr_matrix((vv, (ri, ci)), shape=(nr, NV))
    L, U = fastlp.bounds(P, lo, hi)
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
    return -np.inf, None, None, None   # no certificate: the node is split (never a leaf)

if __name__ == '__main__':
    import sys
    from scipy.sparse import coo_matrix
    rng = np.random.default_rng(1)
    m, n = 4, 6
    P = bb_rlt.setup(m, n); fastlp.prepare(P); T = 0.9
    bad = 0; EX = int(sys.argv[1]) if len(sys.argv) > 1 else True
    for t in range(300):
        lo = np.round(rng.uniform(-1, 1, P['N']) * 64) / 64; hi = lo + np.round(rng.uniform(0, 1, P['N']) * 64) / 64
        lo[0] = abs(lo[0]); hi[0] = max(hi[0], lo[0] + 0.25)
        ri, ci, vv, b, nr = build(P, lo, hi, T, EX)
        A = coo_matrix((vv, (ri, ci)), shape=(nr, P['NV2'])).toarray()
        rows = (bb_rlt2.build_rows3 if EX == 3 else bb_rlt2.build_rows)(P, list(lo), list(hi), T)
        assert len(rows) == nr
        A2 = np.zeros_like(A); b2 = np.zeros(nr)
        for r, (d, rhs) in enumerate(rows):
            for c, v in d.items(): A2[r, c] += v
            b2[r] = rhs
        if not (np.array_equal(A, A2) and np.array_equal(b, b2)): bad += 1
    print('fastlp2 vs bb_rlt2 rows: 300 boxes, mismatches', bad)

def prepare_canon2(P):
    """fastlp.prepare with the static rows replaced by bb_canon2.static_rows (canonical form v2)."""
    import bb_canon2
    fastlp.prepare(P)
    st = bb_canon2.static_rows(P)
    ri, ci, vv = [], [], []
    for r, (d, rhs) in enumerate(st):
        assert rhs == 0
        for c, v in d.items(): ri.append(r); ci.append(c); vv.append(v)
    P['f_st'] = (np.array(ri), np.array(ci), np.array(vv, dtype=float)); P['f_nst'] = len(st)
