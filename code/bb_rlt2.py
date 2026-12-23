"""RELAX=rlt2: the rows of bb_rlt.build_rows followed by N extra rows (valid for canonical U in the box):
  (R5) w_jpp - M_q z_q <= 0,   q = (j,p),  M_q = min(max(|l_q|, |u_q|), u_0)
       (|x| <= M_q since x is in [l_q,u_q] and |x| <= U11 <= u_0; then x^2 <= M_q |x|).
Variables and bounds as bb_rlt. Used by bb46.py / fastlp2.py (fast float rows) and verify46.py (exact rows)."""
import bb_rlt

setup = bb_rlt.setup
var_bounds = bb_rlt.var_bounds

def extra_rows(P, lo, hi):
    m, N, wid, PAIRS = P['m'], P['N'], P['wid'], P['PAIRS']
    kidx = {pq: k for k, pq in enumerate(PAIRS)}
    rows = []
    for q in range(N):
        j, p = divmod(q, m)
        M = min(max(abs(lo[q]), abs(hi[q])), hi[0])
        rows.append(({wid(j, kidx[(p, p)]): 1, N + q: -M}, 0 * M))
    return rows

def build_rows(P, lo, hi, T):
    return bb_rlt.build_rows(P, lo, hi, T) + extra_rows(P, lo, hi)

# ---- RELAX=rlt3: rlt2 rows followed by rows that use z = |U| directly (2026-12-23) ----
# With zl_q = (0 if l_q < 0 < u_q else min(|l_q|, |u_q|)) <= |x_q| <= zu_q = M_q:
#  (R6) a_jk >= zl_p z_q + zl_q z_p - zl_p zl_q,  a_jk >= zu_p z_q + zu_q z_p - zu_p zu_q   (McCormick for a = z_p z_q)
#  (R7) w_jpp >= 2 c z_p - c^2 for c in (zl_p, zu_p, (zl_p + zu_p)/2)                       (tangents of z^2)
# Valid since a true point has a_jk = |U_jp U_jq| = z_p z_q and w_jpp = z_p^2.
def zbounds(P, lo, hi):
    N = P['N']
    zl, zu = [], []
    for q in range(N):
        zu.append(min(max(abs(lo[q]), abs(hi[q])), hi[0]))
        zl.append(0 * lo[q] if (lo[q] < 0 < hi[q]) else min(abs(lo[q]), abs(hi[q])))
    return zl, zu

def extra_rows3(P, lo, hi):
    m, n, N, wid, PAIRS, vid, aid = (P[k] for k in ('m', 'n', 'N', 'wid', 'PAIRS', 'vid', 'aid'))
    kidx = {pq: k for k, pq in enumerate(PAIRS)}
    zl, zu = zbounds(P, lo, hi)
    rows = []
    for (j, k), a in aid.items():
        p, q = PAIRS[k]; x, y = vid(j, p), vid(j, q)
        for bd in (zl, zu):
            rows.append(({N + x: bd[y], N + y: bd[x], a: -1}, bd[x] * bd[y]))
    for q in range(N):
        j, p = divmod(q, m)
        w = wid(j, kidx[(p, p)])
        for c in (zl[q], zu[q], (zl[q] + zu[q]) / 2):
            rows.append(({N + q: 2 * c, w: -1}, c * c))
    return rows

def build_rows3(P, lo, hi, T):
    return build_rows(P, lo, hi, T) + extra_rows3(P, lo, hi)
