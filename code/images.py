"""Canonical images of an n x m matrix W under signed row/column permutations.
Canonical form (as in bb.py):  U11 = max|U| ;  U21 >= ... >= Un1 >= 0 ;  U12 >= ... >= U1m >= 0.
Returns a list of (row_perm, row_signs, col_perm, col_signs) with image V[j,i] = rs[j]*cs[i]*W[rp[j], cp[i]],
deduplicated by the float image.  Enumerates only transformations that can give canonical form
(pivot = a max-abs entry; signs forced by nonzero entries, free on zeros; orders free within ties)."""
import itertools
import numpy as np

def canonical_images(Wf, tol=1e-9):
    n, m = Wf.shape
    A = np.abs(Wf); mx = A.max()
    out = {}
    for (r0, c0) in zip(*np.where(A > mx - tol)):
        for s0 in (1, -1):                       # sign of row r0; column c0 sign then fixed by U11 > 0
            rs0 = s0; cs0 = int(np.sign(Wf[r0, c0])) * s0
            # column-1 entries of other rows (after column sign cs0); row signs make them >= 0
            rows = [j for j in range(n) if j != r0]
            cols = [i for i in range(m) if i != c0]
            colv = {j: abs(Wf[j, c0]) for j in rows}
            rowv = {i: abs(Wf[r0, i]) for i in cols}
            # row orderings: sort by colv desc, all permutations within ties
            def tie_orders(items, val):
                srt = sorted(items, key=lambda t: -val[t])
                groups = []
                for t in srt:
                    if groups and abs(val[groups[-1][0]] - val[t]) < tol: groups[-1].append(t)
                    else: groups.append([t])
                for combo in itertools.product(*[list(itertools.permutations(g)) for g in groups]):
                    yield [t for g in combo for t in g]
            for rord in tie_orders(rows, colv):
                rp = [r0] + rord
                for cord in tie_orders(cols, rowv):
                    cp = [c0] + cord
                    # signs
                    rfree = [j for j in rord if colv[j] < tol]
                    cfree = [i for i in cord if rowv[i] < tol]
                    rsd = {r0: rs0}; csd = {c0: cs0}
                    for j in rord:
                        if colv[j] >= tol: rsd[j] = int(np.sign(Wf[j, c0])) * cs0
                    for i in cord:
                        if rowv[i] >= tol: csd[i] = int(np.sign(Wf[r0, i])) * rs0
                    for rsf in itertools.product((1, -1), repeat=len(rfree)):
                        for j, s in zip(rfree, rsf): rsd[j] = s
                        for csf in itertools.product((1, -1), repeat=len(cfree)):
                            for i, s in zip(cfree, csf): csd[i] = s
                            rs = [rsd[j] for j in rp]; cs = [csd[i] for i in cp]
                            V = np.array([[rs[a] * cs[b] * Wf[rp[a], cp[b]] for b in range(m)] for a in range(n)])
                            key = tuple(np.round(V.ravel(), 10))
                            if key not in out: out[key] = (tuple(rp), tuple(rs), tuple(cp), tuple(cs))
    keys = sorted(out)
    return np.array(keys), [out[k] for k in keys]

def is_canonical(V, tol=1e-9):
    if V[0, 0] < np.abs(V).max() - tol: return False
    c1 = V[1:, 0]
    if np.any(c1 < -tol) or np.any(np.diff(c1) > tol): return False
    if np.any(V[0, 1:] < -tol) or np.any(np.diff(V[0, 1:]) > tol): return False
    return True
