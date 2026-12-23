"""All signed row/column permutation images of W that are in canonical form v2 (bb_canon2), up to tolerance.
Same output format as images.canonical_images: (array of flattened images, list of (rp, rs, cp, cs)) with
V[a, b] = rs[a] * cs[b] * W[rp[a], cp[b]]. (Any image may be used for local leaves: the local lemma holds around
every signed-permutation image of W; this list only has to contain the ones met in the canonical-v2 domain.)"""
import itertools
import numpy as np

def is_canonical_v2(V, tol=1e-9):
    n, m = V.shape; A = np.abs(V)
    for k in range(m):
        if A[k, k] < A[k:, k:].max() - tol or V[k, k] < -tol: return False
    for k in range(1, m):
        if V[k - 1, k] < -tol: return False
    c = V[m:, m - 1]
    if np.any(c < -tol) or np.any(np.diff(c) > tol): return False
    return True

def canonical_images_v2(Wf, tol=1e-9):
    n, m = Wf.shape
    out = {}
    for rp in itertools.permutations(range(n)):
        Wr = Wf[list(rp)]
        for cp in itertools.permutations(range(m)):
            A = np.abs(Wr[:, list(cp)])
            if any(A[k, k] < A[k:, k:].max() - tol for k in range(m)): continue
            if np.any(np.diff(A[m:, m - 1]) > tol): continue
            B = Wr[:, list(cp)]
            for rs in itertools.product((1, -1), repeat=n):
                for cs in itertools.product((1, -1), repeat=m - 1):
                    cs = (1,) + cs
                    V = np.array(rs)[:, None] * np.array(cs)[None, :] * B
                    if is_canonical_v2(V, tol):
                        key = tuple(np.round(V.ravel(), 10))
                        if key not in out: out[key] = (tuple(rp), tuple(rs), tuple(cp), tuple(cs))
    keys = sorted(out)
    return np.array(keys), [out[k] for k in keys]

if __name__ == '__main__':
    import sys, time, opt_defs
    m, n = int(sys.argv[1]), int(sys.argv[2])
    W, g = opt_defs.float_W(m, n); t = time.time()
    imgs, tr = canonical_images_v2(W)
    for V, (rp, rs, cp, cs) in zip(imgs, tr):
        V2 = np.array([[rs[a] * cs[b] * W[rp[a], cp[b]] for b in range(m)] for a in range(n)])
        assert np.allclose(V, V2.ravel())
    print((m, n), 'v2 images', len(imgs), 'sec', round(time.time() - t, 1))
