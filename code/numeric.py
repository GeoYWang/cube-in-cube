"""Numerical search for f(m,n), the largest edge of an m-cube inside the unit n-cube.

Reformulation (exact): an m-cube of edge s with centre c and orthonormal edge directions
u_1..u_m (the columns of an n x m matrix U with U^T U = I) lies in [0,1]^n iff for every
coordinate j:  s * sum_i |U[j,i]| <= 2*min(c_j, 1-c_j), and c_j = 1/2 is optimal.  Hence

    f(m,n) = 1 / g(m,n),   g(m,n) = min_{U^T U = I} max_j ||row_j(U)||_1 .

Local solver: SLSQP on the epigraph  min t  s.t.  sigma . row_j <= t  (all sign vectors sigma),
U^T U = I.  Many random starts.
Usage: python3 numeric.py m n starts seed
"""
import sys, itertools, json
import numpy as np
from scipy.optimize import minimize

def g_of(U):
    return np.abs(U).sum(axis=1).max()

def local(U0, m, n):
    signs = np.array(list(itertools.product([-1, 1], repeat=m)), dtype=float)
    iu = np.triu_indices(m)
    def unpack(x):
        return x[:-1].reshape(n, m), x[-1]
    def obj(x):
        return x[-1]
    def obj_grad(x):
        gr = np.zeros_like(x); gr[-1] = 1; return gr
    def ineq(x):
        U, t = unpack(x)
        return (t - U @ signs.T).ravel()          # n * 2^m values >= 0
    def ineq_jac(x):
        J = np.zeros((n * len(signs), x.size))
        k = 0
        for j in range(n):
            for s in signs:
                J[k, j * m:(j + 1) * m] = -s
                J[k, -1] = 1
                k += 1
        return J
    Jin = ineq_jac(np.zeros(n * m + 1))
    def eq(x):
        U, _ = unpack(x)
        return (U.T @ U - np.eye(m))[iu]
    def eq_jac(x):
        U, _ = unpack(x)
        rows = []
        for a, b in zip(*iu):
            G = np.zeros((n, m))
            G[:, a] += U[:, b]
            G[:, b] += U[:, a]
            rows.append(np.append(G.ravel(), 0.0))
        return np.array(rows)
    x0 = np.append(U0.ravel(), g_of(U0))
    res = minimize(obj, x0, jac=obj_grad, method='SLSQP',
                   constraints=[{'type': 'ineq', 'fun': ineq, 'jac': lambda x: Jin},
                                {'type': 'eq', 'fun': eq, 'jac': eq_jac}],
                   options={'maxiter': 2000, 'ftol': 1e-15})
    U, _ = unpack(res.x)
    # re-orthonormalise (polar factor) and report the true objective
    W, _, Vt = np.linalg.svd(U, full_matrices=False)
    U = W @ Vt
    return U, g_of(U)

def main():
    m, n, starts, seed = map(int, sys.argv[1:5])
    rng = np.random.default_rng(seed)
    best = (np.inf, None)
    vals = []
    for k in range(starts):
        A = rng.standard_normal((n, m))
        U0, _ = np.linalg.qr(A)
        try:
            U, g = local(U0, m, n)
        except Exception:
            continue
        vals.append(g)
        if g < best[0] - 1e-13:
            best = (g, U)
    vals = np.sort(np.array(vals))
    g, U = best
    print(json.dumps({'m': m, 'n': n, 'starts': starts, 'seed': seed,
                      'g_best': g, 'f_best': 1 / g,
                      'lowest_10_g': vals[:10].tolist(),
                      'frac_within_1e-9': float(np.mean(vals < g + 1e-9)),
                      'U': U.tolist()}))

if __name__ == '__main__':
    main()
