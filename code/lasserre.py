"""Moment (Lasserre) relaxation test for a lower bound on g(m,n).

Variables x = entries of U (n x m).  Constraints:
  t - sigma.row_j >= 0  for all j, sigma in {+-1}^m     (row l1-norms <= t)
  U^T U = I                                             (orthonormal columns)
For a fixed t, if the level-d moment relaxation is infeasible, then g(m,n) > t, i.e.
f(m,n) < 1/t.  Bisection on t.
Usage: python3 lasserre.py m n level tlo thi
"""
import sys, itertools
import numpy as np
import cvxpy as cp

def monomials(nv, deg):
    out = [()]
    for d in range(1, deg + 1):
        out += list(itertools.combinations_with_replacement(range(nv), d))
    return out

def build(m, n, level, t):
    nv = n * m
    var = lambda j, i: j * m + i
    idx = {}
    def key(mono):
        return tuple(sorted(mono))
    allm = monomials(nv, 2 * level)
    for k, mono in enumerate(allm):
        idx[key(mono)] = k
    y = cp.Variable(len(allm))
    cons = [y[idx[()]] == 1]
    basis = monomials(nv, level)
    B = len(basis)
    # moment matrix
    Mrows = [[idx[key(a + b)] for b in basis] for a in basis]
    M = cp.reshape(y[np.array(Mrows).ravel()], (B, B), order='C')
    cons.append(M >> 0)
    # localizing matrices for linear inequalities: basis of degree level-1
    lb = monomials(nv, level - 1)
    L = len(lb)
    signs = list(itertools.product([-1, 1], repeat=m))
    # by symmetry sigma and -sigma give the same set of constraints up to sign of row; keep all
    for j in range(n):
        for s in signs:
            # g(x) = t - sum_i s_i x_{j,i}
            ent = []
            for a in lb:
                rowe = []
                for b in lb:
                    ab = a + b
                    e = t * y[idx[key(ab)]]
                    for i in range(m):
                        e = e - s[i] * y[idx[key(ab + (var(j, i),))]]
                    rowe.append(e)
                ent.append(rowe)
            cons.append(cp.bmat(ent) >> 0)
    # equalities: (U^T U - I)_{ab} * monomial = 0 for monomials of degree <= 2*level-2
    eb = monomials(nv, 2 * level - 2)
    for a in range(m):
        for b in range(a, m):
            for mono in eb:
                e = 0
                for j in range(n):
                    e = e + y[idx[key(mono + (var(j, a), var(j, b)))]]
                if a == b:
                    e = e - y[idx[key(mono)]]
                cons.append(e == 0)
    return cp.Problem(cp.Minimize(0), cons)

def feasible(m, n, level, t):
    P = build(m, n, level, t)
    P.solve(solver=cp.CLARABEL)
    return P.status

if __name__ == '__main__':
    m, n, level = map(int, sys.argv[1:4])
    lo, hi = float(sys.argv[4]), float(sys.argv[5])
    for it in range(14):
        t = (lo + hi) / 2
        st = feasible(m, n, level, t)
        print(f't={t:.8f} 1/t={1/t:.8f} status={st}', flush=True)
        if st in ('infeasible', 'infeasible_inaccurate'):
            lo = t
        else:
            hi = t
    print('relaxation lower bound on g ~', lo, ' => f <=', 1 / lo)
