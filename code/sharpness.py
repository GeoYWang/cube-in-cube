"""First-order (sharpness) test at the conjectured optimum of g(3,5).
g'(U*;D) = max_j sum_i [ sign(U_ji) D_ji  if U_ji != 0 else |D_ji| ],  D tangent: U*^T D + D^T U* = 0.
Sharp minimum iff min_{D tangent, ||D||_inf<=1} max_j g'_j(D) > 0 (and = 0 only at D = 0).
We solve: min s  s.t. g'_j(D) <= s for all j, tangent, box, plus normalisation sum_k w_k.D = 1 over random w
(several random normalisations); the minimum being > 0 for all shows no first-order descent direction.
"""
import numpy as np
from scipy.optimize import linprog
r2 = np.sqrt(2); r3 = np.sqrt(3)
a = (2*r3 - r2)/10; b = 1/r2 + a
U = np.array([[0,-1/r2, a],[1/r2,0,a],[0,-1/r2,-a],[0,0,b],[1/r2,0,-a]])
n, m = U.shape
print('UtU', np.round(U.T@U, 14).tolist(), 'row l1', np.abs(U).sum(1))
# variables: D (n*m), z (n*m) with z>=|D| used only where U==0, s
N = n*m
def solve(wvec):
    nv = 2*N + 1
    c = np.zeros(nv); c[-1] = 1
    A = []; bb = []
    for j in range(n):
        row = np.zeros(nv)
        for i in range(m):
            k = j*m+i
            if abs(U[j,i]) > 1e-12: row[k] = np.sign(U[j,i])
            else: row[N+k] = 1
        row[-1] = -1
        A.append(row); bb.append(0)
    for k in range(N):  # z >= D, z >= -D
        r = np.zeros(nv); r[k] = 1; r[N+k] = -1; A.append(r); bb.append(0)
        r = np.zeros(nv); r[k] = -1; r[N+k] = -1; A.append(r); bb.append(0)
    Aeq = []; beq = []
    for p in range(m):
        for q in range(p, m):
            r = np.zeros(nv)
            for j in range(n):
                r[j*m+q] += U[j,p]; r[j*m+p] += U[j,q]
            Aeq.append(r); beq.append(0)
    r = np.zeros(nv); r[:N] = wvec; Aeq.append(r); beq.append(1)
    bounds = [(-1,1)]*N + [(0,1)]*N + [(None,None)]
    res = linprog(c, A_ub=np.array(A), b_ub=bb, A_eq=np.array(Aeq), b_eq=beq, bounds=bounds, method='highs')
    return res.fun if res.status == 0 else None
rng = np.random.default_rng(0)
vals = [solve(rng.standard_normal(N)) for _ in range(300)]
vals = [v for v in vals if v is not None]
print('min over normalisations of min-max directional derivative:', min(vals), 'count', len(vals))

# Rigorous-style check (floating LP): the cone {D tangent : g'_j(D) <= 0 for all j} is {0}
def cone_extent():
    nv = 2*N
    A = []; bb = []
    for j in range(n):
        row = np.zeros(nv)
        for i in range(m):
            k = j*m+i
            if abs(U[j,i]) > 1e-12: row[k] = np.sign(U[j,i])
            else: row[N+k] = 1
        A.append(row); bb.append(0)
    for k in range(N):
        r = np.zeros(nv); r[k] = 1; r[N+k] = -1; A.append(r); bb.append(0)
        r = np.zeros(nv); r[k] = -1; r[N+k] = -1; A.append(r); bb.append(0)
    Aeq = []
    for p in range(m):
        for q in range(p, m):
            r = np.zeros(nv)
            for j in range(n):
                r[j*m+q] += U[j,p]; r[j*m+p] += U[j,q]
            Aeq.append(r)
    best = 0
    for k in range(N):
        for sgn in (1,-1):
            c = np.zeros(nv); c[k] = -sgn
            res = linprog(c, A_ub=np.array(A), b_ub=bb, A_eq=np.array(Aeq), b_eq=np.zeros(len(Aeq)),
                          bounds=[(-1,1)]*N+[(0,1)]*N, method='highs')
            best = max(best, -res.fun)
    return best
print('max |D_k| over descent cone (0 means sharp):', cone_extent())
