"""Local lemma at the optimum W of g(3,5).

Global inequality (exact, every U):  ||row_j(U)||_1 >= sum_{i: W_ji!=0} sign(W_ji) U_ji + sum_{i: W_ji=0} |U_ji|
                                                   = g* + phi_j(U - W),
because every row of W has l1-norm g*.  Hence g(U) >= g* + max_j phi_j(D), D = U - W.
If U, W are both orthonormal: W^T D + D^T W = -D^T D, and |(D^T D)_pq| <= n*||D||_max^2.
Claim(r): every D != 0 with ||D||_max <= r and |sym(W^T D)_pq| <= (n/2)||D||_max^2 has max_j phi_j(D) >= 0.
By homogeneity (E = D/||D||_max) it suffices that for every facet E_k = +-1 of the unit max-ball,
   min { max_j phi_j(E) : |E|<=1, E_k=+-1, |sym(W^T E)_pq| <= (n/2) r }  >= 0.
We bisect on r (floating LP here; an exact rational re-check is done in local_radius_exact.py).
"""
import numpy as np
from scipy.optimize import linprog
r2, r3 = np.sqrt(2), np.sqrt(3)
a = (2*r3 - r2)/10; b = 1/r2 + a
W = np.array([[0,-1/r2, a],[1/r2,0,a],[0,-1/r2,-a],[0,0,b],[1/r2,0,-a]])
n, m = W.shape; N = n*m
def facet_min(k, sgn, r):
    # vars: E (N), z (N), s ; minimize s
    nv = 2*N+1
    A=[]; bb=[]
    for j in range(n):
        row = np.zeros(nv)
        for i in range(m):
            q = j*m+i
            if abs(W[j,i])>1e-12: row[q]=np.sign(W[j,i])
            else: row[N+q]=1
        row[-1]=-1; A.append(row); bb.append(0)
    for q in range(N):
        rr=np.zeros(nv); rr[q]=1; rr[N+q]=-1; A.append(rr); bb.append(0)
        rr=np.zeros(nv); rr[q]=-1; rr[N+q]=-1; A.append(rr); bb.append(0)
    for p in range(m):
        for qq in range(p,m):
            rr=np.zeros(nv)
            for j in range(n):
                rr[j*m+qq]+=W[j,p]; rr[j*m+p]+=W[j,qq]
            rr=rr/2  # sym(W^T E)_{p,qq}
            A.append(rr.copy()); bb.append(n/2*r)
            A.append(-rr); bb.append(n/2*r)
    bounds=[(-1,1)]*N+[(0,1)]*N+[(None,None)]
    bounds[k]=(sgn,sgn)
    c=np.zeros(nv); c[-1]=1
    res=linprog(c,A_ub=np.array(A),b_ub=bb,bounds=bounds,method='highs')
    return res.fun if res.status == 0 else float("inf")
def ok(r):
    return min(facet_min(k,s,r) for k in range(N) for s in (1,-1))
lo, hi = 0.0, 0.5
print('r=0 margin', ok(0.0))
for _ in range(30):
    mid=(lo+hi)/2
    if ok(mid) > 0: lo=mid
    else: hi=mid
print('local radius r (max-norm) ~', lo, ' margin at 0.9*r:', ok(0.9*lo))
