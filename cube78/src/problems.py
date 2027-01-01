"""Writes the problem files of the searches.  Everything in a file is a dyadic rational; verify_constants.py checks the files independently in exact arithmetic.

Unknown: U in R^{n x m}, U^T U = I; row j of U is column j of the matrix X, divided by sqrt(lambda) (hub row: divided by sqrt(lambda-1)).
|u|_c = sum_i c_i |u_i| with c_i = 1 for active rows and c_hub = sqrt((lambda-1)/lambda), so |u_j|_c = |x_j|_1 / sqrt(lambda)."""
import math, struct, sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import data as D
from exact import I, F

def dn(x,b=30): return math.floor(x*2**b)/2**b
def up(x,b=30): return math.ceil(x*2**b)/2**b

def problem(M, h, n, lam, piv, cap=None, need=0.0, potential=None, total=None, rule=None, boxes=None, relax=1e-9):
    """piv: lower bound for the pivots of X (every active row i has |x_i,i| > piv).
       cap/need: the condition  sum_j min(cap, 1-|x_j|_1) >= need  (cap=None: no condition);   potential = (nodes, values): the condition  sum_j P(|x_j|_1) <= total  (default: M).
       rule = (rho, nodes, values): data of the row rule (potential of the sum inequality with one row less, radius of the Local Row Lemma)."""
    m = M+h; G = 1/math.sqrt(lam); T = up(G*(1+relax)); a0 = dn(piv*G,12); c = [1.0]*M+[dn(math.sqrt((lam-1)/lam))]*h
    dom = [(j*m+i,i*m+i) for i in range(M) for j in range(n) if j != i]                                  # |U_ji| <= U_ii
    order = [(k*m+k,(k+1)*m+k+1) for k in range(M-1)]                                                     # pivots descending
    order += [((j+1)*m+M-1,j*m+M-1) if h else (j*m+M-1,(j+1)*m+M-1) for j in range(M,n-1)]                # extra rows sorted by the last active coordinate
    lo = [[0.0]*m for _ in range(n)]; hi = [[0.0]*m for _ in range(n)]
    for j in range(n):
        for i in range(m):
            b = min(1.0,up(up(T,12)/c[i],12) if i >= M else up(T,12))                                      # norm bound
            if j < M and i != j: b = min(b,up((T-a0)/c[i],12))                                            # a pivot row has weighted norm <= T-a0 outside its pivot
            if i < M and i != j: b = min(b,up(math.sqrt(1-a0*a0),12))                                     # column i of U has norm 1 and contains its pivot
            lo[j][i],hi[j][i] = -b,b
    for i in range(M): lo[i][i] = a0
    if h:
        for j in range(n): lo[j][M] = 0.0
    else:
        for i in range(m): lo[M][i] = 0.0
        for j in range(M+1,n): lo[j][M-1] = 0.0
    P = dict(M=M,h=h,n=n,m=m,T=T,c=c,dom=dom,order=order,lo=sum(lo,[]),hi=sum(hi,[]),boxes=boxes or [],KW=[],KV=[],need=0.0,cap=1.0)
    if cap is not None: P['cap'] = up(cap*G); P['need'] = dn(need*G)
    if potential: P['need'] = dn(-float(M if total is None else total)); P['KW'] = [0.0]+[up(t*G) for t in potential[0][1:]]; P['KV'] = [dn(v) for v in potential[1]]
    P['rule'] = None if rule is None else (lam,)+rule
    return P

def ball_boxes(images, R):
    """dyadic boxes, rounded inwards, contained in |U_q - W_q| <= R_q"""
    return [([math.ceil((w-r)*2**20+1)/2**20 for w,r in zip(W,R)],[math.floor((w+r)*2**20-1)/2**20 for w,r in zip(W,R)]) for W in images]

def write(P, fn):
    N = P['n']*P['m']; H = [0]*24; H[:12] = [P['M'],P['h'],P['n'],P['m'],2,len(P['dom']),len(P['order']),len(P['boxes']),0,0,len(P['KW']),len(P['rule'][2]) if P['rule'] else 0]
    d = lambda v: struct.pack('<%dd'%len(v),*v); i = lambda v: struct.pack('<%di'%len(v),*v)
    with open(fn,'wb') as f:
        f.write(i(H)+d([P['T'],P['need'],P['cap'],0.0])+d(P['c'])+d(P['lo'])+d(P['hi']))
        for k in (0,1):
            for b in P['boxes']: f.write(d(b[k]))
        f.write(i([q for q,p in P['dom']])+i([p for q,p in P['dom']])+i([a for a,b in P['order']])+i([b for a,b in P['order']])+i([0])+d(P['KW'])+d(P['KV']))
        if P['rule']: f.write(d([P['rule'][0],P['rule'][1],0.0])+d(P['rule'][2])+d(P['rule'][3]))

RADIUS57 = 0.0190                                                                  # half-width of the local boxes (hub coordinates: twice that)
RADIUS68 = {1:0.01, 2:0.01, 3:0.01, 4:0.0065}
RADIUS58 = 0.008                                                                   # local boxes of S2
def all_problems():
    l57 = float(D.lam57.mid()); l68 = float(D.lam68.mid()); s57 = math.sqrt(l57); out = {}
    pot68 = ([float(D.node(t).mid()) for t in D.NODES],[float(v) for v in D.VALUES])
    kappa = 2*s57/(2*s57+1)*1.0                                                    # kappa(1/2) = (s-1+1)/(s+1/2)
    out['V46'] = problem(4,0,6,l57,0.5,cap=kappa/2,need=2*l57-s57,relax=0.0)       # reflections of a row without entry > 1/2:  need = h(1/2) = 2 lambda - s
    X = D.extremal57(); hub = [r[1:] for r in X[1:]]+[X[0][1:]]; im = [u for u,_ in D.images(hub,1,D.lam57)]
    out['H57'] = problem(4,1,6,l57,0.5,boxes=ball_boxes(im,[RADIUS57*(2.0 if i == 4 else 1.0) for j in range(6) for i in range(5)]))
    for M,T in D.tight68().items():
        im = [u for X in T for u,_ in D.images(X,0,D.lam68)]
        out['D%d'%M] = problem(M,0,M+2,l68,float(D.ASTAR),potential=pot68,boxes=ball_boxes(im,[RADIUS68[M]]*(M*(M+2))),relax=0.0)
    out['E5'] = problem(5,0,7,l68,float(D.ASTAR))
    # (5,8):  S_M, M = 2..5: M-1 active rows and a hub, M+2 columns,  sum P <= M - 5/8,  with the row rule for the sum inequality with M-1 rows
    l58 = float(D.lam58.mid()); pot58 = ([float(D.node58(t).mid()) for t in D.NODES58],[float(v) for v in D.VALUES58])
    for M in (2,3,4,5):
        im = [u for X in D.tight58() for u,_ in D.images(X,1,D.lam58)] if M == 2 else []
        out['S%d'%M] = problem(M-1,1,M+2,l58,float(D.PIVOT58),potential=pot58,total=M-0.625,rule=(float(D.RHO58),)+pot58,boxes=ball_boxes(im,[RADIUS58]*8))
    return out
if __name__ == '__main__':
    d = sys.argv[1]; os.makedirs(d,exist_ok=True)
    for name,P in all_problems().items(): write(P,os.path.join(d,name+'.prob')); print(name,'M',P['M'],'h',P['h'],'n',P['n'],'local boxes',len(P['boxes']),'potential nodes',len(P['KW']))
