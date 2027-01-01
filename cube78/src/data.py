"""Exact data for f(5,7), f(5,8) and f(6,8): the extremal matrices, the potentials, the tight matrices and their canonical images.

A lambda-matrix is a real M x N matrix X with X X^T = lambda I.  f(M,N)^2 is the largest lambda for which there is one with column l1-norms <= 1.
All algebraic numbers are given as rational intervals of width < 1e-47 that are proved to contain the (unique) zero of the defining system."""
import itertools, math
from exact import I, F, krawczyk, isqrt

Z = I(0); ONE = I(1)

# ------------------------------------------------------------------ lambda_{5,7}:  unknowns s=sqrt(lambda), y, v, w, a
def f57(x): s,y,v,w,a = x; return [y*y+2*v*v-s*s, (1-y)*y-2*w*v, 2*(1-y)*(1-y)+4*w*w-s*s+1, w+v+a-1, 2*a*a-s*s]
def J57(X): s,y,v,w,a = X; return [[s*-2,y*2,v*4,Z,Z],[Z,1-y*2,w*-2,v*-2,Z],[s*-2,(1-y)*-4,Z,w*8,Z],[Z,Z,ONE,ONE,ONE],[s*-2,Z,Z,Z,a*4]]
# ------------------------------------------------------------------ lambda_{6,8}:  unknowns s, y, v, h      (a chain of two rows; z1 = h+v = sqrt2 - s)
def f68(x): s,y,v,h = x; return [y*y+v*v-s*s, (1-y)*y-h*v, (1-y)*(1-y)+h*h-s*s+1, (h+v+s)*(h+v+s)-2]
def J68(X): s,y,v,h = X; q=(h+v+s)*2; return [[s*-2,y*2,v*2,Z],[Z,1-y*2,-h,-v],[s*-2,(1-y)*-2,Z,h*2],[q,Z,q,q]]

START57 = (1.0121020898801341, 0.9676623579568770, 0.2097381716963695, 0.0745975772963112, 0.7156642510073193)
START68 = (1.0074347568842794, 0.9648603505790924, 0.2897745559204227, 0.1170042495683930)
S57, ok57 = krawczyk(f57, J57, START57); S68, ok68 = krawczyk(f68, J68, START68); assert ok57 and ok68
s57 = S57[0]; s68 = S68[0]; lam57 = s57.sq().round(); lam68 = s68.sq().round()

def extremal57():
    """5 x 7, rows: hub, two rows (y;-v,-v), two rows (a,-a).  All column norms are 1."""
    s,y,v,w,a = S57; u = 1-y; O = Z
    return [[ONE,u,u,w,w,w,w],[O,y,O,-v,-v,O,O],[O,O,y,O,O,-v,-v],[O,O,O,a,-a,O,O],[O,O,O,O,O,a,-a]]
def extremal34():
    """3 x 4 with all column norms 1; two copies give the extremal 6 x 8 matrix."""
    s,y,v,h = S68; r = isqrt(I(F(1,2))); t = s*r; O = Z
    return [[t,t,O,O],[h*r,-(h*r),ONE,1-y],[-(v*r),v*r,O,y]]

# ------------------------------------------------------------------ the potential P for lambda_{6,8}
z1 = (isqrt(I(2))-s68).round(); z2 = isqrt((lam68-1).round())
NODES = [F(k,100) for k in range(0,11,2)]+['z2']+[F(k,100) for k in range(14,39,2)]+['z1']+[F(k,100) for k in (43,46,50,54,58,62,66,70,74,78,82,86,90,93,96,98,100)]
VALUES = [F(v,10000) for v in (0,409,819,1228,1637,2046,2500,2648,2815,2981,3147,3314,3480,3647,3813,3979,4146,4312,4478,4645,5000,5176,5240,5324,5459,5651,5776,6100,6185,6328,6541,6754,6966,7179,7339,7409,7456,7500)]
assert len(NODES) == len(VALUES) == 38
def node(t): return z1 if t == 'z1' else z2 if t == 'z2' else I(t)          # interval
ASTAR = F(9,10)                                                               # threshold between "spread" and "dominated" rows

def dsum(*B):
    M = sum(len(b) for b in B); N = sum(len(b[0]) for b in B); X = [[Z]*N for _ in range(M)]; r = c = 0
    for b in B:
        for i,row in enumerate(b):
            for j,e in enumerate(row): X[r+i][c+j] = e
        r += len(b); c += len(b[0])
    return X
def tight68():
    """the dominated M x (M+2) lambda-matrices with sum P = M:  H=(1,z2),  C = [[1,1-y,h],[0,y,-v]],  0 = zero column"""
    s,y,v,h = S68; H = [[ONE,z2]]; C = [[ONE,1-y,h],[Z,y,-v]]; pad = lambda X: [r+[Z] for r in X]
    return {1:[pad(H)], 2:[dsum(H,H),pad(C)], 3:[dsum(C,H)], 4:[dsum(C,C)]}

# ------------------------------------------------------------------ lambda_{5,8} = 298 - 72 sqrt(17);  everything is in Q(sqrt2, delta), delta = sqrt(17) - 4
_r17 = isqrt(I(17)); _r2 = isqrt(I(2)); delta = _r17-4; lam58 = 298-72*_r17; s58 = _r2*(9-2*_r17); t58 = 1-2*delta; z1_58 = 2*_r2*delta     # z1 = sqrt2 - s,  sqrt(lam-1) = 3 delta
def extremal58():
    """5 x 8, rows: two hubs, three rows (t,-t).  All column norms are 1 because 2 delta + t = 1."""
    a = delta*F(3,2); b = delta*F(1,2); c = 2*delta; t = t58; O = Z
    return [[ONE,O,a,a,a,a,O,O],[O,ONE,b,b,-b,-b,c,c],[O,O,t,-t,O,O,O,O],[O,O,O,O,t,-t,O,O],[O,O,O,O,O,O,t,-t]]
def tight58():
    """what is left of the extremal matrix after eliminating the three rows (t,-t):  2 x 5 with norms 1,1,z1,z1,z1; here without the pure column of one row (that row is written last: the hub)"""
    a = delta*F(3,2)*_r2; b = delta*F(1,2)*_r2; c = 2*delta*_r2; O = Z
    return [[[ONE,b,-b,c],[O,a,a,O]],[[ONE,a,a,O],[O,b,-b,c]]]
NODES58 = [F(0),'z1',F(3645,10000),F(1)]; VALUES58 = [F(65,1000),F(1,4),F(39622,100000),F(5,8)]                 # the potential for lambda_{5,8}
def node58(t): return z1_58 if t == 'z1' else I(t)
RHO58 = F(1,500); PIVOT58 = F(55,100)                                            # radius of the Local Row Lemma; rows without an entry > PIVOT58 are spread

# ------------------------------------------------------------------ canonical form
def fl(X): return [[float(e.mid()) for e in r] for r in X]
def images(X, h, lam, tol=1e-9):
    """X: M active rows followed by h (0 or 1) hub rows of squared norm lam-1.  Returns the images U (n x (M+h), U = scaled transpose) under signed permutations that are
    in canonical form, each as (list of floats, list of exact intervals).  Canonical form: U_ii = max_j |U_ji| > 0 for i < M, descending in i; and
      h = 1: hub coordinates >= 0, last active coordinate of the extra rows ascending;
      h = 0: first extra row >= 0, last coordinate of the extra rows >= 0 and descending."""
    m = len(X); M = m-h; n = len(X[0]); A = fl(X); s = isqrt(lam); sc = [s]*M+[isqrt((lam-1).round())]*h; mx = [max(map(abs,A[i])) for i in range(M)]; out = {}
    for ap in itertools.permutations(range(M)):
        if any(mx[ap[i]] < mx[ap[i+1]]-tol for i in range(M-1)): continue
        for piv in itertools.product(*[[l for l in range(n) if abs(A[i][l]) > mx[i]-tol] for i in ap]):
            if len(set(piv)) < M: continue
            for ex in itertools.permutations([l for l in range(n) if l not in piv]):
                C = list(piv)+list(ex); R = list(ap)+list(range(M,m)); B = [[A[i][l] for l in C] for i in R]
                for es in itertools.product((1,-1),repeat=m):                                      # row signs; the column signs follow, except where a column has a free sign
                    B1 = [[es[i]*x for x in B[i]] for i in range(m)]
                    if h: opts = [((1,) if B1[M][l] > tol else (-1,) if B1[M][l] < -tol else (1,-1)) for l in range(n)]
                    else: opts = [((1,) if B1[l][l] > 0 else (-1,)) for l in range(M)]+[(1,-1)]*(n-M)
                    for cs in itertools.product(*opts):
                        V = [[B1[i][l]*cs[l] for i in range(m)] for l in range(n)]
                        if any(V[i][i] <= tol for i in range(M)): continue
                        if h and any(V[j][M-1] > V[j+1][M-1]+tol for j in range(M,n-1)): continue
                        if not h and (min(V[M]) < -tol or any(V[j][M-1] < -tol for j in range(M,n)) or any(V[j][M-1] < V[j+1][M-1]-tol for j in range(M,n-1))): continue
                        fU = tuple(V[l][i]/float(sc[R[i]].mid()) for l in range(n) for i in range(m)); key = tuple(round(x,9)+0.0 for x in fU)
                        if key not in out: out[key] = (list(fU), [X[R[i]][C[l]]*(es[i]*cs[l])/sc[R[i]] for l in range(n) for i in range(m)])
    return [out[k] for k in sorted(out)]
