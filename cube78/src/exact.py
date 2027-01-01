
"""Rational interval arithmetic, Krawczyk operator and certified lower bounds for linear programs (standard library only)."""
from fractions import Fraction as F
class I:
    __slots__=('a','b')
    def __init__(s,a,b=None): s.a=F(a); s.b=F(a) if b is None else F(b); assert s.a<=s.b
    def __add__(s,o): o=o if isinstance(o,I) else I(o); return I(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-(o if isinstance(o,I) else I(o)))
    def __rsub__(s,o): return I(o)-s
    def __mul__(s,o):
        if not isinstance(o,I):
            o=F(o); return I(s.a*o,s.b*o) if o>=0 else I(s.b*o,s.a*o)
        v=(s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b); return I(min(v),max(v))
    __rmul__=__mul__
    def inv(s): assert s.a>0 or s.b<0; return I(1/s.b,1/s.a)
    def __truediv__(s,o): return s*(o.inv() if isinstance(o,I) else 1/F(o))
    def sq(s):
        if s.a<=0<=s.b: return I(0,max(s.a*s.a,s.b*s.b))
        v=(s.a*s.a,s.b*s.b); return I(min(v),max(v))
    def round(s,bits=160):
        import math; k=1<<bits; return I(F(math.floor(s.a*k),k),F(math.ceil(s.b*k),k))
    def mid(s): return (s.a+s.b)/2
    def __repr__(s): return '[%.17g,%.17g]'%(float(s.a),float(s.b))
def solve(A,b):
    """exact rational linear solve / inverse by Gauss elimination; b a matrix (list of rows)"""
    n=len(A); M=[list(map(F,A[i]))+list(map(F,b[i])) for i in range(n)]
    for k in range(n):
        p=max(range(k,n),key=lambda i:abs(M[i][k])); M[k],M[p]=M[p],M[k]; iv=1/M[k][k]; M[k]=[x*iv for x in M[k]]
        for i in range(n):
            if i!=k and M[i][k]!=0: f=M[i][k]; M[i]=[x-f*y for x,y in zip(M[i],M[k])]
    return [r[n:] for r in M]
def krawczyk(f,J,x0,eps=F(1,10**30),bits=200):
    """f: list of rationals/intervals -> list; J: Jacobian on intervals.  Newton steps in rationals, then proof that a unique zero lies in the returned box"""
    k=1<<bits; rnd=lambda v:F(round(v*k),k); x=[F(v) for v in x0]; n=len(x)
    for _ in range(8):
        fx=f(x); Jm=J([I(v) for v in x]); Jm=[[(e.mid() if isinstance(e,I) else F(e)) for e in r] for r in Jm]; d=solve(Jm,[[v] for v in fx]); x=[rnd(v-e[0]) for v,e in zip(x,d)]
    X=[I(v-eps,v+eps) for v in x]; Jm=[[(e.mid() if isinstance(e,I) else F(e)) for e in r] for r in J([I(v) for v in x])]; C=solve(Jm,[[1 if i==j else 0 for j in range(n)] for i in range(n)]); C=[[rnd(e) for e in r] for r in C]
    fx=f(x); JX=J(X); K=[]
    for i in range(n):
        s=I(x[i]-sum(C[i][j]*fx[j] for j in range(n)))
        for j in range(n):
            e=I(1 if i==j else 0)
            for l in range(n): e=e-(JX[l][j] if isinstance(JX[l][j],I) else I(JX[l][j]))*C[i][l]
            s=s+e*(X[j]-I(x[j]))
        K.append(s)
    ok=all(X[i].a<K[i].a and K[i].b<X[i].b for i in range(n)); return [k_.round() for k_ in K],ok
def isqrt(v,bits=200):
    """enclosure of sqrt of a nonnegative interval"""
    import math; k=1<<bits
    lo=F(math.isqrt(math.floor(v.a*k*k)),k); hi=F(math.isqrt(math.ceil(v.b*k*k))+1,k); return I(lo,hi)
def lp_lower_bound(c,rows,lo,hi,dual,bits=60):
    """certified lower bound of  min c.y  s.t.  sum_j a_j y_j <= b for (dict a, b) in rows, lo<=y<=hi.   dual: approximate multipliers >= 0.
       c: list of rationals or intervals, a: values rationals or intervals.   LB = sum_j min_{[lo,hi]} (c_j + sum_i pi_i a_ij) y_j - sum_i pi_i b_i."""
    k=1<<bits; r=[(v if isinstance(v,I) else I(v)) for v in c]; tot=F(0)
    for (a,b),p in zip(rows,dual):
        if p<=0: continue
        p=F(int(p*k),k)
        if p==0: continue
        for j,v in a.items(): r[j]=r[j]+(v if isinstance(v,I) else I(v))*p
        tot-=p*F(b)
    for j,e in enumerate(r): 
        v=(e.a*lo[j],e.a*hi[j],e.b*lo[j],e.b*hi[j]); tot+=min(v)
    return tot
