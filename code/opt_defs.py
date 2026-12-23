"""Exact conjectured optima W (n x m, orthonormal columns, all rows of l1-norm g*) for several (m,n).

opt(m, n) returns dict with
  'sym'   : sympy Matrix W (exact),
  'gstar' : sympy expression for g*,
  'poly'  : for algebraic cases, (sympy Poly P, rational isolating interval) of the defining number,
  'iv'    : function() -> (list of lists of mpmath iv intervals for W, iv interval for g*), rigorous enclosures.
f(m,n) = 1/g*.
"""
import sympy as sp
from fractions import Fraction as F
from mpmath import iv

def _sqrt_case(Wfun, gfun):
    def ivf():
        s2 = iv.sqrt(2)
        return Wfun(s2, lambda v: iv.mpf(v)), gfun(s2, lambda v: iv.mpf(v))
    def symf():
        s2 = sp.sqrt(2)
        return sp.Matrix(Wfun(s2, sp.Integer)), sp.simplify(gfun(s2, sp.Integer))
    return symf, ivf

def W46(s2, c):
    a = s2 / 6; cc = 2 * s2 / 3; h = 1 / s2; z = c(0)
    return [[-a, z, z, -h], [z, -h, -a, z], [a, z, z, -h], [z, -h, a, z], [z, z, cc, z], [cc, z, z, z]]
def g46(s2, c): return 2 * s2 / 3

def W47(s2, c):
    g = (3 * s2 + 2) / 7; b = (4 - s2) / 14; h = 1 / s2; z = c(0)
    return [[z, g, z, z], [z, -b, -h, z], [z, b, z, -h], [-h, b, z, z], [z, b, -h, z], [z, -b, z, -h], [-h, -b, z, z]]
def g47(s2, c): return (3 * s2 + 2) / 7

# (3,7): y = g* is the root of P1 near 0.7018; x,z,w,p,q are polynomials in y (lex Groebner basis, shape position).
_Y = sp.Symbol('y')
P37 = sp.Poly(25*_Y**8 - 8*_Y**7 - 8*_Y**6 + 36*_Y**5 + 2*_Y**4 - 24*_Y**3 - 4*_Y**2 + 4*_Y + 1, _Y)
_G37 = {
 'x': -(496875*_Y**15 - 249505*_Y**13 + 512801*_Y**11 - 1406569*_Y**9 + 1161629*_Y**7 - 409435*_Y**5 + 70767*_Y**3 - 6499*_Y) / 1248,
 'z': -(9446250*_Y**15 - 4788521*_Y**13 + 10121734*_Y**11 - 26522021*_Y**9 + 22690594*_Y**7 - 8353631*_Y**5 + 1332558*_Y**3 - 71795*_Y) / 2496,
 'w': -(362500*_Y**15 - 360370*_Y**13 + 443819*_Y**11 - 1193185*_Y**9 + 1334402*_Y**7 - 651092*_Y**5 + 139015*_Y**3 - 10097*_Y) / 624,
 'p': (10440000*_Y**15 - 5287531*_Y**13 + 11147336*_Y**11 - 29335159*_Y**9 + 25013852*_Y**7 - 9172501*_Y**5 + 1474092*_Y**3 - 82297*_Y) / 2496,
 'q': (362500*_Y**15 - 360370*_Y**13 + 443819*_Y**11 - 1193185*_Y**9 + 1334402*_Y**7 - 651092*_Y**5 + 139015*_Y**3 - 9473*_Y) / 624,
}
def _layout37(V):
    x, y, z, w, p, q = V['x'], V['y'], V['z'], V['w'], V['p'], V['q']; o = V['0']
    return [[-x, z, -p], [y, o, o], [x, z, -p], [o, w, q], [o, -y, o], [o, -y, o], [y, o, o]]

def _iso37(eps=F(1, 10**45)):
    for (a, b), mult in P37.intervals(eps=eps):
        if a < 0.71 and b > 0.69:
            return F(int(sp.numer(a)), int(sp.denom(a))), F(int(sp.numer(b)), int(sp.denom(b)))
    raise RuntimeError

def W35(s2, c):
    s3 = c(3) ** 0.5 if not hasattr(s2, 'a') else iv.sqrt(3)
    if not isinstance(s2, type(iv.mpf(1))): s3 = sp.sqrt(3)
    a = (2 * s3 - s2) / 10; b = 1 / s2 + a; h = 1 / s2; z = c(0)
    return [[z, -h, a], [h, z, a], [z, -h, -a], [z, z, b], [h, z, -a]]
def g35(s2, c):
    s3 = iv.sqrt(3) if isinstance(s2, type(iv.mpf(1))) else sp.sqrt(3)
    return (2 * s2 + s3) / 5

def _krawczyk45():
    """Rigorous enclosure of the (4,5) optimum (same computation as lower_exact_45.py, without the
    algebraic identification).  Returns intervals for (a,b,c,d,e,f,p,q,g)."""
    import mpmath
    a, b, c, d, e, f, p, q, g, r = sp.symbols('a b c d e f p q g r')
    X = [a, b, c, d, e, f, p, q, g]
    eqs = [a**2 + 2*b**2 + c**2 + g**2 - 1, d**2 + 2*e**2 + f**2 - 1, p**2 + 2*q**2 - 1, -a*d - 2*b*e + c*f,
           -a*p + 2*b*q, d*p - 2*e*q, a + d + p - g, b + r + e + q - g, c + f - g]
    J = sp.Matrix(eqs).jacobian(X)
    Fl = sp.lambdify(X + [r], eqs, 'mpmath'); Jl = sp.lambdify(X + [r], J.tolist(), 'mpmath')
    old = mpmath.mp.dps; mpmath.mp.dps = 60; iv.dps = 60
    x0 = sp.nsolve([E.subs(r, sp.sqrt(2) / 2) for E in eqs], X,
                   [0.0113755, 0.0276682, 0.0040399, 0.0275418, 0.0669888, 0.9951213, 0.9602440, 0.1973975, 0.9991613], prec=60)
    x0 = [mpmath.mpf(str(v)) for v in x0]
    riv = 1 / iv.sqrt(2); rad = mpmath.mpf('1e-40')
    Xb = [iv.mpf([v - rad, v + rad]) for v in x0]
    Fx = Fl(*[iv.mpf(v) for v in x0], riv)
    Y = mpmath.matrix(Jl(*x0, mpmath.sqrt(2) / 2)) ** -1
    JX = Jl(*Xb, riv)
    for i in range(9):
        s_ = iv.mpf(x0[i])
        for k in range(9): s_ -= iv.mpf(Y[i, k]) * Fx[k]
        for j in range(9):
            m_ij = iv.mpf(1 if i == j else 0)
            for k in range(9): m_ij -= iv.mpf(Y[i, k]) * JX[k][j]
            s_ += m_ij * (Xb[j] - x0[j])
        assert s_.a > Xb[i].a and s_.b < Xb[i].b and Xb[i].a > 0
    mpmath.mp.dps = old
    return Xb

def opt(m, n):
    if (m, n) == (4, 5):
        def ivf():
            a, b, c, d, e, f, p, q, g = _krawczyk45(); h = 1 / iv.sqrt(2); z = iv.mpf(0)
            W = [[a, z, -d, -p], [b, -h, -e, q], [-c, z, -f, z], [-b, -h, e, -q], [g, z, z, z]]
            return W, g
        return dict(sym=None, gstar=None, iv=ivf)
    if (m, n) == (3, 5):
        symf, ivf = _sqrt_case(W35, g35)
        W, g = symf()
        return dict(sym=W, gstar=g, iv=ivf)
    if (m, n) == (4, 6) or (m, n) == (4, 7):
        Wf, gf = (W46, g46) if n == 6 else (W47, g47)
        symf, ivf = _sqrt_case(Wf, gf)
        W, g = symf()
        return dict(sym=W, gstar=g, iv=ivf)
    if (m, n) == (3, 7):
        a, b = _iso37()
        def ivf():
            iv.dps = 60
            Y = iv.mpf([iv.mpf(a.numerator) / a.denominator, iv.mpf(b.numerator) / b.denominator])
            V = {k: e for k, e in _G37.items()}
            Vi = {'y': Y, '0': iv.mpf(0)}
            for k, e in V.items():
                Pk = sp.Poly(e, _Y)
                acc = iv.mpf(0)
                for (deg,), cf in Pk.terms():
                    acc += iv.mpf(int(sp.numer(cf))) / int(sp.denom(cf)) * Y ** deg
                Vi[k] = acc
            return _layout37(Vi), Y
        return dict(sym=None, gstar=None, poly=(P37, (a, b)), exprs=_G37, layout=_layout37, iv=ivf)
    raise KeyError((m, n))

def float_W(m, n):
    import numpy as np
    W, g = opt(m, n)['iv']()
    return np.array([[float(e.mid) for e in row] for row in W]), float(g.mid)
