"""Rigorous lower bound f(4,5) >= 1/g*, g* = 0.99916125722064214566...  (interval Krawczyk test, mpmath iv).

Ansatz (from the numerical optimum, logs/numeric_m4_n5.json), h = 1/sqrt2, unknowns a,b,c,d,e,f,p,q,g > 0:
   col1 = (a, b, -c, -b, g), col2 = (0, -h, 0, -h, 0), col3 = (-d, -e, -f, e, 0), col4 = (-p, q, 0, -q, 0).
Orthonormality reduces to 6 equations (the other 4 hold identically); requiring all five row l1-norms
(a+d+p, b+h+e+q, c+f, b+h+e+q, g) to equal g adds 3 equations: 9 equations, 9 unknowns.
The Krawczyk operator K(X) is computed in interval arithmetic on a small box X around the numerical root;
K(X) inside X proves a unique solution in X.  All its coordinates are positive, so the matrix U exists,
has orthonormal columns and all row l1-norms equal to g, giving f(4,5) >= 1/g.
Then g is identified as the unique root in X of an irreducible degree-28 polynomial (factor of the lex
Groebner eliminant; the other factors have no root in X).
"""
import sympy as sp
import mpmath
from mpmath import iv
iv.dps = 60; mpmath.mp.dps = 60
a, b, c, d, e, f, p, q, g, r = sp.symbols('a b c d e f p q g r')
X = [a, b, c, d, e, f, p, q, g]
eqs = [a**2 + 2*b**2 + c**2 + g**2 - 1, d**2 + 2*e**2 + f**2 - 1, p**2 + 2*q**2 - 1, -a*d - 2*b*e + c*f,
       -a*p + 2*b*q, d*p - 2*e*q, a + d + p - g, b + r + e + q - g, c + f - g]
J = sp.Matrix(eqs).jacobian(X)
Fl = sp.lambdify(X + [r], eqs, 'mpmath'); Jl = sp.lambdify(X + [r], J.tolist(), 'mpmath')
x0 = sp.nsolve([E.subs(r, sp.sqrt(2) / 2) for E in eqs], X,
               [0.0113755, 0.0276682, 0.0040399, 0.0275418, 0.0669888, 0.9951213, 0.9602440, 0.1973975, 0.9991613], prec=60)
x0 = [mpmath.mpf(str(v)) for v in x0]
riv = 1 / iv.sqrt(2)
rad = mpmath.mpf('1e-40')
Xb = [iv.mpf([v - rad, v + rad]) for v in x0]
Fx = Fl(*[iv.mpf(v) for v in x0], riv)
Jx = mpmath.matrix(Jl(*x0, mpmath.sqrt(2) / 2))
Y = Jx ** -1
JX = Jl(*Xb, riv)
n = 9
K = []
for i in range(n):
    s = iv.mpf(x0[i])
    for k in range(n): s -= iv.mpf(Y[i, k]) * Fx[k]
    for j in range(n):
        m_ij = iv.mpf(1 if i == j else 0)
        for k in range(n): m_ij -= iv.mpf(Y[i, k]) * JX[k][j]
        s += m_ij * (Xb[j] - x0[j])
    K.append(s)
inside = all(K[i].a > Xb[i].a and K[i].b < Xb[i].b for i in range(n))
print('Krawczyk K(X) inside X:', inside)
print('all unknowns positive on X:', all(v.a > 0 for v in Xb))
gI = Xb[8]
print('g in', gI)
print('f(4,5) = 1/g >=', iv.mpf(1) / gI)
# identify g
P28 = sp.Poly(10000*g**28 - 21600*g**26 + 6296*g**24 - 50488*g**22 + 375249*g**20 - 705736*g**18 + 560248*g**16
              - 1401760*g**14 + 5277456*g**12 - 9787648*g**10 + 9990656*g**8 - 5911552*g**6 + 1953792*g**4
              - 311296*g**2 + 16384, g)
Pother = sp.Poly(10000*g**28 - 72800*g**26 + 295064*g**24 - 911672*g**22 + 2213329*g**20 - 4032328*g**18
                 + 5422840*g**16 - 5533600*g**14 + 4569872*g**12 - 3268864*g**10 + 2038272*g**8 - 1045504*g**6
                 + 413696*g**4 - 114688*g**2 + 16384, g)
lo = sp.Rational(str(mpmath.mpf(gI.a))); hi = sp.Rational(str(mpmath.mpf(gI.b)))
lo, hi = lo - sp.Rational(1, 10**30), hi + sp.Rational(1, 10**30)
print('P28 irreducible:', P28.is_irreducible, ' roots of P28 in X:', P28.count_roots(lo, hi),
      ' roots of other factor:', Pother.count_roots(lo, hi), ' (third factor is g itself, g > 0)')
# the eliminant: every solution of the system (with 2 r^2 = 1) has g a root of the last lex Groebner element
Gb = sp.groebner(eqs + [2*r**2 - 1], [a, b, c, d, e, f, p, q, r, g], order='lex')
elim = sp.Poly(Gb.exprs[-1], g)
print('eliminant == const * g * P28 * Pother:', sp.Poly(elim.LC() * (g * P28 * Pother).as_expr() / (P28.LC() * Pother.LC()), g) == elim)
Fpoly = sp.Poly(sp.expand(g**28 * P28.as_expr().subs(g, 1 / g)), g)
print('minimal polynomial of f(4,5) = 1/g*:', Fpoly.as_expr())
