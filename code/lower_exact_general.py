"""Exact check of the explicit cubes giving f(m,n) >= 1/g* for (4,6), (4,7) (sympy, radicals) and (3,7)
(algebraic: y = g* is the unique root of P37 in a rational isolating interval; all other entries are
polynomials in y; every identity is checked by exact reduction modulo P37; signs by interval arithmetic).
Usage: python3 lower_exact_general.py
"""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import sympy as sp
from mpmath import iv
import opt_defs

for mn in [(4, 6), (4, 7)]:
    D = opt_defs.opt(*mn); W, g = D['sym'], D['gstar']
    m, n = mn
    print(mn, 'W^T W - I =', sp.simplify(W.T * W - sp.eye(m)) == sp.zeros(m, m))
    print(mn, 'row l1 - g* =', [sp.simplify(sum(abs(x) for x in W.row(j)) - g) for j in range(n)])
    print(mn, 'g* =', g, ' f = 1/g* =', sp.radsimp(1 / g), '=', sp.N(1 / g, 30))

# (3,7)
D = opt_defs.opt(3, 7)
P, (a, b) = D['poly']; Y = P.gens[0]
E = dict(D['exprs']); E['y'] = Y
assert P.is_irreducible
roots_in = P.count_roots(sp.Rational(a.numerator, a.denominator), sp.Rational(b.numerator, b.denominator))
print('(3,7) P irreducible, roots in isolating interval:', roots_in, ' interval width', float(b - a))
x, y, z, w, p, q = (E[k] for k in 'xyzwpq')
eqs = {'|c1|^2': 2*x**2 + 2*y**2 - 1, '|c2|^2': 2*z**2 + w**2 + 2*y**2 - 1, '|c3|^2': 2*p**2 + q**2 - 1,
       'c2.c3': -2*z*p + w*q, 'row1': x + z + p - y, 'row4': w + q - y}
# c1.c2 = -xz + xz = 0 and c1.c3 = xp - xp = 0 identically.
for k, e in eqs.items():
    r = sp.Poly(sp.expand(e), Y).rem(P)
    print('(3,7)', k, 'reduces to 0 mod P:', r.is_zero)
Wiv, giv = D['iv']()
for k in 'xyzwpq':
    v = Wiv  # noqa
vals = {}
Vi = D['iv']
print('(3,7) entries (interval): ')
Wi, gi = D['iv']()
names = {'x': Wi[2][0], 'y': Wi[1][0], 'z': Wi[0][1], 'w': Wi[3][1], 'p': -Wi[0][2], 'q': Wi[3][2]}
for k, v in names.items():
    print('   ', k, v, 'positive:', v.a > 0)
print('(3,7) rows of W: |.|-sums are x+z+p, y, x+z+p, w+q, y, y, y  (all = y by row1,row4 and positivity)')
f = 1 / gi
print('(3,7) g* in', gi, '  f = 1/g* in', f)
Fp = sp.Poly(sp.expand(Y**8 * P.as_expr().subs(Y, 1 / Y)), Y)
print('(3,7) minimal polynomial of f:', Fp.as_expr())
