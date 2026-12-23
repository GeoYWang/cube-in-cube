"""Exact (sympy) check of the explicit cube giving f(3,5) >= 2*sqrt2 - sqrt3.
Columns u1,u2,u3 of U are orthonormal; every row has l1-norm g* = (2 sqrt2 + sqrt3)/5;
so the cube with centre (1/2,...,1/2), edge s = 1/g* and edge directions u_i fits in [0,1]^5:
coordinate j of a vertex is 1/2 + (s/2) * sum_i eps_i U_ji, in [1/2 - s g*/2, 1/2 + s g*/2] = [0,1]."""
import sympy as sp
r2, r3 = sp.sqrt(2), sp.sqrt(3)
a = (2*r3 - r2)/10
b = 1/r2 + a
U = sp.Matrix([[0, -1/r2, a], [1/r2, 0, a], [0, -1/r2, -a], [0, 0, b], [1/r2, 0, -a]])
gstar = (2*r2 + r3)/5
print('U^T U - I =', sp.simplify(U.T*U - sp.eye(3)))
print('row l1 - g* =', [sp.simplify(sum(abs(x) for x in U.row(j)) - gstar) for j in range(5)])
print('a > 0:', sp.N(a) > 0, ' b > 0:', sp.N(b) > 0)
print('1/g* - (2 sqrt2 - sqrt3) =', sp.simplify(1/gstar - (2*r2 - r3)))
print('2 sqrt2 - sqrt3 =', sp.N(2*r2 - r3, 30))
