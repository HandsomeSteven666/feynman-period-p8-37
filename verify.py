"""Verify the finite identities in the P(8,37) note, using only Python >=3.9.

All coefficients are integers. Polynomials are sparse maps from exponent tuples
to nonzero coefficients. Nothing is inferred from numerical sampling.
The cohomological and arithmetic arguments in the note are not machine checked.
"""
from itertools import combinations, permutations
from math import prod
from operator import add, sub
import sys

if not __debug__:
    sys.exit("Please run without -O or PYTHONOPTIMIZE so all assertions execute.")

ZERO_EXP = (0,) * 16


class Poly(dict):
    """A minimal implementation of Z[x1,...,x16]. Operations return new maps."""

    @staticmethod
    def coerce(g):
        if isinstance(g, int):
            return Poly({ZERO_EXP: g} if g else {})
        return g

    def __neg__(self):
        return Poly({m: -a for m, a in self.items()})

    def __add__(self, g):
        h = Poly(self)
        for m, a in Poly.coerce(g).items():
            h[m] = h.get(m, 0) + a
            if not h[m]:
                del h[m]
        return h

    __radd__ = __add__

    def __sub__(self, g):
        return self + (-g)

    def __rsub__(self, g):
        return -self + g

    def __mul__(self, g):
        if isinstance(g, int):
            return Poly({m: a*g for m, a in self.items() if g})
        h = {}
        for m, a in self.items():
            for n, b in g.items():
                p = tuple(map(add, m, n))
                h[p] = h.get(p, 0) + a*b
        return Poly({m: a for m, a in h.items() if a})

    __rmul__ = __mul__

    def __pow__(self, e):
        assert isinstance(e, int) and e >= 0
        return prod([self]*e, start=ONE)

    def __floordiv__(self, g):
        """Exact division by one divisor, lexicographic monomial order."""
        g = Poly.coerce(g)
        d = max(g)
        r, q = self, Poly()
        while r:
            m = max(r)
            t = tuple(map(sub, m, d))
            assert min(t) >= 0 and r[m] % g[d] == 0, "inexact division"
            z = Poly({t: r[m] // g[d]})
            q, r = q + z, r - z*g
        assert q*g == self
        return q

    def coeff(self, i, power):
        j = i-1
        return Poly({m[:j]+(0,)+m[j+1:]: a for m, a in self.items()
                     if m[j] == power})

    def degree(self, i):
        return max((m[i-1] for m in self), default=-1)

    def subst(self, values):
        """Simultaneous substitutions. Indices start at 1."""
        h = Poly()
        for m, a in self.items():
            term = Poly.coerce(a)
            for i, e in enumerate(m, 1):
                if e:
                    term = term * Poly.coerce(values.get(i, X[i]))**e
            h = h + term
        return h

    def diff(self, i):
        return sum((j*self.coeff(i, j)*X[i]**(j-1)
                    for j in range(1, self.degree(i)+1)), Poly())


ONE = Poly.coerce(1)
X = [None] + [Poly({tuple(int(i == j) for j in range(1,17)): 1})
              for i in range(1,17)]
EDGES = tuple(divmod(int(e), 10) for e in
              "34 14 13 12 27 25 58 78 89 59 49 47 35 36 67 69".split())


def tree_polynomial():
    """Check strict power counting on every nonempty proper edge set."""
    psi = Poly()
    for size in range(1, 17):
        for S in combinations(range(1, 17), size):
            component = list(range(10))
            loops = 0
            for edge in S:
                i, j = EDGES[edge-1]
                u, v = component[i], component[j]
                if u == v:
                    loops += 1
                else:
                    component = [u if k == v else k for k in component]
            assert size > 2*loops if size < 16 else loops == 8
            if size == 8 and loops == 0:
                # A forest on nine vertices with eight edges is a tree.
                exp = tuple(int(i not in S) for i in range(1, 17))
                psi[exp] = 1
    assert len(psi) == 3785
    print("Power counting: 65,534 proper nonempty edge sets. Trees: 3,785.")
    return psi


def trivalent(psi):
    # Group tree monomials by the three exponents at vertex 1.
    groups = {}
    for m, c in psi.items():
        key = tuple(i for i in (2,3,4) if m[i-1])
        exp = m[:1]+(0,0,0)+m[4:]
        groups.setdefault(key, Poly())[exp] = c
    f0, q = groups[(2,3)], groups[()]
    indices = (2,3,4)
    linear = [groups[(i,)] for i in indices]
    f = [(sum(linear)-2*g)//2 for g in linear]
    assert [len(g) for g in (f0, *f, q)] == [639,174,180,435,290]
    assert all(set(g.values()) == {1} for g in (f0, *f, q))
    assert f0*q == sum(g*h for g, h in combinations(f, 2))
    shifted = [f0*X[i]+g for i, g in zip(indices, f)]
    assert f0*psi == sum(g*h for g, h in combinations(shifted, 2))
    print("Trivalent identity and positivity: OK (before fixing x16).")
    return tuple(g.coeff(16,0)+g.coeff(16,1) for g in (f0, *f))


def bracket(f, g, i):
    """The determinant in the dlog identity. A constant factor is allowed."""
    assert f and g and max(f.degree(i), g.degree(i)) == 1
    h = f.coeff(i,1)*g.coeff(i,0)-f.coeff(i,0)*g.coeff(i,1)
    assert h and h.degree(i) == 0
    return h


def denominators(f0, f2, f3, f4):
    u, v = f2//X[1], f3//X[1]
    assert u.degree(1) == v.degree(1) == 0 and f0.coeff(1,0) == u+v
    pairs = [(u,u+v), (u+v,v), (u,v)]
    D = bracket(u, v, 5)
    for f, (m,n), sign in zip((f2,f3,f4), pairs, (-1,-1,1)):
        assert bracket(f0, f, 1) == sign*m*n
        assert bracket(m, n, 5) == D
    print("All three branches give the same D5 after sign choices.")
    r,s,t,p,h,x,y,z,w = X[7:16]
    L = z*w+z+w
    A = h*(z+w)+x*z+L
    B = h*(y*w+L)-x*y
    F = (r*s+r*t+s*t)*(p*A+B)+r*p*(h+x)*L+s*p*B
    G = s*p*(h*z+x*(z+1)+L)+t*(p*A+B)+p*(h+x)*L
    H = h*y*w-x*(y+L)
    I = h*(L+x*y+x*(z+1)+y*(w+z))+y*(L+x*(z+1))
    counts = [(3042,44,178), (2162,44,130), (498,23,44),
              (102,5,25), (85,1,85), (52,5,13)]
    for i, factor in enumerate((F,F,G,p*H,p,H), 6):
        other = D//factor
        sizes = (len(D), len(factor), len(other))
        assert sizes == counts[i-6]
        if i == 11:
            assert other == -I
        D = bracket(factor, other, i)
        assert all(D.degree(k) == 0 for k in range(1, i+1))
        print(f"x{i:2}:  D, factor, quotient {sizes}  --> {len(D)} monomials")
    expected = y**2*w*(L+x*(z+1))+x*(L+y)*(L+x*y+x*(z+1)+y*(z+w))
    assert -D == expected
    # Reuse variables x,y as X,Y on the right of the substitution.
    E = y**2*w*(1+x*(z+1))+x*(1+y)*(1+x*y*L+x*(z+1)+y*(z+w))
    assert (-D).subst({12:L*x,13:L*y}) == L**3*E
    assert determinant([[f.diff(i) for i in (12,13,14,15)]
                        for f in (L*x,L*y,z,w)]) == L**2
    P = bracket(L,E,14)
    printed98 = (x+x*w+y*x**2+x**2+y*x+w*y*x+y**2*w
                 +y**2*w**2+y**2*w*x+w**2*y*x)
    assert P == printed98 + x*y**2*w**2
    a,b,c = 1+y*(1+w),1+x,w
    assert determinant([[f.diff(i) for i in (12,13,15)]
                        for f in (a,b,c)]) == -(1+w)
    assert b*(a+c)*(a*c+b)-a*(b+c)*(c+1) == (1+w)*P
    print("D11, scaling, 11-term resultant and quartic identity: OK.")
    print("Extra term relative to arXiv:1301.3056v1 (98): X Y^2 w^2.")


def determinant(rows):
    n = len(rows)
    return sum((-1)**sum(i>j for i,j in combinations(perm, 2))
               * prod(row[col] for row,col in zip(rows, perm))
               for perm in permutations(range(n)))


def hessian(g):
    return [[g.diff(i).diff(j).get(ZERO_EXP, 0) for j in (1,2,3)]
            for i in (1,2,3)]


def rational_sector():
    """Clear denominators in the three-variable Jacobian and endpoint tests."""
    A,B,C,r,y,v = X[1:7]
    u = [r*A, r*y, r*v]
    assert determinant([[e.diff(i) for i in (4,5,6)] for e in u]) == A*r**2
    w = A+v
    assert sum(u)**2 == r**2*(w+y)**2
    # t=N/D, tau=M/L. Differentiate t in y and log(tau) in v.
    N,D = y*(w+B), B*(w+y)
    M,L = (A+B)*w, A*(w+B)
    assert N.subst({5:0}) == Poly() and N.subst({5:B}) == D.subst({5:B})
    assert M.subst({6:0}) == L.subst({6:0})
    assert M.subst({6:C}) == (A+B)*(A+C)
    assert L.subst({6:C}) == A*(A+B+C)
    assert M.degree(5) == L.degree(5) == 0
    nt = N.diff(5)*D - N*D.diff(5)
    nu = M.diff(6)*L - M*L.diff(6)
    assert nt*nu*(w+y)**2 == D**2*M*L
    # After clearing A=f0/fi, B=f0/fj and C=f0/fk from the ratio.
    i,j,k = X[7:10]
    assert (i+j)*(i+k) == i*j+j*k+k*i+i**2
    print("Rational sector coordinates, bounds and Jacobian: OK.")


def singularities():
    """Check the identities and the point blow-ups in the geometric appendix."""
    a,b,c,d,t = X[1:6]
    T = b*(a+c)*(a*c+b*d)-a*d*(b+c)*(c+d)
    J = T.subst({4:1})
    delta = J.coeff(1,1)**2-4*J.coeff(1,2)*J.coeff(1,0)
    Q = (t**2-1)*c**2-(2*t**3+t**2+1)*c+t**2*(t**2-1)
    assert delta.subst({2:t**2}) == Q*Q.subst({5:-t})
    assert Q.coeff(3,1)**2-4*Q.coeff(3,2)*Q.coeff(3,0) == (t+1)**3*(4*t**2-3*t+1)
    assert Q.diff(5).subst({5:-1}) == -2*(c+1)**2
    # Last column: radial coefficient, or Hessian determinant at the remaining point.
    data = [((0,0,0,1), (0,-1,1), 3, 1),
            ((0,0,1,0), (0,1,1), 2, 1),
            ((0,1,0,0), (-1,1,0), 2, -2),
            ((1,0,0,0), (0,0,1), 3, 2),
            ((0,0,-1,1), None, 0, 2),
            ((1,1,-1,1), (0,0,1), 3, 2)]
    blowups = 0
    for point, kernel, j, value in data:
        chart = max(i for i in range(1,5) if point[i-1])
        coords = iter(X[1:4])
        g = T.subst({i:1 if i == chart else next(coords)+v
                     for i,v in enumerate(point, 1)})
        assert min(map(sum, g)) == 2
        M = hessian(g)
        blowups += 1
        if kernel is None:
            assert determinant(M) == value != 0
            continue
        assert kernel[j-1] == 1
        assert all(sum(x*y for x,y in zip(row,kernel)) == 0 for row in M)
        assert any(M[i][k]*M[r][s] != M[i][s]*M[r][k]
                   for i,r in combinations(range(3),2) for k,s in combinations(range(3),2))
        # A rank-two tangent quadric has a single projective singular direction.
        strict = g.subst({i:X[j]*(X[i]+v) for i,v in enumerate(kernel,1) if i != j})//X[j]**2
        assert ZERO_EXP not in strict
        radial = strict.diff(j).get(ZERO_EXP, 0)
        if radial:
            assert radial == value == 1
        else:
            assert min(map(sum, strict)) == 2
            assert determinant(hessian(strict)) == value != 0
            blowups += 1
    assert blowups == 9
    print("Quartic discriminants and local charts: six points, nine point blow-ups.")


if __name__ == "__main__":
    denominators(*trivalent(tree_polynomial()))
    rational_sector()
    singularities()
    print("PASS. This verifies finite algebra only, not the period comparison theorem.")
