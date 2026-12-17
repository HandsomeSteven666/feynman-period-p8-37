"""Independent exact spot checks of the full change of variables in the paper.

Python >= 3.9, standard library only. Uses the graph Laplacian, not the tree
enumeration or polynomial factorization code in verify.py. A first-order jet
carries a rational value and fifteen rational derivatives. Tests at rational
points are diagnostics, not a replacement for the identities in the paper.
"""
from fractions import Fraction as Q
from math import prod
from random import Random
import sys

if not __debug__:
    sys.exit("Assertions are required. Run without -O.")

N = 15
EDGES = [None] + [tuple(map(int, pair)) for pair in
                  "34 14 13 12 27 25 58 78 89 59 49 47 35 36 67 69".split()]


class Jet:
    def __init__(self, value, ds=(Q(0),)*N):
        self.x, self.ds = Q(value), tuple(ds)

    @staticmethod
    def cast(a):
        return a if isinstance(a, Jet) else Jet(a)

    def __add__(a, b):
        b = Jet.cast(b)
        return Jet(a.x+b.x, (x+y for x,y in zip(a.ds,b.ds)))

    __radd__ = __add__

    def __neg__(a):
        return Jet(-a.x, (-x for x in a.ds))

    def __sub__(a, b):
        return a+(-b)

    def __rsub__(a, b):
        return -a+b

    def __mul__(a, b):
        b = Jet.cast(b)
        return Jet(a.x*b.x, (x*b.x+a.x*y for x,y in zip(a.ds,b.ds)))

    __rmul__ = __mul__

    def inv(a):
        return Jet(1/a.x, (-x/(a.x*a.x) for x in a.ds))

    def __truediv__(a, b):
        return a*Jet.cast(b).inv()

    def __rtruediv__(a, b):
        return a.inv()*b

    def __eq__(a, b):
        b = Jet.cast(b)
        return (a.x, a.ds) == (b.x, b.ds)


def val(x):
    return x.x if isinstance(x, Jet) else x


def det(matrix):
    M = [list(row) for row in matrix]
    n, out = len(M), Q(1)
    for j in range(n):
        k = next((i for i in range(j,n) if val(M[i][j])), None)
        if k is None:
            raise ArithmeticError("singular sample")
        if k != j:
            M[k],M[j] = M[j],M[k]
            out = -out
        out *= M[j][j]
        for i in range(j+1,n):
            if M[i][j] == 0:
                continue
            q = M[i][j]/M[j][j]
            for l in range(j+1,n):
                M[i][l] -= q*M[j][l]
    return out


def grounded(edges, roots, X):
    vertices = sorted({v for i in edges for v in EDGES[i]}-set(roots))
    lap = [[Q(0) for v in vertices] for u in vertices]
    for i in edges:
        a,b = EDGES[i]
        for u,v in ((a,b),(b,a)):
            if u in vertices:
                row = lap[vertices.index(u)]
                row[vertices.index(u)] += 1/X[i]
                if v in vertices:
                    row[vertices.index(v)] -= 1/X[i]
    return vertices,lap


def forest(edges, roots, X):
    return prod(X[i] for i in edges)*det(grounded(edges,roots,X)[1])


def test(point, i):
    X = [None]+[Jet(q, (Q(j==k) for k in range(N))) for j,q in enumerate(point)]+[Jet(1)]
    psi = forest(list(range(1,17)), [9], X)
    rest = [1]+list(range(5,17))
    terminals = {2:4, 3:3, 4:2}
    f0 = forest(rest,[4],X)
    def pair(k,l):
        return forest(rest,[terminals[k],terminals[l]],X)
    ab,ac,bc = pair(2,3),pair(2,4),pair(3,4)
    f = {2:(ab+ac-bc)/2,3:(ab+bc-ac)/2,4:(ac+bc-ab)/2}
    P = {k:f0/f[k] for k in terminals}
    U = {k:1/(X[k]+1/P[k]) for k in terminals}
    assert i == max(terminals,key=lambda k:(U[k]/P[k]).x)
    j,k = sorted(set(terminals)-{i})
    r0 = U[i]/P[i]
    y0,v0 = U[j]/r0,U[k]/r0
    b0 = P[i]+v0
    t0 = y0*(b0+P[j])/(P[j]*(b0+y0))
    tau = (P[i]+P[j])*b0/(P[i]*(b0+P[j]))
    assert 0 < r0.x < 1 and 0 < t0.x < 1 and tau.x > 1
    rho = [tau, f0/f[i]]
    u,v = f[2]/X[1],f[3]/X[1]
    rho.append({2:u/(u+v),3:(u+v)/v,4:u/v}[i])

    ell,m,r,s,t,p,h,x,y,z,w = X[5:16]
    nodes,M = grounded(list(range(7,17)),[3,4],X)
    def cramer(rhs, node):
        return det([[rhs[j] if v == node else row[k] for k,v in enumerate(nodes)]
                    for j,row in enumerate(M)])/det(M)
    bP = [Q((a==5)-(a==7)) for a in nodes]
    eta = cramer(bP,5)
    rho.append(m+eta)
    R = r*s+r*t+s*t
    alpha,beta,gamma,delta = t/R,s/R+1/p,r/R,1/p
    K = alpha*beta+alpha*gamma+beta*gamma-(alpha+gamma)*delta
    assert K*R == 1
    rho.append(K)

    L = z*w+z+w
    d,e,g,k0 = 1/x+1/L,1/y,1/h+w/L,z/L
    total = d+e+g
    bsum = e+(1+w)/L
    A0,B0,C0 = d+k0-d*d/total,g+k0-g*g/total,k0+d*g/total
    j1,j2 = 1/L-d*bsum/total,w/L-g*bsum/total
    A,B,C = A0+alpha+gamma,B0+beta+gamma,C0+gamma
    Z = A*B-C*C
    rho.extend([(A-A0)/Z,(A0*B-C*C)/(B*j1+C*j2),C/(A0*j2+C*j1)])
    scale = h*x*y*L*total
    assert scale*R*p*Z == forest(list(range(7,17)),[3,4],X)
    rhs = [1/y if n==5 else 1/z if n==6 else Q(0) for n in nodes]
    assert (B*j1+C*j2) == Z*(cramer(rhs,7)-cramer(rhs,5))
    H = h*y*w-x*(y+L)
    I = h*(L+x*y+x*(z+1)+y*(z+w))+y*(L+x*(z+1))
    assert scale*j2 == H and scale*A0 == I
    rho.append(H/I)
    X0,Y0 = x/L,y/L
    E = Y0*Y0*w*(1+X0*(z+1))+X0*(1+Y0)*(1+X0*Y0*L+X0*(z+1)+Y0*(z+w))
    rho.append(L/E)
    a,b,c = 1+Y0*(1+w),1+X0,w
    J = b*(a+c)*(a*c+b)-a*(b+c)*(c+1)
    coords = [r0,t0,*rho,a,b,c]
    assert len(rho)==10 and len(coords)==N
    jac = det([v.ds for v in coords])
    ratio = jac*psi.x**2/(prod(v.x for v in rho)*J.x)
    assert abs(ratio)==1, (i,ratio)
    return int(ratio)


if __name__ == "__main__":
    rng = Random(837)
    for i in (2,3,4):
        signs = []
        for _ in range(4):
            point = [Q(rng.randrange(2,41),rng.randrange(1,12)) for j in range(N)]
            point[i-1] = Q(1,100000)
            signs.append(test(point,i))
        expected = {2:1, 3:-1, 4:-1}[i]
        assert signs == [expected]*4
        print("sector", i, "signed ratios", signs)
    print("PASS: 12 exact full Jacobian tests. These are spot checks only.")
