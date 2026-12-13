"""Isotropic Boozer near-axis recursion in a regular transverse disk.

The tuple (i,j) labels the coefficient of u**i*v**j, with no factorials.
All coefficients are SymPy expressions in the Boozer angle phi. Multiplication
is truncated at degree 3; coordinate derivatives are taken before truncating
a supplied coordinate polynomial. Positive flux and G0 conventions.
"""
from dataclasses import dataclass
import sympy as s

phi = s.Symbol("phi", real=True)
u, v = s.symbols("u v", real=True)
one = {(0, 0): s.S.One}
U, V = {(1, 0): s.S.One}, {(0, 1): s.S.One}
q = {(2, 0): s.S.One, (0, 2): s.S.One}


def add(*polys):
    out = {}
    for p in polys:
        for key, value in p.items():
            out[key] = out.get(key, 0) + value
    return {k: x for k, x in out.items() if x != 0}


def scale(p, factor):
    return {k: factor*x for k, x in p.items() if factor*x != 0}


def mul(*polys):
    product = one
    for p in polys:
        out = {}
        for (i, j), a in product.items():
            for (k, l), b in p.items():
                if i+j+k+l <= 3:
                    key = (i+k, j+l)
                    out[key] = out.get(key, 0) + a*b
        product = out
    return product


def partial(p, axis):
    if axis == "u":
        return {(i-1, j): i*x for (i, j), x in p.items() if i}
    if axis == "v":
        return {(i, j-1): j*x for (i, j), x in p.items() if j}
    if axis == "phi":
        return {k: s.diff(x, phi) for k, x in p.items()}
    raise ValueError(axis)


def rotation(p):
    return add(mul(U, partial(p, "v")), scale(mul(V, partial(p, "u")), -1))


def degree(p, n):
    return {k: x for k, x in p.items() if sum(k) == n}


def expr(p):
    return sum((x*u**i*v**j for (i, j), x in p.items()), s.S.Zero)


def dot(a, b):
    return add(*(mul(x, y) for x, y in zip(a, b)))


def cross(a, b):
    return tuple(add(mul(a[(i+1) % 3], b[(i+2) % 3]),
                     scale(mul(a[(i+2) % 3], b[(i+1) % 3]), -1)) for i in range(3))


def reciprocal(p):
    constant = s.sympify(p[(0, 0)])
    minus_remainder = scale({k: x for k, x in p.items() if k != (0, 0)}, -1/constant)
    term = one
    out = one
    for _ in range(3):
        term = mul(term, minus_remainder)
        out = add(out, term)
    return scale(out, 1/constant)


@dataclass
class Profiles:
    length: object      # d(arc length)/dphi, constant in QS
    kappa: object
    tau: object
    B0: object          # also Bbar in the radial coordinate
    omega: object       # iota0 - N
    N: object = 0
    iota2: object = 0
    I2: object = 0
    G2: object = 0
    I4: object = 0
    G4: object = 0
    p2: object = 0      # pressure in units with mu0 = 1, or use mu0*p
    p4: object = 0

    def __post_init__(self):
        for name in self.__dataclass_fields__:
            setattr(self, name, s.sympify(getattr(self, name)))


def equations(xyz, strength, beta, f):
    """Return J, S, covariant disk one-form (A,C), and force-balance MDE.

    J, S are the volume Jacobian and squared-length residual. Curl of (A,C)
    at degree n-1 is independent of Z[n+1]. The MDE is complete through
    degree 2 with the profile slots provided here.
    """
    X, Y, Z = xyz
    L, k, t = f.length, f.kappa, f.tau
    omega = add(scale(one, f.omega), scale(q, f.iota2))
    dphi_x = (add(partial(X, "phi"), scale(Z, L*k), scale(Y, -L*t)),
              add(partial(Y, "phi"), scale(X, L*t)),
              add(scale(one, L), partial(Z, "phi"), scale(X, -L*k)))
    D = tuple(add(e, mul(omega, rotation(x))) for e, x in zip(dphi_x, xyz))
    eu, ev = (tuple(partial(x, axis) for x in xyz) for axis in ("u", "v"))
    G0 = f.B0*L
    iota0 = f.N + f.omega
    H = add(scale(one, G0), scale(q, f.G2+iota0*f.I2))
    invB = reciprocal(strength)
    length_target = mul(H, invB)
    T = mul(length_target, invB)
    J = add(dot(cross(eu, ev), dphi_x), scale(T, -f.B0))
    S = add(dot(D, D), scale(mul(length_target, length_target), -1))
    I_over_q = add(scale(one, f.I2), scale(q, f.I4))
    A = add(dot(D, eu), scale(mul(T, beta, U), -f.B0), mul(T, I_over_q, V))
    C = add(dot(D, ev), scale(mul(T, beta, V), -f.B0), scale(mul(T, I_over_q, U), -1))
    profile_deriv = add(scale(one, 2*(f.G2+iota0*f.I2)/f.B0),
                        scale(q, (4*(f.G4+iota0*f.I4)+2*f.iota2*f.I2)/f.B0))
    ppsi = add(scale(one, 2*f.p2/f.B0), scale(q, 4*f.p4/f.B0))
    M = add(partial(beta, "phi"), mul(omega, rotation(beta)),
            scale(profile_deriv, -1), scale(mul(T, ppsi), -1))
    return {"J": J, "S": S, "A": A, "C": C, "M": {k:x for k,x in M.items() if sum(k)<=2}}


def disk_curl(eq, n):
    return add(partial(degree(eq["C"], n), "u"), scale(partial(degree(eq["A"], n), "v"), -1))


def stage(n, xyz_lower, strength, beta, f, *, name_coefficients=None):
    """Eliminate the nth shape order. Supply compatible lower jets and beta.

    B_n is prescribed and independent of phi for QS. Returns a particular
    shape (h=0) and all n coefficients of the residual disk curl. Functions
    may be differentiated when substituted in a subsequent call.
    """
    if n not in (2, 3):
        raise ValueError("stage requires order 2 or 3")
    X, Y, Z = xyz_lower
    if any(sum(k) >= n for p in xyz_lower for k in p):
        raise ValueError("supply only orders strictly below n")
    if X.get((0,1), 0) != 0 or Z.get((1,0), 0) != 0 or Z.get((0,1), 0) != 0:
        raise ValueError("need the first-order QS phase gauge X1=a*u, Z1=0")
    a = X[(1,0)]
    eq = equations((X,Y,Z), strength, beta, f)
    Zn = scale(add(mul(U, degree(eq["A"], n-1)), mul(V, degree(eq["C"], n-1))),
               -1/(n*f.length))
    if name_coefficients:
        Zn = name_coefficients("Z", Zn, n)
    Z = add(Z, Zn)
    eq = equations((X,Y,Z), strength, beta, f)
    Xn = scale(degree(eq["S"], n), 1/(2*f.length**2*f.kappa))
    if name_coefficients:
        Xn = name_coefficients("X", Xn, n)
    X = add(X, Xn)
    eq = equations((X,Y,Z), strength, beta, f)
    Yn = {(i,j+1): -x/(f.length*a*(j+1)) for (i,j),x in degree(eq["J"], n-1).items()}
    if name_coefficients:
        Yn = name_coefficients("Ypart", Yn, n)
    Y = add(Y, Yn)
    eq = equations((X,Y,Z), strength, beta, f)
    return (X, Y, Z), disk_curl(eq, n)


def compatibility(n, forcing, xyz1, f):
    """Nonresonant regular branch. Output h and n-1 differential obstructions."""
    X, Y, Z = xyz1
    b, c = Y.get((1,0), 0), Y[(0,1)]
    if s.sympify(f.omega).is_zero:
        raise ValueError("omega=0: use the uneliminated disk curl and its period condition")
    h = forcing.get((n-2,1), 0)/(n*(n-1)*c*f.omega)
    differential = forcing.get((n-1,0), 0) + n*(c*s.diff(h,phi)
                       + (2*b*f.omega-s.diff(c,phi))*h)
    untouched = [forcing.get((n-1-j,j), 0) for j in range(2,n)]
    return h, [differential, *untouched]
