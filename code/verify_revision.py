"""Short exact checks for the cubic perturbation and the harmonic Cauchy jets.

Run next to verify_cmp_certificates.py with SymPy 1.14.0. The separate Lean
proof of the cubic increment is indexed in theorem_map.md.
"""
import sympy as sp
import verify_cmp_certificates as rec


def check_pressure():
    c = rec.C
    d, t = sp.symbols("d t")
    x = sp.Integer(4)
    _, K, S, f = rec.generic_rows()
    num, den = rec._t_numbers(c, x)
    values = {d: 2 * sp.I, t: num / den}
    k, s, f = (sp.Matrix([v.as_expr().subs(values) for v in col]) for col in (K, S, f))
    increment = sp.Matrix([0, -28800*c-sp.Rational(167712, 7),
                           -1920*c-sp.Rational(16096, 7)])
    P = rec.negative_polynomial(2)
    D = sp.Poly(k.cross(s).dot(f).expand(), c, domain=sp.QQ)
    D_inc = sp.Poly(k.cross(s).dot(increment).expand(), c, domain=sp.QQ)
    remainder = D_inc.rem(P)
    assert remainder.degree() == 3 and remainder.LC() == 98869248
    assert D_inc.gcd(P).is_one and D.gcd(P).is_one
    lam = (-D*D_inc.invert(P)).rem(P)
    assert (D+lam*D_inc).rem(P).is_zero and lam.gcd(P).is_one
    print("D_increment mod P =", remainder.as_expr())
    print("The original and incremental determinants are units. The corrected one vanishes modulo P.")
    r = sp.Rational
    P6, _ = rec.t3_witness_curve(r(4, 5), r(2, 7), -r(1, 9))
    for lo, hi in ((-r(138, 67), -r(35, 17)), (-r(73, 41), -r(89, 50))):
        assert P6.eval(lo)*P6.eval(hi) < 0 and P6.count_roots(lo, hi) == 1
    for p, Q in ((29, P), (37, P6)):
        primitive = Q.clear_denoms(convert=True)[1].primitive()[1]
        poly = sp.Poly(primitive.as_expr(), c, modulus=p)
        assert poly.degree() == 4 and poly.gcd(sp.Poly(c**(p*p)-c, c, modulus=p)).degree() == 0
        print("Irreducible quartic, monic modulo", p, "=", poly.monic().as_expr())


def check_vacuum():
    xi, x = sp.symbols("xi x")
    F, G, a, b, h, k = sp.symbols("F G f3 f4 h2 h3")
    R = 1+xi
    p = -F/x+F*xi-(x+1)*F*xi**2/2+a*xi**3+b*xi**4
    q = G-x*G*xi+h*xi**2+k*xi**3

    def strength(poly):
        return -sp.diff(poly, xi)-x*poly/R

    def jet(poly, n):
        return sp.factor(sp.diff(strength(poly), xi, n).subs(xi, 0)/sp.factorial(n))

    def second_z(poly):
        return -sp.diff(poly, xi, 2)-sp.diff(poly, xi)/R+x*poly/R**2

    assert jet(p, 0) == jet(p, 1) == jet(q, 0) == 0
    rows = sp.Matrix([jet(p, 2), jet(p, 3), jet(q, 1), jet(q, 2)])
    T = rows.jacobian([a, b, h, k])
    assert T.is_lower and T.diagonal().tolist() == [[-3, -4, -2, -3]] and T.det() == 72
    g20, g30, g11, g21 = rows
    g02, g12, g03 = jet(second_z(p), 0)/2, jet(second_z(p), 1)/2, jet(second_z(q), 0)/6
    B = sp.Matrix([[1, 0, 1, 0, 0, 0, 0],
                   [0, sp.Rational(1, 2), 0, 0, 1, 0, 3],
                   [4, 0, 3, 3, 0, 1, 0]])
    g = sp.Matrix([g20, g11, g02, g30, g21, g12, g03])
    assert (B*g-(x-1)*sp.Matrix([F, -x*G, -x*F])).applyfunc(sp.simplify).is_zero_matrix
    W2 = sp.Matrix([[3, 0, 1], [0, 1, 0], [1, 0, 3]])/8
    W3 = sp.Matrix([[5, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 5]])/16
    assert B*sp.diag(W2, W3).inv()*B.T == sp.Matrix([[4, 0, 14], [0, 34, 0], [14, 0, 83]])
    print("Vacuum minor:", T, "det =", T.det())
    print("The three jet equations and the joint dual Gram matrix agree.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization to enable the exact checks.")
    check_pressure()
    check_vacuum()
