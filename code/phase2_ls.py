"""Second-amplitude-order, toroidal 2m Fredholm test at circular resonances.

The radial expansion stops at cubic order.  The independent formal variable q
is the positive-frequency shape amplitude times exp(i m phi), and q**3=0.
No toroidal discretization or floating-point differentiation is involved.
"""
import argparse

import sympy as sp
from sympy.polys.agca.extensions import MonogenicFiniteExtension

from phase2_operator import _compiled_kernel


class Jet:
    """Scalar in K[q]/q^3, with K a SymPy exact coefficient field."""

    def __init__(self, a, b, c):
        self.a, self.b, self.c = a, b, c

    def __getitem__(self, index):
        # The staged kernel indexes a profile once to construct its scalar unit.
        if index != 0:
            raise IndexError(index)
        return self

    def __add__(self, other):
        if not isinstance(other, Jet):
            # SymPy FracElement.zero + a Python int can return that int
            # verbatim. Keep the coefficient field through later inversions.
            if isinstance(other, int) and hasattr(self.a, 'field'):
                other = self.a.field(other)
            return Jet(self.a+other, self.b, self.c)
        return Jet(self.a+other.a, self.b+other.b, self.c+other.c)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.a, -self.b, -self.c)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Jet):
            return Jet(self.a*other, self.b*other, self.c*other)
        return Jet(self.a*other.a,
                   self.a*other.b + self.b*other.a,
                   self.a*other.c + self.b*other.b + self.c*other.a)

    __rmul__ = __mul__

    def inverse(self):
        if not self.a:
            raise ZeroDivisionError('zero constant denominator in the staged equations')
        inv = self.a**(-1)
        return Jet(inv, -self.b*inv**2, (self.b**2*inv-self.c)*inv**2)

    def __truediv__(self, other):
        if isinstance(other, Jet):
            return self*other.inverse()
        return Jet(self.a/other, self.b/other, self.c/other)

    def __rtruediv__(self, other):
        return self.inverse()*other

    def __pow__(self, exponent):
        if exponent < 0:
            return self.inverse()**(-exponent)
        if exponent == 0:
            return self*0 + 1
        if exponent == 1:
            return self
        half = self**(exponent//2)
        square = half*half
        return square*self if exponent%2 else square


x = sp.Symbol('c')


def resonance_polynomial(m, pressure_sign=1):
    """Primitive quartic from the two linear minors in phase2_resonance.py."""
    if pressure_sign == -1 and m == 2:
        return sp.Poly(448084224*x**4+1358477568*x**3+1140122592*x**2
                       +592728528*x+195597617, x)
    if pressure_sign != 1:
        raise ValueError('the decreasing-pressure comparison is available for m=2')
    n = m*m
    return sp.Poly(448084224*x**4 + (74680704*n-860606208)*x**3
                   +(-18670176*n**2-6223392*n+578239200)*x**2
                   +(1555848*n**2-29046024*n-157791984)*x
                   +1166886*n**3+1577016*n**2+6680478*n+15002321, x)


def det3(a, b, f):
    return (a[0]*(b[1]*f[2]-b[2]*f[1]) - b[0]*(a[1]*f[2]-a[2]*f[1])
            + f[0]*(a[1]*b[2]-a[2]*b[1]))


def certificate(m, K, c, imag, *, pressure_sign=1):
    def ratio(a, b):
        return K(a)/K(b)

    zero, one = K(0), K(1)
    assert imag**2 == -one
    n = m*m
    P = resonance_polynomial(m,pressure_sign)
    assert not sum((K(v)*c**j for j, v in enumerate(reversed(P.all_coeffs()))), zero)
    w, p = ratio(1,3), ratio(pressure_sign,7)
    if pressure_sign == 1:
        mean = ratio(-59,252)
        t = -(5334336*c**3 + (592704*n-8234352)*c**2
              + (444528*n**2+1067220*n+3288012)*c
              - 325458*n**2-649887*n-196585)/K(42336*(7*n-4))
        b30 = (7056*c**2-19656*c-1764*t+11785)/K(5292)
        shear = -(5292*c**2-5481*c+1985)/K(2646)
        radial_const, vertical_const = -65,-29
    else:
        mean = ratio(661,252)
        t = -ratio(63,16)*c**3-ratio(571,64)*c**2+ratio(20077,16128)*c+ratio(3808717,1354752)
        b30 = (7056*c**2+61992*c-1764*t+54373)/K(5292)
        shear = -(5292*c**2+8127*c+5513)/K(2646)
        radial_const, vertical_const = 79,43
    d = m*imag
    ar, az = -2*(84*c-63*d**2+radial_const)/K(21), -2*d*(84*c+vertical_const)/K(7)
    assert az
    # Normalize the positive Fourier coefficient of radial displacement to 1.
    # For a real perturbation Re[F exp(im phi)], all quadratic terms get 1/4.
    G = -ar/az
    k1, t1 = K(n-1), -(n-1)*d*G
    s1 = -2*t1/d
    kernel = _compiled_kernel()

    def evaluate(k2, t2):
        # The q^2 coefficient of k^-4 - 2 k^-2 is 4 k1^2.  The
        # q^2 coefficient of 2 k^-2 tau is 2 t2 - 4 k1 t1.
        s2 = (4*k1*t1 - w*(s1**2+4*k1**2) - 2*t2)/(2*d)
        def derivative(jet):
            return Jet(zero, d*jet.b, 2*d*jet.c)
        rows = kernel(Jet(one,k1,k2), Jet(zero,t1,t2), Jet(zero,s1,s2), derivative,
                      length=one, eta=one, omega=w, iota2=shear, I2=w, p2=p,
                      b2=(mean+c,zero,mean-c), b3=(b30,zero,t,zero), I4=zero,
                      p4=zero, stack=tuple)
        assert all(not j.a and not j.b for j in rows), 'constant or linear obstruction'
        assert not rows[0].c, 'second Riccati harmonic'
        return tuple(j.c for j in rows[1:])

    force = evaluate(zero,zero)
    kcol = tuple(x-y for x,y in zip(evaluate(one,zero),force))
    tcol = tuple(x-y for x,y in zip(evaluate(zero,one),force))
    # Opposite sign in the second entry converts vertical displacement to
    # torsion, delta tau = -d_2m((2m)^2-1)G. The independent closed linear O2
    # formula is the first row of circular_block in phase2_resonance.py.
    d2m = 2*d
    assert kcol[0] == -2*(84*c-63*d2m**2+radial_const)/K(21)
    assert tcol[0] == 2*(84*c+vertical_const)/K(7)
    determinant = det3(kcol,tcol,force)
    assert determinant, 'forcing compatible at the tested harmonic'
    return kcol,tcol,force,determinant


def run_mode(m, pressure_sign=1):
    if m < 2:
        raise ValueError('the circular shape symbol is defined here for |m| >= 2')
    P = resonance_polynomial(m,pressure_sign)
    print(f'\np2={pressure_sign}/7; m={m}; doubled mode={2*m}; P(c) =',P.as_expr(),flush=True)
    if m == 3:
        assert P.count_roots(1,sp.Rational(11,10)) == P.count_roots(sp.Rational(7,5),sp.Rational(3,2)) == 1
    modular = []
    witnesses = ((109,65,33),(113,25,15)) if m == 3 else ()
    for p,cv,ii in witnesses:
        K = sp.GF(p)
        cols = certificate(m,K,K(cv),K(ii),pressure_sign=pressure_sign)
        print(f'F_{p}: c={cv}, i={ii}, all divisions defined and all 0th/1st rows and 2nd Riccati zero.')
        print('  rows =', [list(map(int,row)) for row in zip(*cols[:3])])
        print('  determinant =',int(cols[3]),flush=True)
        modular.append((p,cv,int(cols[3])))
    covered = 0
    for factor,power in P.factor_list()[1]:
        assert power == 1
        roots = factor.real_roots()
        if not roots:
            continue
        covered += len(roots)
        # Since Q(alpha) is real at a real root, adjoining i doubles its
        # degree; consequently this irreducible factor stays irreducible over Q(i).
        K = MonogenicFiniteExtension(factor.set_domain(sp.QQ_I))
        *_,det = certificate(m,K,K.generator,K(sp.I),pressure_sign=pressure_sign)
        D = sp.Poly(det.as_expr(),x,domain=sp.QQ)
        assert 0 <= D.degree() < factor.degree() and sp.gcd(D,factor).degree() == 0
        for p,cv,residue in modular:
            if factor.eval(cv) % p == 0:
                numerator,denominator = D.eval(cv).as_numer_denom()
                assert int(numerator)*pow(int(denominator),-1,p)%p == residue
        print('Irreducible factor =',factor.as_expr(),'; real roots =',len(roots))
        print('Exact determinant (F=1) modulo this factor =',sp.factor(D.as_expr()))
        print('gcd(det,factor) = 1; finite-field witnesses, if listed above, agree.')
        print('Approximate (c,det) ordered by c:',[(r.evalf(11),D.eval(r).evalf(12)) for r in roots])
    assert covered == P.count_roots(-sp.oo,sp.oo)
    print(f'Covered every real root: {covered}.',flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('modes',type=int,nargs='*',default=[3,4,5])
    args = parser.parse_args()
    print('q = positive m amplitude * exp(i m phi); F=1, G=-A00/A01.')
    print('The rank-one branch t=T(c,m^2) is derived by phase2_resonance.py.')
    print('At q^2 both K2 and T2 are free. They include axis and toroidal-angle reparametrization effects.')
    print('S2 = [4 K1 T1 - w(S1^2+4 K1^2) - 2 T2]/(2 i m) from Riccati; S1=-2 T1/(i m).')
    print('Rows O2,O3a,O3b; columns K2,T2,quadratic forcing at 2m.')
    print('The Riccati row vanishes through q^2. Each other row vanishes through q for every tested root.')
    print('For a real convention Re(F exp(i m phi)), multiply the forcing column and determinant by 1/4.')
    print('First-order constant profile retunings and mean gauges have no 2m coefficient for a pure m tangent.')
    for m in args.modes:
        run_mode(m)
    run_mode(2,pressure_sign=-1)


if __name__ == '__main__':
    main()
