"""Circular QS resonance and second shape-amplitude obstruction for p2=-1/7.

The cubic radial expansion and coordinate normalizations are those of
phase2_operator. The shape parameter is independent of radial distance.
negative_certificate uses a unit positive Fourier coefficient of radial
displacement. generic_rows uses a denominator-free polynomial polarization.
"""
from functools import lru_cache

import sympy as sp
from sympy.polys.rings import ring

from phase2_ls import Jet, det3
from phase2_operator import _compiled_kernel


C,N = sp.symbols('c n')


def _quartic(c,n):
    return (448084224*c**4+(74680704*n+1059754752)*c**3
            +(-18670176*n**2+143138016*n+866293344)*c**2
            +(1555848*n**2+72306360*n+278609520)*c
            +1166886*n**3+4244184*n**2+6728862*n+26094521)


def _t_numbers(c,n):
    numerator = -(5334336*c**3+(592704*n+9716112)*c**2
                  +(444528*n**2-2870028*n+2681196)*c
                  +436590*n**2-2449167*n-997489)
    return numerator,42336*(7*n+4)


def negative_polynomial(m):
    """Linear resonance quartic for toroidal mode m, with positive leading coefficient."""
    return sp.Poly(_quartic(C,m*m),C,domain=sp.QQ)


def negative_t(m,c):
    """Rank-one value b32=T(c,m²) for a SymPy symbolic or exact field scalar."""
    if isinstance(c,int):
        c = sp.Integer(c)
    numerator,denominator = _t_numbers(c,m*m)
    return numerator/(denominator*(0*c+1))


def _rows(one,d,c,t,k1,t1,s1,divide):
    zero = one*0
    w = one/3
    mean = 661*one/252
    shear = -(5292*c**2+8127*c+5513)/2646
    b30 = (7056*c**2+61992*c-1764*t+54373)/5292
    kernel = _compiled_kernel()

    def evaluate(k2,t2):
        s2 = divide(4*k1*t1-w*(s1**2+4*k1**2)-2*t2,2*d)
        def derivative(jet):
            return Jet(zero,d*jet.b,2*d*jet.c)
        rows = kernel(Jet(one,k1,k2),Jet(zero,t1,t2),Jet(zero,s1,s2),derivative,
                      length=one,eta=one,omega=w,iota2=shear,I2=w,p2=-one/7,
                      b2=(mean+c,zero,mean-c),b3=(b30,zero,t,zero),
                      I4=zero,p4=zero,stack=tuple)
        assert all(not r.a for r in rows)
        assert not rows[0].b and not rows[0].c and not rows[1].b
        return tuple(r.b for r in rows[2:]),tuple(r.c for r in rows[1:])

    linear,force = evaluate(zero,zero)
    _,with_k = evaluate(one,zero)
    _,with_t = evaluate(zero,d)
    K = tuple(a-b for a,b in zip(with_k,force))
    T = tuple(divide(a-b,d) for a,b in zip(with_t,force))
    assert K[0] == -2*(84*c-63*(2*d)**2+79)/21 and T[0] == 2*(84*c+43)/7
    return linear,K,T,force


@lru_cache(maxsize=1)
def generic_rows():
    """Return linear cubic rows and quadratic K,T,F columns over QQ[d,c,t].

    Fourier derivative d=i*m. Polarization is (K1,T1)=d²(B,-A).
    Divide F by (d² B/(m²-1))² to normalize the radial displacement to 1.
    """
    R,d,c,t = ring('d,c,t',sp.QQ)
    A,B = -2*(84*c-63*d**2+79)/21,2*(84*c+43)/7
    return _rows(R.one,d,c,t,d**2*B,-d**2*A,2*d*A,lambda a,b:a.exquo(b))


def negative_certificate(m,field,c,imag):
    """Return (K,T,F,det) at an algebraic/finite-field root, radial F1=1."""
    n = m*m
    one = field(1)
    assert m >= 2 and not _quartic(c,n) and imag**2 == -one
    d = m*imag
    A,B = -2*(84*c-63*d**2+79)/21,2*(84*c+43)/7
    assert B
    k1,t1 = (n-1)*one,-(n-1)*A/B
    linear,K,T,force = _rows(one,d,c,negative_t(m,c),k1,t1,-2*t1/d,lambda a,b:a/b)
    assert all(not r for r in linear)
    return K,T,force,det3(K,T,force)


def linear_locus():
    """Derive the two rank-one equations from the independent circular linearization."""
    from phase2_resonance import circular_block
    d,t=sp.symbols('d t')
    profiles,block = circular_block(d,C,-sp.Rational(1,7),t)
    assert block[0,0] == sp.factor(-2*(84*C-63*d**2+79)/21)
    assert block[0,1] == sp.factor(-2*d*(84*C+43)/7)
    a,b = [sp.cancel(block[[0,j],:].det()/d).expand().subs(d**2,-N) for j in (1,2)]
    slope = sp.factor(a.diff(t))
    assert sp.expand(slope+sp.Rational(96,7)*(7*N+4))==0
    T = sp.cancel(-a.subs(t,0)/slope)
    nu,de = _t_numbers(C,N)
    assert sp.cancel(T-nu/de)==0 and sp.cancel(a.subs(t,T))==0
    P = _quartic(C,N)
    ratio = sp.factor(b.subs(t,T)/P)
    assert sp.cancel(ratio*(7*N+4)).is_nonzero and not sp.cancel(ratio*(7*N+4)).free_symbols
    assert sp.factor(P.subs(C,-sp.Rational(43,84)))==1134*(7*N+4)**2*(21*N-50)
    print('p2=-1/7; w=I2=1/3; L=B0=eta=1; I4=p4=B2s=b31=b33=0. Circular base:',profiles)
    print('O2 curvature/torsion row A=-2(84c-63d²+79)/21, B=2(84c+43)/7, d=i m.')
    print('At B=0, A=-24/7-6n is nonzero for n=m²>=4. Both linear minors vanish iff t=T and P=0.')
    print('First divided minor derivative in t =',slope,'; remaining divided minor at T =',ratio,'*P')
    print('T =',sp.factor(T))
    print('P =',sp.collect(P,C))
    print('P(-43/84,n)=1134(7n+4)^2(21n-50); every resonant integer mode admits unit radial normalization.')


def real_roots():
    P = _quartic(C,N)
    sign,factors = sp.factor_list(sp.discriminant(P,C),N)
    assert sign > 0 and len(factors)==2
    disc = None
    for factor,exp in factors:
        if exp == 1:
            disc = sp.Poly(factor,N,domain=sp.QQ)
        else:
            assert exp==2 and factor==7*N+4
    assert disc is not None and disc.degree()==9
    lo,hi=sp.Rational(239,5),sp.Rational(287,6)
    assert disc.count_roots(4,sp.oo)==disc.count_roots(lo,hi)==1
    assert 36<lo<hi<49
    assert negative_polynomial(2).count_roots(-sp.oo,sp.oo)==2
    assert negative_polynomial(7).count_roots(-sp.oo,sp.oo)==4
    print('disc_c(P)=',sign,'*(7n+4)^2*',disc.as_expr())
    print('Sturm counts: the discriminant has just one zero on [4,infinity), in (239/5,287/6), between 36 and 49.')
    print('Real c roots at n=4 and 49: 2 and 4. The quartic has constant nonzero leading coefficient.')
    print('Hence |m|=2,...,6 each has 2 distinct real resonances; every |m|>=7 has 4.')


def quadratic_elimination():
    linear,K,T,force = generic_rows()
    D = det3(K,T,force)
    S,c,n = ring('c,n',sp.QQ)
    P = _quartic(c,n)
    nu,de = _t_numbers(c,n)

    def substitute(poly):
        tdeg=max(j for _,_,j in poly)
        out=S.zero
        for (k,i,j),v in poly.items():
            assert k%2==0
            out += v*(-n)**(k//2)*c**i*nu**j*de**(tdeg-j)
        return out.rem(P)

    assert all(not substitute(row) for row in linear if row)
    reduced=sp.Poly(substitute(D).as_expr(),C,N,domain=sp.QQ).primitive()[1]
    result=sp.Poly(sp.resultant(P.as_expr(),reduced.as_expr(),C),N,domain=sp.QQ).primitive()[1]
    roots=result.ground_roots()
    assert all(not k.is_Integer or k<4 for k in roots)
    trivial=sp.prod((N-a)**b for a,b in roots.items())
    H=result.exquo(sp.Poly(trivial,N,domain=sp.QQ)).clear_denoms(convert=True)[1].primitive()[1]
    for prime in sp.primerange(2,509):
        if H.LC()%prime and all(H.eval(j)%prime for j in range(prime)):
            break
    else:
        raise ArithmeticError('no finite-field root exclusion under 509')
    print('Generic quadratic m+m=2m; (K1,T1)=d²(B,-A), d=i m; both second-order curvature and torsion unrestricted.')
    print('Riccati residual zero through amplitude 2. Linear O3a/O3b numerators vanish modulo P at t=T.')
    print('Determinant terms before t=T =',len(D),'; t degree =',max(k[2] for k in D))
    print('Reduced determinant degrees in c,n:',reduced.degree(C),reduced.degree(N))
    print('Primitive resultant degree:',result.degree(),'; all rational roots with multiplicity:',roots)
    print('Residual primitive factor degree:',H.degree(),'; prime:',prime)
    print('Remaining primitive H23 over ZZ (descending coefficients):',H.all_coeffs())
    print('Descending coefficients modulo prime:',[int(v%prime) for v in H.all_coeffs()])
    print('Values at successive residues:',[int(H.eval(j)%prime) for j in range(prime)])
    print('No integer n>=4 can have a common zero of P and the doubled-harmonic determinant.')
    print('P at fixed c has degree 3 in n, leading coefficient 1166886. Only finitely many nonrigid linear modes survive.')
    print('For the largest M>=2, forcing at 2M comes only from M+M, and mean retunings cannot enter.')
    print('Thus mixed nonrigid first-order tangents are also excluded for a twice-differentiable amplitude branch.')


def main():
    linear_locus()
    real_roots()
    quadratic_elimination()


if __name__=='__main__':
    main()
