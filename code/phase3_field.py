"""Sharp doubled-harmonic cubic field cost at the decreasing-pressure resonances.

Run from the topic directory with python code/phase3_field.py [m ...].
All minimizer and finite-field checks are exact. Bounds refer to the mixed
Taylor coefficient in shape amplitude and minor radius, at fixed lower QS.
"""
import argparse
from itertools import combinations

import sympy as s
from sympy.polys.agca.extensions import MonogenicFiniteExtension

from near_axis import Profiles, U, V, add, stage, compatibility, phi
from derive_qs import qs_pressure
from phase2_linear import Jet, field_strength_response


def response():
    """Hold the complete B2s=0, p2=-1/7 base family symbolic in c,t."""
    c,t,d=s.symbols('c t d')
    mean=s.Rational(661,252)
    prof=Profiles(1,1,0,1,s.Rational(1,3),I2=s.Rational(1,3),p2=-s.Rational(1,7),
                  iota2=-(5292*c**2+8127*c+5513)/2646)
    B={(0,0):1,(1,0):1,(2,0):mean+c,(0,2):mean-c,(2,1):0,(1,2):t,(0,3):0,
       (3,0):(7056*c**2+61992*c-1764*t+54373)/5292}
    B={key:s.sympify(z) for key,z in B.items()}
    prof,beta=qs_pressure(B,prof)
    (X,Y,Z),forcing=stage(2,(U,V,{}),B,beta,prof)
    h,lower=compatibility(2,forcing,(U,V,{}),prof)
    assert s.simplify(lower[0])==0
    hierarchy={2:{'shape':(X,add(Y,{(2,0):h}),Z)},'profiles':prof,'beta':beta,'strength':B}
    known={s.Function('constant')(phi):Jet(0,s.ImmutableMatrix([0]))}
    H,W,_=field_strength_response(d,hierarchy,known)
    m=s.Symbol('m',positive=True,integer=True)
    H=H.subs(d,2*s.I*m).row_insert(0,s.zeros(1,4))
    schur=(H[1:,:]*W.inv()*H[1:,:].H).applyfunc(s.factor)
    n=m*m
    expected=128*s.Matrix([[324*n*n-27*n+1,27*n-1],[27*n-1,9*n+1]])/9
    assert (schur-expected).applyfunc(s.expand)==s.zeros(2)
    assert s.factor(schur.det()-1024*(2*m)**2*(3*(2*m)-2)**2*(3*(2*m)+2)**2/9)==0
    return m,H,W


def embed(field,expr,imag):
    """Reduce a Gaussian rational in any characteristic with specified image of i."""
    def rational(value):
        num,den=s.Rational(value).as_numer_denom()
        return field(int(num))/field(int(den))
    return rational(s.re(expr))+imag*rational(s.im(expr))


def minimize(field,columns,bar_columns,H,bar_H,W,imag):
    """Solve the constrained minimization using both formal images i and -i.

    This same routine works over Q(i,c) and after split-prime reduction. In
    finite characteristic 'bar' is a separate evaluation and positivity is
    asserted only over the real algebraic embeddings in the caller.
    """
    def dot(a,b):
        return sum((u*v for u,v in zip(a,b)),field(0))
    def project(cols,h):
        k,t,f,det=cols
        ell=[k[(i+1)%3]*t[(i+2)%3]-k[(i+2)%3]*t[(i+1)%3] for i in range(3)]
        assert dot(ell,f)==det and dot(ell,k)==dot(ell,t)==field(0)
        return [dot(ell,[h[i][j] for i in range(3)]) for j in range(4)]
    Winv=W.inv()
    def metric(matrix,vector):
        return [dot([embed(field,matrix[i,j],imag) for j in range(4)],vector) for i in range(4)]
    q=project(columns,H); qbar=project(bar_columns,bar_H)
    riesz=metric(Winv,qbar); bar_riesz=metric(Winv,q)
    dual_sq=dot(q,riesz)
    assert dual_sq and dual_sq==dot(qbar,bar_riesz)
    k,t,f,det=columns
    detbar=bar_columns[-1]
    assert det and detbar
    best=[-det*z/dual_sq for z in riesz]
    bar_best=[-detbar*z/dual_sq for z in bar_riesz]
    assert dot(q,best)==-det and dot(qbar,bar_best)==-detbar
    cost_sq=det*detbar/dual_sq
    metric_best=metric(W,best)
    assert all(v*dual_sq+det*z==field(0) for v,z in zip(metric_best,qbar))
    assert cost_sq==dot(bar_best,metric_best)
    # Select an invertible pair of equations; no fixed cofactor is assumed.
    residual=[f[i]+dot(H[i],best) for i in range(3)]
    for i,j in combinations(range(3),2):
        pivot=k[i]*t[j]-k[j]*t[i]
        if pivot:
            k2=(t[i]*residual[j]-t[j]*residual[i])/pivot
            tau2=(k[j]*residual[i]-k[i]*residual[j])/pivot
            assert all(z+a*k2+b*tau2==field(0) for z,a,b in zip(residual,k,t))
            return cost_sq,best
    raise ArithmeticError('both second-shape columns are linearly dependent')


def embed_matrix(field,H,imag):
    return [[embed(field,v,imag) for v in H.row(i)] for i in range(H.rows)]


def cert_interval(poly, root, interval):
    cv=root.evalf(70)
    approx=s.sqrt(poly.eval(cv)).evalf(55)
    mult=10**6
    lo=s.floor(approx*mult)/mult; hi=lo+s.Rational(1,mult)
    l,r=interval
    assert lo>0
    for bound,sign in ((lo,1),(hi,-1)):
        difference=poly-bound**2
        assert difference.count_roots(l,r)==0 and s.sign(difference.eval((l+r)/2))==sign
    return lo,hi


def modular_check(m,factor,poly,H,W):
    from phase3_pressure import negative_certificate
    # Select a split prime, a simple root of the quartic factor, and two
    # distinct evaluations of sqrt(-1) so conjugation is actually tested.
    for prime in s.primerange(101,701):
        if prime%4!=1 or factor.LC()%prime==0:
            continue
        roots=[j for j in range(prime) if factor.eval(j)%prime==0 and factor.diff().eval(j)%prime]
        for cv in roots:
            num,den=poly.eval(cv).as_numer_denom()
            if den%prime==0:
                continue
            field=s.GF(prime); imag=field(s.sqrt_mod(-1,prime)); c=field(cv)
            try:
                plus=negative_certificate(m,field,c,imag); minus=negative_certificate(m,field,c,-imag)
            except (AssertionError,ZeroDivisionError):
                # Some split primes annul a chart denominator or determinant.
                continue
            hp=embed_matrix(field,H,imag); hm=embed_matrix(field,H,-imag)
            # Test dual-norm invertibility before selecting the witness.
            k,t,*_=plus; ell=[k[(i+1)%3]*t[(i+2)%3]-k[(i+2)%3]*t[(i+1)%3] for i in range(3)]
            k,t,*_=minus; ellbar=[k[(i+1)%3]*t[(i+2)%3]-k[(i+2)%3]*t[(i+1)%3] for i in range(3)]
            q=[sum((ell[i]*hp[i][j] for i in range(3)),field(0)) for j in range(4)]
            bq=[sum((ellbar[i]*hm[i][j] for i in range(3)),field(0)) for j in range(4)]
            winv=W.inv()
            if not sum((q[i]*embed(field,winv[i,j],imag)*bq[j] for i in range(4) for j in range(4)),field(0)):
                continue
            cost,best=minimize(field,plus,minus,hp,hm,W,imag)
            assert field(int(num))/field(int(den))==cost
            print(f'  F_{prime}: c={cv}, i={int(imag)}, C_F²={int(cost)}, b*={tuple(map(int,best))}; norm, stationarity and all three rows exact.')
            return
    raise ArithmeticError('no good split-prime witness found in the searched interval')


def run_mode(m,H,W,ratio_unit):
    from phase3_pressure import negative_polynomial,negative_certificate
    P=negative_polynomial(m)
    c=P.gens[0]
    print(f'm={m}, toroidal output +{2*m}. Polarization normalization F=1; comparison uses unit Euclidean axis coefficient.')
    intervals=[]
    for factor,power in P.factor_list()[1]:
        roots=factor.real_roots()
        if not roots:
            continue
        assert power==1
        field=MonogenicFiniteExtension(factor.set_domain(s.QQ_I))
        imag=field(s.I); cv=field.generator
        cols=negative_certificate(m,field,cv,imag)
        def bar(v):
            return field(v.as_expr().xreplace({s.I:-s.I}))
        bcols=tuple(tuple(map(bar,col)) for col in cols[:3])+(bar(cols[-1]),)
        cf_sq,_=minimize(field,cols,bcols,embed_matrix(field,H,imag),embed_matrix(field,H,-imag),W,imag)
        n=m*m
        A=-2*(84*cv+63*n+79)/field(21); B=2*(84*cv+43)/field(7)
        assert B
        g=A/(m*imag*B)
        # Forcing is quadratic in the first displacement, so unit Euclidean
        # norm introduces an entire factor 1+|G|², not its square root.
        size_sq=1+g*bar(g)
        unit_sq=cf_sq/(size_sq**2)
        # Check the numerator/denominator used in the all-mode bound against
        # the direct Hermitian minimizer at this exact algebraic root.
        cn,num,den=ratio_unit
        assert field(num.subs(cn,m*m))==unit_sq*field(den.subs(cn,m*m))
        assert field(den.subs(cn,m*m))
        fp=s.Poly(cf_sq.as_expr(),c,domain=s.QQ); up=s.Poly(unit_sq.as_expr(),c,domain=s.QQ)
        assert max(fp.degree(),up.degree())<factor.degree()
        for ((interval,_),root) in zip(factor.intervals(eps=s.Rational(1,10**36)),roots):
            frange=cert_interval(fp,root,interval)
            urange=cert_interval(up,root,interval)
            intervals.append((root,frange,urange))
            print(f'  c={root.evalf(13)}, C_F in ({float(frange[0]):.6f},{float(frange[1]):.6f}), C_unit in ({float(urange[0]):.6f},{float(urange[1]):.6f}), C_F/4 in ({float(frange[0]/4):.8f},{float(frange[1]/4):.8f})')
        modular_check(m,factor,fp,H,W)
    return sorted(intervals,key=lambda data:data[0].evalf())


def global_bound():
    """Exact all-mode lower bound, proved by eliminating the level C_unit=116."""
    from sympy.polys.rings import ring
    from phase2_ls import det3
    from phase3_pressure import C,N,negative_polynomial,_quartic,_t_numbers,generic_rows
    _,kcol,tcol,force=generic_rows()
    det=det3(kcol,tcol,force)
    ell=[kcol[(i+1)%3]*tcol[(i+2)%3]-kcol[(i+2)%3]*tcol[(i+1)%3] for i in range(3)]
    ring_cn,c,n=ring('c,n',s.QQ)
    P=_quartic(c,n)
    tnum,tden=_t_numbers(c,n)
    assert tden==42336*(7*n+4)
    def specialize(poly,power):
        # All three used components are real even polynomials in d=i*m.
        result=ring_cn.zero
        for (jd,jc,jt),coeff in poly.items():
            assert jd%2==0 and jt<=power
            result+=coeff*(-n)**(jd//2)*c**jc*tnum**jt*tden**(power-jt)
        return result.rem(P)
    # D=tden² det(K,T,F_poly); E1,E2 are tden times the two cofactors.
    D=specialize(det,2)
    E1,E2=(specialize(e,1) for e in ell[1:])
    dual=128*((324*n*n-27*n+1)*E1**2+2*(27*n-1)*E1*E2+(9*n+1)*E2**2)/9
    A=-2*(84*c+63*n+79)/21
    B=2*(84*c+43)/7
    # F_poly is quadratic in the section (K1,T1)=d²(B,-A); its squared
    # axis-displacement norm is n*(n*B²+A²)/(n-1)². This power differs
    # from the F=1 normalization. Positive denominators preserve the sign.
    num=(D**2*(n-1)**4).rem(P)
    den=(tden**2*n**2*(n*B**2+A**2)**2*dual).rem(P)
    remainder=(num-116**2*den).rem(P)
    content,remainder=remainder.primitive()
    assert content>0
    result=P.resultant(remainder)
    poly=s.Poly(result.as_expr(),N,domain=s.QQ).clear_denoms(convert=True)[1].primitive()[1]
    assert poly.degree()==102
    factors=poly.sqf_list()[1]
    assert sorted((f.degree(),j) for f,j in factors)==[(1,16),(1,24),(62,1)]
    for f,_ in factors:
        assert all(z>0 for z in f.monic().shift(9).all_coeffs())
    # R cannot vanish at a real resonance for n>=9. The only change in the
    # number of real roots of P occurs between n=36 and 49. Check each of
    # the two connected parameter intervals at one full set of real roots.
    delta=s.Poly(s.discriminant(P.as_expr(),C),N,domain=s.QQ)
    assert delta.count_roots(9,s.oo)==delta.count_roots(36,49)==1
    anch={}
    for m,expected in ((3,2),(7,4)):
        nval=m*m
        r=s.Poly(remainder.as_expr().subs(N,nval),C,domain=s.QQ)
        anchor=negative_polynomial(m)
        pts=anchor.intervals(eps=s.Rational(1,10**12))
        assert len(pts)==expected
        for (left,right),mult in pts:
            assert mult==1 and r.count_roots(left,right)==0 and r.eval((left+right)/2)>0
        anch[nval]=expected
    print('Global bound for single-mode tangents: U=Dbar²*(n-1)^4 - 116²*Tden²*n²*(n B²+A²)²*Edual.')
    print('Dbar=Tden² det(K,T,F_poly); Edual=Tden² ell[1:3]^T S ell[1:3]; F_poly uses (K1,T1)=d²(B,-A).')
    print('C_unit²=num/den, num=Dbar²(n-1)^4; den=Tden² n²(nB²+A²)² Edual. U has the sign of C_unit²-116².')
    print('res_c(P,U mod P): degree 102; squarefree factors and multiplicities:',[(f.degree(),j) for f,j in factors])
    print('Each monic factor is strictly coefficient-positive after shifting n=9+y. No level crossing for n>=9.')
    print('Exactly one quartic discriminant zero on n>=9, in (36,49); signed Sturm anchor counts:',anch)
    print('Every real resonance for integer m>=3 has C_F >= C_unit > 116.')
    return N,num.as_expr(),den.as_expr()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('modes',type=int,nargs='*',default=[2,3,4])
    args=parser.parse_args()
    if min(args.modes)<2:
        parser.error('nonrigid modes have m>=2')
    symbol,H,W=response()
    print('B2s=0, p2=-1/7, omega=I2=1/3. chi-RMS monomial Gram matrix 16W =',16*W)
    print('Order delta² r³ at fixed lower QS; K2,T2 free in mode 2m. q=ell^T H, ell=K x T, D=ell^T F.')
    print('Exact all-branch C_F=|D|/(q W^-1 q^*)^(1/2), b*=-D W^-1 q^*/(q W^-1 q^*).')
    print('H rows: 0 then',H[1:,:]); print('q W^-1 q^* = ell[1:3]^T S conj(ell[1:3]); S=(128/9)*[[324n²-27n+1,27n-1],[27n-1,9n+1]], n=m².')
    print('F=1 is the complex positive-frequency radial coefficient; C_unit=C_F/(1+|G/F|²). For real delta*cos(m phi), its positive 2m coefficient is C_F*delta²/4.')
    ratio_unit=global_bound()
    for m in args.modes:
        intervals=run_mode(m,H.subs(symbol,m),W,ratio_unit)
        if m==2:
            first,second=intervals
            assert first[1][1]<116<second[1][0] and second[2][1]<first[2][0]<116
            print('Across all resonant integer modes and branches on this slice, F=1 global minimum occurs at the smaller m=2 root; unit-axis global minimum occurs at the larger m=2 root.')


if __name__=='__main__':
    main()
