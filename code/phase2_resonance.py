"""Exact circular branches of the cubic Fourier compatibility symbol."""
import sympy as s
from phase2_linear import Jet, linearize
from phase2_operator import symbolic_program
from near_axis import phi


Q=s.Rational


def circular_block(d,bc,p,t,*,bs=0,lam=0,w=Q(1,3)):
    b20,sh,b30=s.symbols('base20 shear base30')
    params=dict(length=1,eta=1,omega=w,I2=w,p2=p,I4=0,p4=0,
                iota2=sh,b2_0=b20+bc,b2_1=2*bs,b2_2=b20-bc,b3_0=b30,
                b3_1=lam,b3_2=t,b3_3=0)
    defs,out=symbolic_program()
    def subst(expr):
        return expr.xreplace({z:params[z.name] for z in expr.free_symbols if z!=phi})
    known={s.Function(name)(phi):Jet(base,s.ImmutableMatrix(delta)) for name,base,delta in
           (('kappa',1,(1,0)),('tau',0,(0,-d)),('sigma',0,(0,2)))}
    for target,expr in defs:
        known[target]=linearize(subst(expr),known,d)
    jets=[linearize(subst(eq),known,d) for eq in out]
    assert jets[0].base==0 and jets[0].delta==s.zeros(2,1)
    mean,=s.solve(jets[1].base,b20)
    solved=s.solve([j.base.subs(b20,mean) for j in jets[2:]],(sh,b30),dict=True)
    assert len(solved)==1
    profiles={b20:mean,**solved[0]}
    assert all(s.factor(j.base.subs(profiles))==0 for j in jets)
    return {k:s.factor(v) for k,v in profiles.items()},s.Matrix([list(j.delta) for j in jets[1:]]).subs(profiles).applyfunc(s.factor)


def opening_slopes(A, da, db, c, t, tstar, P3):
    """Certified extremal directional slopes in the Euclidean (c,t) plane, m=3."""
    m=3
    B=(A.subs(t,tstar)*s.diag(1,-s.I)).applyfunc(s.expand)
    size=sum(z*z for z in B)  # ||B||_F², the squared nonzero singular value at a root
    J=s.Matrix([da,db]).jacobian((c,t)).subs(t,tstar)
    S=s.Matrix([[1,0],[0,1],[-B[2,0]/B[0,0],B[1,0]/B[0,0]]])
    # Cauchy--Binet and B00*D12=B10*D02-B20*D01 include the third minor.
    trace=s.factor(m*m*sum(q*q for q in S*J)/size)
    det=s.factor(m**4*J.det()**2*(1+S[2,0]**2+S[2,1]**2)/size**2)
    def certified_sign(expr, interval):
        # Sign(n/d)=sign(n*d) at any real point where d!=0. Root isolation
        # and reduction modulo P3 keep the sign proof entirely over QQ.
        n,den=s.cancel(expr).as_numer_denom()
        poly=s.Poly(s.rem(n*den,P3.as_expr(),c),c,domain=s.QQ)
        l,r=interval
        assert not poly.is_zero and poly.count_roots(l,r)==0
        return s.sign(poly.eval((l+r)/2))
    ranges=((('0.37679','0.37680'),('344.57252','344.57254')),
            (('0.27101','0.27103'),('485.53071','485.53074')))
    print('K=m² Jᵀ Sᵀ S J/||B||_F²; sigma_min(A)=sqrt(hᵀKh)+O(||h||²), h=(delta c, delta t)')
    for (interval,_),bounds in zip(P3.intervals(eps=Q(1,10**20)),ranges):
        for ends,expected in zip(bounds,((1,-1),(-1,1))):
            values=[Q(z)**2 for z in ends]
            signs=[certified_sign(z*z-trace*z+det,interval) for z in values]
            assert signs==list(expected)
        print('certified normalized principal opening slope intervals:',bounds,
              '; disk-obstruction rows versus cylindrical displacement: multiply both slopes by 8')


def decreasing_pressure_pair():
    """Separate m=2 exact rank-loss check with pressure falling away from the axis."""
    c,t=s.symbols('c t',real=True)
    profiles,A=circular_block(2*s.I,c,-Q(1,7),t)
    da,db=[s.cancel(A[[0,j],:].det()/(2*s.I)) for j in (1,2)]
    assert da.diff(t)!=0 and da.diff(t).is_Rational
    tstar=s.factor(-da.subs(t,0)/da.diff(t))
    p=s.Poly(s.together(db.subs(t,tstar)).as_numer_denom()[0],c,domain=s.QQ).primitive()[1]
    assert p.is_irreducible and p.count_roots(-s.oo,s.oo)==2
    first=A[0,:]
    assert s.gcd(s.Poly(first[0],c),s.Poly(first[1]/s.I,c)).degree()==0
    kernel=s.Matrix([first[1]/s.I,s.I*first[0]])
    for z in A.subs(t,tstar)*kernel:
        assert s.rem(z,p.as_expr(),c)==0
    print('Physical sign check: pressure decreases radially (p2=-1/7), m=2 and I2=1/3. Base:',profiles)
    print('Exactly two simple real linear resonances; irreducible P2 =',p.as_expr())
    print('T(c) =',s.expand(tstar),'; isolating intervals:',p.intervals(eps=Q(1,1000)))
    for z in s.polys.polytools.real_roots(p):
        cv=z.evalf(20)
        print('m=2 example c,t,G/F:',cv.evalf(12),s.N(tstar.subs(c,cv),12),s.N((kernel[1]/kernel[0]).subs(c,cv),12))


def classify():
    c,t,d,m,x=s.symbols('c t d m x',real=True)
    profiles,A=circular_block(d,c,Q(1,7),t)
    print('Normalized circular base: L=B0=eta=1; omega=I2=1/3; p2=1/7; I4=p4=0; B2s=b31=b33=0; B2c=c; b32=t')
    print('Solution of the constant Riccati, O2 and both O3 equations:',profiles)
    print('3 x 2 Fourier symbol before the common m²-1 factor:',A)
    reduced=[]
    for j in (1,2):
        det=A[[0,j],:].det().subs(d,s.I*m)
        q=s.cancel(det/(s.I*m)).expand().subs(m*m,x)
        assert not q.has(s.I,m)
        reduced.append(q)
    da,db=reduced
    # For x>=4, a unique real t solves the first cubic minor for any real c.
    assert s.factor(da.diff(t)+Q(96,7)*(7*x-4))==0
    tstar=s.factor(-da.subs(t,0)/da.diff(t))
    assert s.factor(da.subs(t,tstar))==0
    resultant=s.resultant(da,db,t)
    P=s.Poly(s.together(resultant).as_numer_denom()[0],c,x,domain=s.QQ).primitive()[1].as_expr()
    if s.expand(P).coeff(c,4)<0:
        P=-P
    assert s.expand(P).coeff(c,4)==448084224
    assert s.factor(db.subs(t,tstar)/P).free_symbols <= {x}
    assert s.factor(db.subs(t,tstar)/P)!=0
    # A0 cannot vanish at m>=2: its vertical entry could vanish only at c=29/84.
    assert s.simplify(A[0,1].subs(c,Q(29,84)))==0
    assert s.expand(A[0,0].subs({c:Q(29,84),d:s.I*m})-(Q(24,7)-6*m*m))==0
    print('rank=1 iff P(c,x)=0 and t=T(c,x), x=m² >= 4; rank=2 elsewhere')
    print('P =',s.collect(P,c));print('T =',tstar)
    # Exact Sturm counts at m=2,3,4, and a discriminant with constant positive
    # sign on the entire unbounded interval x>=16. Fixed nonzero leading term
    # prevents real roots escaping through infinity at a finite parameter value.
    for n,expected in ((2,0),(3,2),(4,4)):
        poly=s.Poly(P.subs(x,n*n),c,domain=s.QQ)
        assert poly.count_roots(-s.oo,s.oo)==expected and s.gcd(poly,poly.diff()).degree()==0
        print(f'm={n}: exactly {expected} real roots, all simple; isolating intervals:',poly.intervals(eps=Q(1,100)))
    disc=s.factor(s.discriminant(P,c));constant,factors=s.factor_list(disc)
    assert constant>0
    for factor,power in factors:
        coeffs=s.Poly(factor.subs(x,x+16),x).all_coeffs()
        assert all(v>0 for v in coeffs)
        print(f'discriminant factor (multiplicity {power}):',factor)
        print('coefficients after shifting x=16+y, descending:',coeffs)
    print('For every integer |m|>=4 there are four distinct real resonant pairs. m=3 gives two, m=2 none.')
    # Codimension two within this symmetry-preserving slice. At a simple zero
    # the (c,t) Jacobian of (Da/im, Db/im) is nonzero by the chain rule.
    slope=s.factor(db.subs(t,tstar)/P)
    print('Db/(im) on Da=0 =',slope,'*P; derivative of Da/(im) wrt t =',s.factor(da.diff(t)))
    assert s.factor(slope*(7*x-4)).is_Rational and s.factor(slope*(7*x-4))!=0
    P3=s.Poly(P.subs(x,9),c,domain=s.QQ)
    assert P3.is_irreducible
    difference=s.factor((P-P3.as_expr()).expand().coeff(c,3))
    assert difference==74680704*(x-9) or s.expand(difference-74680704*(x-9))==0
    print('m=3 polynomial irreducible over QQ. P(c,x)-P(c,9) cubic coefficient =',difference)
    print('At each m=3 resonant base no other integer |m|>=2 except 3 is resonant (divisibility by P(c,9)).')
    print('m=3 P =',P3.as_expr()); print('m=3 T =',s.expand(tstar.subs(x,9)))
    A3=A.subs({t:tstar.subs(x,9),d:3*s.I})
    # Kernel represented over QQ(i)[c]; divisibility verifies both real roots exactly.
    vector=s.Matrix([A3[0,1]/s.I,s.I*A3[0,0]])
    for value in A3*vector:
        assert s.rem(value,P3.as_expr(),c)==0
    print('m=3 polarization (F,G) =',list(vector),'up to a complex scale; all three row-products 0 modulo P')
    for root in s.polys.polytools.real_roots(P3):
        cv=root.evalf(20); approx={c:cv,t:tstar.subs({c:cv,x:9})};
        print('m=3 example c,t,G/F:',cv.evalf(12),s.N(approx[t],12),s.N((vector[1]/vector[0]).subs(c,cv),12))
    opening_slopes(A.subs(d,3*s.I),da.subs(x,9),db.subs(x,9),c,t,tstar.subs(x,9),P3)
    print('The test is linear in magnetic-axis displacement and at fixed cubic radial order; extension to nonlinear amplitude requires further solvability conditions.')


if __name__=='__main__':
    classify()
    decreasing_pressure_pair()
