"""Fourier derivative of the quadratic and cubic QS obstructions at a circular jet.

The only approximation is an analytic derivative at axis amplitude epsilon=0.
Ring geometry, quasi-symmetry coefficients and differentiation use exact rationals.
"""
from dataclasses import dataclass, replace
import sympy as s
from sympy.core.function import AppliedUndef
from sympy.polys.rings import ring
from derive_qs import build_qs
from near_axis import Profiles, phi, stage


@dataclass(frozen=True)
class Jet:
    base: s.Expr
    delta: s.ImmutableMatrix  # two independent complex polarizations, R and Z


def linearize(expression, known, d):
    """First differential around a constant base. d represents i*m."""
    expression = s.sympify(expression)
    atoms = sorted(expression.atoms(AppliedUndef, s.Derivative), key=s.default_sort_key)
    jets = []
    for atom in atoms:
        if isinstance(atom, s.Derivative):
            if any(variable != phi for variable in atom.variables):
                raise ValueError('all coefficient derivatives must use the Boozer angle')
            jets.append(Jet(0, d**len(atom.variables)*known[atom.expr].delta))
        else:
            jets.append(known[atom])
    unknowns = [s.Dummy() for _ in atoms]
    algebraic = expression.xreplace(dict(zip(atoms,unknowns)))
    base_point = {u:j.base for u,j in zip(unknowns,jets)}
    value = algebraic.xreplace(base_point)
    delta = s.zeros(next(iter(known.values())).delta.rows,1)
    for u,j in zip(unknowns,jets):
        delta += algebraic.diff(u).xreplace(base_point)*j.delta
    return Jet(s.factor(value), s.ImmutableMatrix([s.expand(x) for x in delta]))


def linearized_hierarchy(d):
    """Each column omits the common curvature/tilt factor m²-1."""
    Q = s.Rational
    k,tau,sigma=(s.Function(x)(phi) for x in ('curvature','torsion','sigma'))
    values = {k:Jet(1,s.ImmutableMatrix([1,0])),
              tau:Jet(0,s.ImmutableMatrix([0,-d])),
              sigma:Jet(0,s.ImmutableMatrix([0,2]))}
    def record(label, poly, order):
        out = {}
        for (i,j),expr in poly.items():
            sym=s.Function(f'{label}_{i}{j}')(phi)
            values[sym]=linearize(expr,values,d)
            out[i,j]=sym
        return out

    f=Profiles(1,k,tau,1,Q(1,3),iota2=-Q(71509,132300),I2=Q(1,3),p2=Q(1,7))
    b20,bs,bc=-Q(59,252),Q(1,5),Q(1,6)
    b3=(Q(224681,132300),0,0,0)
    hierarchy=build_qs(f,1,sigma,(b20+bc,2*bs,b20-bc),b3,record)
    riccati=linearize(hierarchy['riccati'],values,d)
    assert riccati.base == 0 and riccati.delta == s.zeros(2,1)
    jets=[linearize(x,values,d) for n in (2,3) for x in hierarchy[n]['obstruction']]
    assert all(j.base == 0 for j in jets)
    matrix = s.Matrix([list(j.delta) for j in jets])
    return matrix,hierarchy,values


def response(d):
    return linearized_hierarchy(d)[0]



def geometry_derivative():
    """Frenet variations of a cylindrical circle. Differentiation is in its rotating basis."""
    x=s.symbols('alpha', real=True)
    eps=s.symbols('epsilon')
    f,g=(s.Function(name)(x) for name in ('f','g'))
    def d_alpha(v):
        return v.diff(x) + s.Matrix([-v[1],v[0],0])
    position=s.Matrix([1+eps*f,0,eps*g])
    v1=d_alpha(position)
    v2=d_alpha(v1)
    v3=d_alpha(v2)
    cross=v1.cross(v2)
    speed2=v1.dot(v1)
    area2=cross.dot(cross)
    # At epsilon=0 speed=|v1 cross v2|=1 and torsion=0.
    dk=(area2.diff(eps)-3*speed2.diff(eps)).subs(eps,0)/2
    dt=cross.dot(v3).diff(eps).subs(eps,0)
    speed=speed2.diff(eps).subs(eps,0)/2
    assert s.expand(dk+f+f.diff(x,2)) == 0
    assert s.expand(dt-g.diff(x)-g.diff(x,3)) == 0
    assert speed == f


def physical_check(m,d,matrix,hierarchy,values,mode):
    """Substitute into the original metric, Jacobian and covariant one-form.

    Independent polynomial arithmetic over the Gaussian rationals. A and C
    are multiplied by B² to eliminate denominators. Since all lower jets of
    the covariant residual vanish, its leading curl is unchanged (B0=1).
    """
    R,u,v,e=ring('u,v,e',s.QQ_I)
    eps=R.from_expr(s.I*m)*e
    if mode == 'radial':
        amplitudes=s.Matrix([1,0]); n=2
    elif mode == 'vertical':
        amplitudes=s.Matrix([0,1]); n=2
    else:
        A=matrix.subs(d,s.I*m)
        amplitudes=s.Matrix([1,s.cancel(-A[0,0]/A[0,1])]); n=3
    amplitudes *= m**2-1
    predicted=(matrix.subs(d,s.I*m)*amplitudes).applyfunc(s.expand_complex)
    if n == 3:
        assert s.simplify(predicted[0]) == 0

    def polynomial(poly):
        total=R.zero
        for (i,j),expr in poly.items():
            if isinstance(expr,AppliedUndef) and expr in values:
                coeff=values[expr]
            else:
                coeff=linearize(expr,values,d)
            slope=coeff.delta.subs(d,s.I*m).dot(amplitudes)
            total+=(R.from_expr(coeff.base)+e*R.from_expr(slope))*u**i*v**j
        return total

    def poloidal_derivative(p):
        return u*p.diff(v)-v*p.diff(u)

    def phi_derivative(p):
        return eps*p.diff(e)

    def dot(a,b):
        return sum((x*y for x,y in zip(a,b)),R.zero)

    def cross(a,b):
        return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))

    def coefficients(p,degree,e_order):
        return [s.QQ_I.to_sympy(p.get((degree-j,j,e_order),s.QQ_I.zero)) for j in range(degree+1)]

    X,Y,Z=map(polynomial,hierarchy[n]['shape'])
    f=hierarchy['profiles']; k=polynomial({(0,0):f.kappa}); tau=polynomial({(0,0):f.tau})
    q=u*u+v*v
    w=R.from_expr(f.omega)+R.from_expr(f.iota2)*q
    H=R.one+R.from_expr(f.G2+f.omega*f.I2)*q
    B=polynomial(hierarchy['strength']); beta=polynomial(hierarchy['beta'])
    dp=(phi_derivative(X)-tau*Y+k*Z,phi_derivative(Y)+tau*X,R.one+phi_derivative(Z)-k*X)
    D=tuple(x+w*poloidal_derivative(y) for x,y in zip(dp,(X,Y,Z)))
    du=tuple(p.diff(u) for p in (X,Y,Z)); dv=tuple(p.diff(v) for p in (X,Y,Z))
    J=dot(dp,cross(du,dv))*B**2-H
    S=dot(D,D)*B**2-H**2
    A=dot(D,du)*B**2-H*(beta*u-R.from_expr(f.I2)*v)
    C=dot(D,dv)*B**2-H*(beta*v+R.from_expr(f.I2)*u)
    for p,order in [(J,n-1),(S,n),(A,n-1),(C,n-1)]:
        for j in range(order+1):
            for e_order in (0,1):
                assert coefficients(p,j,e_order)==[0]*(j+1), (m,mode,j,e_order)
    curl=C.diff(u)-A.diff(v)
    actual=coefficients(curl,n-1,1)
    expected=([predicted[0],0] if n==2 else [predicted[1],0,predicted[2]])
    assert all(s.simplify(a-b)==0 for a,b in zip(actual,expected)),(m,mode,actual,expected)
    return actual


def field_strength_response(d, hierarchy, known):
    """Azimuthally varying cubic |B| coefficients can absorb the v² obstruction.

    Derive their response directly from the disk one-form and verify it against
    the full stage at the base geometry. Unknown cubic Y along u³ cannot affect v².
    """
    u,v=s.symbols('u v', real=True)
    w=s.Rational(1,3)
    b=s.symbols('b0:4')
    X=sum(val*u**(3-j)*v**j for j,val in enumerate(b))
    Y=-s.integrate(X.diff(u),v)
    def along(f):
        return d*f+w*(u*f.diff(v)-v*f.diff(u))
    A=along(X)-w*v*X.diff(u)+w*u*Y.diff(u)
    C=along(Y)-w*v*X.diff(v)+w*u*Y.diff(v)
    curl=(C.diff(u)-A.diff(v)).expand()
    K20=curl.coeff(u,2); K11=curl.coeff(u,1).coeff(v,1); K02=curl.coeff(v,2)
    H=s.Matrix([K20+d*K11/(2*w),K02]).jacobian(b)
    expected=s.Matrix([[-6*w-3*d**2/w,-d,-2*w-d**2/w,-3*d],
                       [6*w,-d,2*w,-3*d]])
    assert (H-expected).applyfunc(s.expand) == s.zeros(2,4)
    base2=tuple({key:linearize(expr,known,d).base for key,expr in component.items()}
                for component in hierarchy[2]['shape'])
    added=[s.Function(f'field{j}')(phi) for j in range(4)]
    strength=dict(hierarchy['strength'])
    for j,symbol in enumerate(added):
        strength[3-j,j]+=symbol
    _,F=stage(3,base2,strength,hierarchy['beta'],replace(hierarchy['profiles'],kappa=1,tau=0))
    four={x:Jet(0,s.ImmutableMatrix(s.eye(4)[:,j])) for j,x in enumerate(added)}
    Oa=F[2,0]+F[1,1].diff(phi)/(2*w)
    independent=s.Matrix([list(linearize(row,four,d).delta) for row in (Oa,F[0,2])])
    assert (independent-H).applyfunc(s.expand) == s.zeros(2,4)
    # Normalized poloidal-circle L², monomials cos^(3-j) sin^j.
    # Even moments of the unit circle; odd powers integrate to zero.
    def moment(j):
        if j%2:
            return 0
        return s.factorial2(5-j)*s.factorial2(j-1)/s.factorial2(6)
    gram=s.Matrix(4,4,lambda i,j:moment(i+j))
    m=s.Symbol('m',real=True)
    Hm=H[1,:].subs(d,s.I*m)
    dual_norm_sq=s.factor((Hm*gram.inv()*Hm.conjugate().T)[0])
    assert s.simplify(dual_norm_sq-32*(m*m+s.Rational(4,9)))==0
    return H,gram,dual_norm_sq


def main():
    d=s.Symbol('d')
    m=s.Symbol('m', real=True)
    geometry_derivative()
    A,hierarchy,values=linearized_hierarchy(d)
    print('Geometry delta kappa=-(f+f_double_prime); delta tau=g_prime+g_triple_prime; delta speed=f')
    print('First-order Riccati residual and unperturbed O2,O3 base values: exactly zero')
    for i,name in enumerate(('O2','O3a','O3b')):
        print(name,'R =',s.factor(A[i,0]),' Z =',s.factor(A[i,1]))
    determinant=s.factor(A[[0,2],:].det())
    real_det=s.re(determinant.subs(d,s.I*m)).expand()
    positive=22226400*m**4+9437400*m**2+7636048
    assert s.expand(1157625*real_det+positive)==0
    row=A[0,:].subs(d,s.I*m)
    norm_sq=(row*row.conjugate().T)[0].expand(complex=True).simplify()
    assert s.expand(norm_sq-4*(11025*m**4-5169*m**2+8009)/1225)==0
    # For m>=2, 5169*m²>8009, hence ||row||<6*m²; Re(det)<0.
    assert 5169*4 > 8009 and s.Rational(22226400,1157625*6)==s.Rational(16,5)
    print('Re(det([O2,O3b])(i*m)) =',s.factor(real_det))
    print('||O2 row||² =',norm_sq)
    print('All integer m>=2, on ker(delta O2): |delta O3b| >= (16/5)*m²*(m²-1)*||(F,G)||')
    H,gram,dual_norm_sq=field_strength_response(d,hierarchy,values)
    print('non-QS cubic |B| response rows into (O3a,O3b):',H)
    print('unit-circle poloidal RMS Gram matrix times 16:',16*gram)
    print('dual poloidal norm² =',dual_norm_sq)
    print('required |delta B3_m|_poloidal_RMS / ||(F,G)|| >= (16/5)*m²*(m²-1)/sqrt(32*(m²+4/9))')
    for nfp in (2,3,4):
        for mode in ('radial','vertical'):
            physical_check(nfp,d,A,hierarchy,values,mode)
        actual=physical_check(nfp,d,A,hierarchy,values,'tangent')
        print(f'm={nfp}: physical J,S,lower A,C and raw curl match exactly for both input columns at r² and O2-admissible polarization at r³; O3b(F=1)={actual[2]}')


if __name__=='__main__':
    main()
