"""Exact tests of the disk-coordinate recursion and the two cubic obstructions."""
import sympy as s
from near_axis import (Profiles, U, V, add, scale, equations, stage, compatibility,
                       degree, disk_curl, phi, u, v, expr, partial, mul)


def coefficients(poly, n):
    return [poly.get((m-j,j),0) for m in range(n+1) for j in range(m+1)]


def check_zero(label, values):
    residuals = [s.factor(x) for x in values]
    bad = [x for x in residuals if x != 0]
    if bad:
        raise AssertionError(f"{label}: {bad[:2]}")
    print(f"{label}: {len(residuals)} coefficients; exact max residual = 0")


def circular_vacuum():
    # Exact vacuum B=B0*R0/R e_phi and flux-normalized Boozer disk chart.
    L, B0 = s.symbols("L B0", positive=True)
    f = Profiles(L, 1/L, 0, B0, 0)
    xyz = (U, add(V, {(1,1):-1/L}), {})
    B = {(i,0):B0/L**i for i in range(4)}
    eq = equations(xyz, B, {}, f)
    check_zero("axisymmetric toroidal vacuum |B| through cubic, J/S/covariant/MDE",
               [x for tag,row in eq.items() for x in coefficients(row,2 if tag=="M" else 3)])
    for n in (2,3):
        lower = tuple({k:x for k,x in p.items() if sum(k)<n} for p in xyz)
        generated, F = stage(n, lower, B, {}, f)
        difference = [add(expected,scale(found,-1)).get((n-j,j),0)
                      for expected,found in zip(xyz,generated) for j in range(n+1)]
        check_zero(f"vacuum reconstruction order {n}", difference+[F.get((n-1-j,j),0) for j in range(n)])


def check_jet_action():
    # Only first-order geometry can multiply the highest-order transverse shape
    # in this degree. Allow arbitrary a,b,c(phi), torsion and lower data here.
    a,b,c = (s.Function(x)(phi) for x in ("a","b","c"))
    h = s.Function("h")(phi)
    L,k,t,w = s.symbols("L k tau omega", nonzero=True)
    f = Profiles(L,k,t,1,w)
    X,Y = scale(U,a),add(scale(U,b),scale(V,c))
    for n in (2,3):
        changed = equations((X,add(Y,{(n,0):h}),{}), {(0,0):1}, {}, f)
        base = equations((X,Y,{}), {(0,0):1}, {}, f)
        delta = add(disk_curl(changed,n),scale(disk_curl(base,n),-1))
        response = {(n-1,0):n*(c*s.diff(h,phi)+(2*b*w-s.diff(c,phi))*h),
                    (n-2,1):-n*(n-1)*c*w*h}
        check_zero(f"order {n} homogeneous kernel action", add(delta,scale(response,-1)).values())
        # Independent extraction of pivot matrices from the primary equations:
        # Z from the degree n-1 radial part, X from S, Y from J.
        coeffs = s.symbols("g0:"+str(n+1))
        poly = {(n-j,j):z for j,z in enumerate(coeffs)}
        triangular_ranks=[]
        for index,tag,keys,variables in ((2,"radial",list(poly),coeffs),
                (0,"S",list(poly),coeffs),(1,"J",[(n-1-j,j) for j in range(n)],coeffs[1:])):
            updated=[X,Y,{}]
            updated[index] = add(updated[index],poly)
            high=equations(updated, {(0,0):1}, {}, f)
            if tag=="radial":
                row=add(mul(U,degree(high["A"],n-1)),mul(V,degree(high["C"],n-1)))
            else:
                row=high[tag]
            mat=s.Matrix([row.get(key,0) for key in keys]).jacobian(variables)
            expected=([n*L]*(n+1) if tag=="radial" else
                      [-2*L**2*k]*(n+1) if tag=="S" else [j*L*a for j in range(1,n+1)])
            if (mat-s.diag(*expected)).applyfunc(s.simplify)!=s.zeros(len(expected)):
                raise AssertionError(tag)
            triangular_ranks.append(mat.rank())
            print(f"order {n} {tag} coefficient rank = {triangular_ranks[-1]}, pivots = {expected}")
        block=s.Matrix([response[(n-1,0)],response[(n-2,1)]]).jacobian([s.diff(h,phi),h])
        determinant=s.factor(block.det())
        assert s.simplify(determinant+n**2*(n-1)*c**2*w)==0
        shapes=3*len(poly)
        curl_rows=len([(n-1-j,j) for j in range(n)])
        rows=sum(triangular_ranks)+curl_rows
        print(f"order {n} count: {rows} coefficient equations, {shapes} shape functions, surplus {rows-shapes}")
        print(f"order {n} closure jet minor det = {determinant}; independent compatibility functions = {n-1}")


def pressure_circle():
    """Match a separate trigonometric elimination, then test actual cubic forcing."""
    from obstruction import QSData, second_order_obstruction
    Q = s.Rational
    w, p2 = Q(1,3), Q(1,7)
    f = Profiles(1,1,0,1,w,I2=w,G2=-p2-w*w,p2=p2)
    b20, bs, bc = -Q(59,252), Q(1,5), Q(1,6)
    cs = s.symbols("b30:34")
    B = {(0,0):s.S.One,(1,0):s.S.One,(2,0):b20+bc,(1,1):2*bs,(0,2):b20-bc,
         **{(3-j,j):x for j,x in enumerate(cs)}}
    beta={(0,1):-4*p2/w}
    first=(U,V,{})
    second,F=stage(2,first,B,beta,f)
    h,obs=compatibility(2,F,first,f)
    check_zero("finite-pressure circle O2",obs)
    X,Y,Z=second
    second=(X,add(Y,{(2,0):h}),Z)
    independent=second_order_obstruction(QSData(phi,1,0,0,1,w,1,1,w,p2,b20,bs,bc))
    differences=[]
    for tag,comp in zip(("X","Y","Z"),second):
        m,ss,cc=independent[tag]
        delta=add(degree(comp,2),scale({(2,0):m+cc,(1,1):2*ss,(0,2):m-cc},-1))
        differences.extend(delta.get((2-j,j),0) for j in range(3))
    check_zero("independent Fourier vs disk geometry at order 2",differences)
    # MDE homogeneous radial mean of beta fixed to zero. Determine G4 and
    # the two quadrupole coefficients of beta by linear coefficient matching.
    shear = s.Symbol("iota2")
    f.iota2 = shear
    g4, bu, bv=s.symbols("G4 beta2c beta2s")
    f.G4=g4
    beta=add(beta,{(2,0):bu,(0,2):-bu,(1,1):2*bv})
    force=equations(second,B,beta,f)["M"]
    solved=s.solve(list(force.values()),(g4,bu,bv),dict=True)
    assert len(solved)==1
    f.G4=solved[0][g4]
    beta={k:x.subs(solved[0]) for k,x in beta.items()}
    third,F=stage(3,second,B,beta,f)
    h,obs=compatibility(3,F,first,f)
    obs=list(map(s.factor,obs))
    print(f"finite-pressure circle cubic test (monomials u^3,u²v,uv²,v³): O3 = {obs}")
    rank=s.Matrix(obs).jacobian(cs).rank()
    assert rank==1
    print(f"independent rank of O3 w.r.t. four prescribed B3 coefficients on test case = {rank}")
    # Test both branches, including data deliberately violating compatibility.
    bad=[x.subs(dict.fromkeys((*cs,shear),0)) for x in obs]
    assert any(x!=0 for x in bad)
    print(f"negative control, all B3 and iota2 set to zero: O3 = {bad}")
    variables=(*cs,shear)
    fullrank=s.Matrix(obs).jacobian(variables).rank()
    assert fullrank==2
    print(f"rank after including iota2 as a scalar = {fullrank}")
    chosen=s.linsolve(obs,variables)
    sol=dict(zip(variables,next(iter(chosen))))
    X,Y,Z=third
    yes=(X,add(Y,{(3,0):h}),Z)
    eq=equations(yes,B,beta,f)
    # Degree-3 disk one-form is closed; reconstruct longitudinal Z4 to make
    # both components vanish. This only requires first derivatives of Z4.
    radial=add({(i+1,j):x for (i,j),x in degree(eq["A"],3).items()},
               {(i,j+1):x for (i,j),x in degree(eq["C"],3).items()})
    Z4=scale(radial,-1/(4*f.length))
    yes=(yes[0],yes[1],add(yes[2],Z4))
    eq=equations(yes,B,beta,f)
    limits={"J":2,"S":3,"A":3,"C":3,"M":2}
    check_zero("finite-pressure reconstructed jets J<=2,S<=3,A/C<=3,MDE<=2",[
        s.sympify(x).subs(sol) for tag,p in eq.items() for x in coefficients(p,limits[tag])])
    print(f"admissible (b30,b31,b32,b33,iota2) on test axis: {tuple(sol.values())}")
    from derive_qs import build_qs
    # Fix remaining scalar freedoms to give one reproducible manufactured jet.
    values = {cs[1]:0,cs[2]:0,cs[3]:0}
    specialize = {k:value.subs(values) for k,value in sol.items()}
    f.iota2=specialize[shear]
    actual=build_qs(f,s.S.One,s.S.Zero, [b20+bc,2*bs,b20-bc],
                    [specialize[c] for c in cs])
    check_zero("end-to-end from axis, flux data and target strengths",
               [actual["riccati"],*actual[2]["obstruction"],*actual[3]["obstruction"]])
    return (tuple({k:s.sympify(x).subs(specialize) for k,x in p.items()} for p in yes),
            {k:s.sympify(x).subs(specialize) for k,x in B.items()}, actual["profiles"])


if __name__ == "__main__":
    circular_vacuum()
    check_jet_action()
    pressure_circle()
