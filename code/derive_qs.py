"""Symbolic QS hierarchy and export in straight-line form (no angular grid).

build_qs takes the axial kappa,tau, an already computed sigma(phi), the
constant QS field strength coefficients, and flux profiles. It returns the
Riccati residual and O2/O3; O3 is conditional on both earlier residuals
vanishing. Use name_coefficients to avoid duplicating long derivatives.
"""
from dataclasses import replace
import sympy as s
from near_axis import (phi, U, V, q, add, scale, degree, equations, disk_curl,
                       stage, compatibility, Profiles)


def qs_pressure(strength, f):
    """Solve the isotropic MDE through degree 2; zero flux-mean beta gauge."""
    if any(s.sympify(x).has(phi) for x in strength.values()):
        raise ValueError("QS strength coefficients must be constant at fixed chi")
    if f.omega.is_zero or any((m*f.omega).is_integer is True for m in (1,2)):
        raise ValueError("resonance: the selected nonresonant periodic MDE inverse does not apply")
    # G2 and G4 absorb the mean forcing; excited angular modes are invertible.
    f=replace(f,G2=-f.omega*f.I2-f.N*f.I2-f.p2*f.length/f.B0)
    g4, b1u,b1v,b2c,b2s=s.symbols("_G4 _b1u _b1v _b2c _b2s")
    f=replace(f,G4=g4)
    trial={(1,0):b1u,(0,1):b1v,(2,0):b2c,(0,2):-b2c,(1,1):2*b2s}
    eq=equations(({}, {}, {}),strength,trial,f)["M"]
    keys=[(1,0),(0,1),(2,0),(1,1),(0,2)]
    solution=s.linsolve([eq.get(key,0) for key in keys],(g4,b1u,b1v,b2c,b2s))
    answer,=solution
    gval,cu,cv,cs,ss=map(s.factor,answer)
    beta={(1,0):cu,(0,1):cv,(2,0):cs,(0,2):-cs,(1,1):2*ss}
    return replace(f,G4=gval),beta


def build_qs(f, eta, sigma, targets2, targets3, name_coefficients=None, *, angle=phi, axis_parameters=()):
    """targets2/3 are monomials ordered by increasing power of v.

    Expressions in the result use the exported phi. Supply angle=t to read
    functions of another symbol t. Declare any free scalar parameters used
    in the axis alone in axis_parameters to distinguish them from an
    accidentally unrecognized toroidal angle.
    """
    if not isinstance(angle, s.Symbol):
        raise ValueError("angle must be a SymPy symbol")
    rewrite=lambda x:s.sympify(x).xreplace({angle:phi})
    f=Profiles(**{k:rewrite(x) for k,x in vars(f).items()})
    eta,sigma=map(rewrite,(eta,sigma))
    targets2,targets3=tuple(map(rewrite,targets2)),tuple(map(rewrite,targets3))
    known_scalars=set(axis_parameters)
    for x in (eta,f.B0,f.N,f.length,f.I2,f.I4,f.omega,f.iota2,f.p2,f.p4,*targets2,*targets3):
        known_scalars.update(x.free_symbols)
    undeclared=set().union(*(x.free_symbols for x in (f.kappa,f.tau,sigma)))-known_scalars-{phi}
    if undeclared:
        raise ValueError(f"unrecognized angle or undeclared axis_parameters: {undeclared}")
    if f.N.is_integer is False or any(x.is_positive is False for x in (f.B0, f.length, f.kappa)):
        raise ValueError("need integer helicity N and positive B0, length, curvature")
    if len(targets2)!=3 or len(targets3)!=4:
        raise ValueError("need 3 quadratic and 4 cubic QS coefficients")
    if any(s.sympify(x).has(phi) for x in (eta,f.length,f.B0,f.omega,f.N,
            f.iota2,f.I2,f.I4,f.p2,f.p4)):
        raise ValueError("eta, axis speed, on-axis B and flux profiles must be constants")
    if any(s.sympify(x).is_zero is True for x in (eta,f.B0,f.length,f.kappa)):
        raise ValueError("singular Frenet or flux normalization")
    a=eta/f.kappa
    first=(scale(U,a),add(scale(U,sigma/a),scale(V,1/a)),{})
    strength={(0,0):f.B0,(1,0):f.B0*eta}
    for n,vals in ((2,targets2),(3,targets3)):
        strength.update({(n-j,j):value for j,value in enumerate(vals)})
    f,beta=qs_pressure(strength,f)
    riccati=(s.diff(sigma,phi)+f.omega*(1+sigma**2+a**4)
             -2*f.length*a**2*(f.I2/f.B0-f.tau))
    derived=s.factor(a**2*disk_curl(equations(first,strength,beta,f),1).get((0,0),s.S.Zero))
    if s.simplify(derived-riccati)!=0:
        raise ArithmeticError("first-order disk curl fails the published Riccati identity")
    active=first
    out={"riccati":riccati, "profiles":f, "beta":beta, "strength":strength}
    for n in (2,3):
        (X,Y,Z),F=stage(n,active,strength,beta,f,name_coefficients=name_coefficients)
        if name_coefficients:
            F=name_coefficients(f"F{n}",F,n-1)
        h,obs=compatibility(n,F,first,f)
        term={(n,0):h}
        if name_coefficients:
            term=name_coefficients("h",term,n)
        active=(X,add(Y,term),Z)
        out[n]={"shape":active,"forcing":F,"h":h,"obstruction":obs}
    return out


def emit():
    L,B0,eta=s.symbols("L B0",positive=True) + (s.Symbol("eta",nonzero=True),)
    w,N,sh,i2,i4,p2,p4=s.symbols("omega N iota2 I2 I4 p2 p4")
    k,t,sig=(s.Function(name)(phi) for name in ("k","tau","sigma"))
    f=Profiles(L,k,t,B0,w,N=N,iota2=sh,I2=i2,I4=i4,p2=p2,p4=p4)
    print("# Positive conventions; u=r*cos(chi), v=r*sin(chi); indices give powers (u,v).")
    print("# d/dphi is total on the definitions above it. All omitted coefficients vanish.")
    print("# B[1,0] = B0*eta; B2 and B3 suffix j gives the power of v.")
    definitions=[]
    def record(label,poly,order):
        out={}
        for (i,j),value in sorted(poly.items(),reverse=True):
            if value == 0:
                continue
            target=s.Function(f"{label}_{i}{j}")(phi)
            definitions.append((target,value))
            out[i,j]=target
        return out

    answer=build_qs(f,eta,sig,s.symbols("B2_0:3"),s.symbols("B3_0:4"),record)
    print("G2 =",answer["profiles"].G2)
    print("G4 =",answer["profiles"].G4)
    for key,value in sorted(answer["beta"].items()):
        print("beta",key,"=",value)
    print("Riccati =",answer["riccati"])
    for target,value in definitions:
        print(target,"=",value)
    for n in (2,3):
        for j,eq in enumerate(answer[n]["obstruction"]):
            print(f"O{n}[{j}] =",eq)
    print("# O3 is tested on Riccati=0 and O2=0 with periodic lower data.")


if __name__ == "__main__":
    emit()
