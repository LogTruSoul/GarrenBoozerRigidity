"""Finite-radius evaluation on the finite-pressure circular regression jet.

Use physical Euclidean metric and curl of the flux-contravariant field on the
truncated embedding. Its residual is a truncation diagnostic, even when all
the target near-axis coefficient equations vanish.
"""
import contextlib
import io
import math
import mpmath as mp
import sympy as s
from near_axis import expr,u,v
from check_cubic import pressure_circle


def evaluator():
    with contextlib.redirect_stdout(io.StringIO()):
        xyz,B,f=pressure_circle()
    X,Y,Z=map(expr,xyz)
    # Components in the oriented (normal, binormal, tangent) frame; the
    # physical position has cylindrical components ((1-X), Z, Y).
    E=s.Matrix.hstack(*(s.Matrix([X,Y,Z]).diff(q) for q in (u,v)),s.Matrix([Z,0,1-X]))
    E=s.Matrix(E)
    J=E[:,0].cross(E[:,1]).dot(E[:,2])
    # Bound the meridional chart (1-rho,Y), rho=sqrt((1-X)**2+Z**2),
    # on a convex square. A strict derivative bound relative to the identity
    # provides global injectivity there, also in the rotated physical torus.
    radius=s.Rational(1,16)
    def bound(polynomial):
        return sum(abs(a)*radius**(i+j) for (i,j),a in s.Poly(polynomial,u,v).terms())
    radial_lower=1-bound(X)
    assert radial_lower>0
    z=bound(Z)
    row1=(bound(X.diff(u)-1)+z**2*(1+bound(X.diff(u)-1))/(2*radial_lower**2)
          +bound(X.diff(v))+z*(bound(Z.diff(u))+bound(Z.diff(v)))/radial_lower)
    row2=bound(Y.diff(u))+bound(Y.diff(v)-1)
    lipschitz=max(row1,row2)
    jlower=1-bound(J-1)
    assert lipschitz<1 and jlower>0 and f.p2>0 and f.p4==0
    print("circle regression, |u|,|v|<=1/16: rigorous J lower bound "
          f"> {math.floor(1000*jlower)/1000:.3f}; derivative norm of meridional "
          f"chart minus identity < {math.ceil(1000*lipschitz)/1000:.3f}; "
          "embedded nested pressure tori, unique critical axis.")
    q=u*u+v*v
    w=f.omega+f.iota2*q
    flow=s.Matrix([-v*w,u*w,1])
    D=E*flow
    Bcontra=f.B0*flow/J
    cov=f.B0*(E.T*D)/J
    pressgrad=s.Matrix([2*u*(f.p2+2*f.p4*q),2*v*(f.p2+2*f.p4*q),0])
    # Axisymmetry makes every covariant scalar component phi-independent.
    jac=s.Matrix.hstack(cov.diff(u),cov.diff(v),s.zeros(3,1))
    force=(jac-jac.T)*Bcontra-pressgrad
    adj=s.Matrix.hstack(E[:,1].cross(E[:,2]),E[:,2].cross(E[:,0]),E[:,0].cross(E[:,1]))
    force_phys=adj*force/J
    dp_phys=adj*pressgrad/J
    assert s.simplify(s.diff(f.B0*flow[0],u)+s.diff(f.B0*flow[1],v))==0
    assert s.simplify(flow.dot(pressgrad))==0
    T3=expr(B)
    T2=expr({k:x for k,x in B.items() if sum(k)<=2})
    H=f.B0*f.length+(f.G2+f.omega*f.I2)*q+(f.G4+f.omega*f.I4+f.iota2*f.I2)*q*q
    metrics=[D.dot(D)-(H/target)**2 for target in (T2,T3)]
    radials=[J,*metrics,*force_phys,*dp_phys]
    return (s.lambdify((u,v),radials,"math",cse=True),s.lambdify((u,v),radials,"mpmath",cse=True))


def sampled(fn,r,M,fp):
    norm=lambda a: fp.sqrt(sum(x*x for x in a))
    Jmin=fp.inf
    maxima=[0]*4
    for j in range(M):
        angle=2*fp.pi*j/M
        J,A,C,*rest=fn(r*fp.cos(angle),r*fp.sin(angle))
        Jmin=min(Jmin,J)
        for i,val in enumerate((abs(A),abs(C),norm(rest[:3]),norm(rest[3:]))):
            maxima[i]=max(maxima[i],val)
    return Jmin,*maxima[:2],maxima[2]/maxima[3]


def run():
    normal,high=evaluator()
    mp.mp.dps=60
    print("circular pressure jet: div(B)=0, B.grad(p)=0 identically (flux form); mu0=1")
    print("sampled radius     min J      norm S(B<=2)     norm S(B<=3)     relative physical force")
    previous=None
    for n in (4,5,6,7,8):
        r=mp.mpf(2)**-n
        vals=sampled(high,r,64,mp)
        assert vals[0]>0
        print(f"{float(r):13.8f}   "+"  ".join(f"{float(x):.9e}" for x in vals))
        if previous:
            slopes=[mp.log(old/new,2) for old,new in zip(previous[1:],vals[1:])]
        previous=vals
    print("last doubling slopes (metric r2, metric r3, relative physical force):",
          " ".join(f"{float(x):.6f}" for x in slopes))
    assert 2.9<slopes[0]<3.1 and 3.9<slopes[1]<4.1
    # Grid and arithmetic checks at one finite radius.
    for M in (32,64,128):
        val=sampled(high,r,M,mp)
        vv=sampled(normal,float(r),M,math)
        maxdiff=max(abs(float(a)-b) for a,b in zip(val,vv))
        print(f"r=1/256 M={M}, rel.force={float(val[-1]):.9e}, max absolute fp64 vs 60-dps difference={maxdiff:.3e}")
        assert maxdiff<1e-10
    print("finite-radius relative force is computed from physical curl on the truncated map")


if __name__=="__main__":
    run()
