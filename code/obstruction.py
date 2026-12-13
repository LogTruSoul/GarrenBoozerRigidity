"""Eliminate the fixed-axis second-order QS system (Landreman & Sengupta 2019).

Coefficients of the second harmonic use (constant, sine, cosine). The user
supplies a periodic first-order solution, handedness, and *constant* target
strength coefficients. No spectral truncation or fitting is used here.
"""
from dataclasses import dataclass
import sympy as sp


@dataclass(frozen=True)
class QSData:
    phi: sp.Symbol
    kappa: sp.Expr
    tau: sp.Expr
    sigma: sp.Expr
    eta: sp.Expr
    h: sp.Expr         # iota0 - N in the helical angle
    ell: sp.Expr       # constant dl/dphi > 0
    B0: sp.Expr
    I2: sp.Expr
    mu0p2: sp.Expr
    B20: sp.Expr
    B2s: sp.Expr
    B2c: sp.Expr
    sG: int = 1
    spsi: int = 1

    def __post_init__(self):
        if self.sG not in (-1, 1) or self.spsi not in (-1, 1):
            raise ValueError('sG and spsi must be +1 or -1')
        for name in ('kappa', 'tau', 'sigma', 'eta', 'h', 'ell', 'B0', 'I2',
                     'mu0p2', 'B20', 'B2s', 'B2c'):
            value = sp.sympify(getattr(self, name))
            object.__setattr__(self, name, value)
            if name not in ('kappa', 'tau', 'sigma') and value.has(self.phi):
                raise ValueError(f'{name} must be independent of the Boozer angle')
        if any(x.is_zero is True for x in (self.eta, self.kappa, self.h)):
            raise ValueError('Require nonvanishing kappa, eta and h = iota0 - N')
        if self.h.is_integer is True:
            raise ValueError('Periodic homogeneous beta1 harmonics require a separate resonant branch')
        if any(x.is_positive is False for x in (self.ell, self.B0)):
            raise ValueError('Require positive dl/dphi and B0')


def transport(v, phi, h):
    """Fourier coefficients of (d_phi + h d_chi) v at m=0,2."""
    return v.diff(phi) + sp.Matrix([0, -2*h*v[2], 2*h*v[1]])


def bracket(v, z):
    """Jacobian of two homogeneous quadratic polynomials, divided by 4r²."""
    v0, vs, vc = v
    z0, zs, zc = z
    return sp.Matrix([vc*zs - vs*zc, vc*z0 - v0*zc, v0*zs - vs*z0])


def lower_order_inputs(data):
    """Triangular A27--A40, after substituting constant target B20, B2s, B2c."""
    t, k, L, h = data.phi, data.kappa, data.ell, data.h
    a = data.eta/k
    b = data.sG*data.spsi/a
    c = b*data.sigma
    G = data.sG * data.B0 * L
    Bbar = data.spsi * data.B0
    T = data.tau*L
    D = a*a + b*b + c*c
    V = sp.Matrix([D, 2*b*c, a*a + c*c - b*b])
    Z = -transport(V,t,h)/(8*L)
    qs, qc = -h*a-b*T, a.diff(t)-c*T
    rs, rc = b.diff(t)-h*c, c.diff(t)+h*b+a*T
    G2_plus_iotaI2 = -data.mu0p2 * G/data.B0**2
    H0 = 3*L**2*data.eta**2/4 + G*G2_plus_iotaI2/data.B0**2
    Hc = 3*L**2*data.eta**2/4
    H = sp.Matrix([
        H0 - ((a*k*L)**2 + qc**2 + qs**2 + rc**2 + rs**2)/4,
        -(qc*qs + rc*rs)/2,
        Hc - ((a*k*L)**2 + qc**2 - qs**2 + rc**2 - rs**2)/4])
    B2 = sp.Matrix([data.B20, data.B2s, data.B2c])
    X = (transport(Z,t,h) + (G**2*B2/data.B0**3-H)/L)/(k*L)
    beta1s = -4*data.spsi*data.mu0p2*G*data.eta/(h*data.B0**3)
    sigma_residual = (data.sigma.diff(t) + h*(1+data.sigma**2+a**4)
                      - 2*(data.I2/Bbar-data.tau)*G*a**2/Bbar)
    return a,b,c,X,Z,G,Bbar,beta1s,sigma_residual


def closure_rows(t, h, k, L, T, J, gamma, beta1s, a, b, c, X, Z, y):
    """A32--A33 then the m=1 projection of A18 (A41--A48).

    a=X1c, b=Y1s, c=Y1c, J=L*I2/Bbar, gamma=4G0/Bbar.
    y is free Y20 before the final elimination. sG*Bbar/B0=a*b.
    """
    x0, xs, xc = X
    Y = sp.Matrix([y,
        -a*b*k/2 + (c*xs-b*(xc+x0))/a,
        y + (b*xs+c*(xc-x0))/a])
    fX = (transport(X,t,h) + (2*J-T)*Y + k*L*Z - gamma*bracket(Y,Z)
          - J*k*a/2*sp.Matrix([c,b,c])
          + L*beta1s/2*sp.Matrix([c,-b,-c]))
    fY = (transport(Y,t,h) + (T-2*J)*X + gamma*bracket(X,Z)
          + J*k*a**2/2*sp.Matrix([1,0,1])
          + L*beta1s*a/2*sp.Matrix([-1,0,1]))
    E1 = a*fX[1] - b*fY[0] + c*fY[1] - b*fY[2]
    E2 = a*(fX[2]-fX[0]) - c*fY[0] + b*fY[1] + c*fY[2]
    return sp.Matrix([E1, E2]), Y


def second_order_obstruction(data):
    """Return explicit O2(phi) and reconstructed shapes for the prescribed B2.

    Conditional on the periodic sigma equation, smooth periodic input, kappa>0
    and the non-resonant branch. No periodic ODE solve remains at this order.
    """
    a,b,c,X,Z,G,Bbar,beta1s,sigma_residual = lower_order_inputs(data)
    t, h, L, k = data.phi, data.h, data.ell, data.kappa
    T, J, gamma = data.tau*L, L*data.I2/Bbar, 4*G/Bbar
    rows_at_zero,_ = closure_rows(t,h,k,L,T,J,gamma,beta1s,a,b,c,X,Z,sp.S.Zero)
    F1,F2 = rows_at_zero
    y = F2/(2*b*h)
    C = -a*gamma*(Z[0]-Z[2])-2*h*c
    obstruction = F1 + C*y - 2*b*y.diff(t)
    _, Y = closure_rows(t,h,k,L,T,J,gamma,beta1s,a,b,c,X,Z,y)
    return {'sigma_residual':sigma_residual, 'O2':obstruction,
            'X':X,'Y':Y,'Z':Z,'F1':F1,'F2':F2,'C':C}


def check_against_disk(case, expected):
    """Compute covariant closure directly in a different basis at phi=0."""
    import near_axis as disk
    if (case.sG,case.spsi) != (1,1) or case.phi != disk.phi:
        raise ValueError('the disk comparison uses its positive-sign conventions')

    def quadratic(v):
        return {(2,0):v[0]+v[2], (1,1):2*v[1], (0,2):v[0]-v[2]}

    o = second_order_obstruction(case)
    a,b,c,_,_,G,_,beta,_ = lower_order_inputs(case)
    xyz = (disk.add(disk.scale(disk.U,a),quadratic(o['X'])),
           disk.add(disk.scale(disk.U,c),disk.scale(disk.V,b),quadratic(o['Y'])),
           quadratic(o['Z']))
    strength = disk.add(disk.scale(disk.one,case.B0), disk.scale(disk.U,case.B0*case.eta),
                        quadratic((case.B20,case.B2s,case.B2c)))
    f = disk.Profiles(case.ell,case.kappa,case.tau,case.B0,case.h,I2=case.I2,
                      G2=-case.h*case.I2-case.mu0p2*G/case.B0**2,p2=case.mu0p2)
    eq = disk.equations(xyz,strength,disk.scale(disk.V,beta),f)
    point = {case.phi:0}
    assert o['sigma_residual'].subs(point) == 0
    for row, n in [('J',1),('S',2),('M',1)]:
        assert all(sp.simplify(v.subs(point)) == 0 for v in disk.degree(eq[row],n).values())
    curl = disk.disk_curl(eq,2)
    components = [sp.simplify(sp.sympify(curl.get(key,0)).subs(point)) for key in [(1,0),(0,1)]]
    value = sp.simplify(o['O2'].subs(point))
    assert value == expected and components == [-2*value,0]
    return value, components


def audit():
    t = sp.Symbol('phi', real=True)
    fn = lambda name: sp.Function(name)(t)
    a,b,c = map(fn, ('a','b','c'))
    X = sp.Matrix(list(map(fn,('x','xs','xc'))))
    Z = sp.Matrix(list(map(fn,('z','zs','zc'))))
    y = fn('y')
    h,k,L,T,J,gamma,beta1s = sp.symbols('h k L T J gamma beta1s', nonzero=True)
    args = (t,h,k,L,T,J,gamma,beta1s,a,b,c,X,Z)
    rows,Y = closure_rows(*args,y)
    ys,yc = sp.symbols('ys yc')
    area = sp.Matrix([-a*yc+a*y+b*X[1]+c*(X[2]-X[0]),
                      a*ys+b*(X[2]+X[0])-c*X[1]+a**2*b*k/2])
    assert area.subs({ys:Y[1],yc:Y[2]}).applyfunc(sp.expand) == sp.zeros(2,1)
    area_det = area.jacobian([ys,yc]).det()
    # Each derivative of already reconstructed Z is a lower pivot at the X step.
    zjet = sp.Matrix(sp.symbols('z0j zsj zcj'))
    xjet = sp.Matrix(sp.symbols('x0j xsj xcj'))
    zsource = sp.Matrix(sp.symbols('v0p vsp vcp'))
    xsource = sp.Matrix(sp.symbols('h0 hs hc'))
    rank_Z = (8*L*zjet + zsource).jacobian(zjet).rank()
    rank_X = (k*L**2*xjet + xsource).jacobian(xjet).rank()
    shape_count = len(zjet) + len(xjet) + len(Y)
    row_count = rank_Z + rank_X + area.jacobian([ys,yc]).rank() + len(rows)
    assert (shape_count,row_count) == (9,10)
    # Expanded jet-space rank only, not a Fredholm/invertibility claim.
    M = rows.jacobian([X[0].diff(t),y.diff(t)]).applyfunc(sp.factor)
    assert (M-sp.Matrix([[0,-2*b],[-(a**2+b**2+c**2)/a,0]])).applyfunc(sp.cancel) == sp.zeros(2)
    det = sp.factor(M.det())
    C = -a*gamma*(Z[0]-Z[2])-2*h*c
    F,_ = closure_rows(*args,sp.S.Zero)
    difference = rows - F - sp.Matrix([C*y-2*b*y.diff(t),-2*b*h*y])
    assert difference.applyfunc(sp.expand) == sp.zeros(2,1)
    print(f'r2 independent pivots: 3 Z + 3 X + {area.jacobian([ys,yc]).rank()} Y harmonics; det(A32,A33;Y2s,Y2c) = {area_det}')
    print(f'r2 relaxed derivative block (X20_prime,Y20_prime): det = {det}')
    print(f'r2 fixed B20: {shape_count} shape functions, {row_count} scalar coefficient equations (8 triangular + 2 closure); surplus {row_count-shape_count} function')
    print('r2 elimination identity: E1=F1+C*y-2*b*y_prime; E2=F2-2*b*h*y; exact residuals = [0, 0]')
    print('O2(phi) = F1 + C F2/(2 b h) - 2 b d_phi[F2/(2 b h)]')
    # Unit circle: a=b=1,c=0; the sigma equation gives I2/Bbar=h.
    # Allow pressure and nonzero sine/cosine targets to exercise signed terms.
    case = QSData(t,1,0,0,1,sp.Rational(1,3),1,1,sp.Rational(1,3),
                  sp.Rational(1,7),sp.Symbol('B20'),sp.Rational(1,5),sp.Rational(1,6))
    answer = second_order_obstruction(case)
    assert answer['sigma_residual'] == 0
    # The B20 mean is itself a scalar solvability parameter for this axis.
    b20solutions = sp.solve(answer['O2'], case.B20)
    assert len(b20solutions) == 1
    right_B20 = b20solutions[0]
    assert answer['O2'].subs(case.B20, right_B20) == 0
    a,b,c,X,Z,G,Bbar,bet,_ = lower_order_inputs(case)
    E,_ = closure_rows(t,case.h,case.kappa,case.ell,case.tau*case.ell,
                       case.ell*case.I2/Bbar,4*G/Bbar,bet,a,b,c,X,Z,answer['Y'][0])
    assert E.subs(case.B20,right_B20) == sp.zeros(2,1)
    wrong = sp.factor(answer['O2'].subs(case.B20,right_B20+1))
    assert wrong != 0
    print(f'unit circle, finite p2 & current: target B20 = {right_B20}; Riccati = 0; both closure residuals = [0, 0]')
    print(f'unit circle negative control, B20 increased by 1: O2 = {wrong}')
    from dataclasses import replace
    import near_axis as disk
    good = replace(case,phi=disk.phi,B20=right_B20)
    print(f'disk vs Fourier, circle direct curl [u,v]: {check_against_disk(good,0)[1]}')
    # Manufactured local first-order data; closure of the space curve is not assumed.
    sigma = sp.sin(disk.phi)
    tau = case.I2-(sigma.diff(disk.phi)+case.h*(2+sigma**2))/2
    probe = replace(good,sigma=sigma,tau=tau)
    value,components = check_against_disk(probe,-sp.Rational(18,7))
    print(f'disk vs Fourier, nonconstant local data at phi=0: O2={value}, direct curl [u,v]={components}')


if __name__ == '__main__':
    audit()
