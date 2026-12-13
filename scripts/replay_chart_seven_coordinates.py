"""Replay exact coordinates of the two factors of the seven-dimensional witness modulo 73."""

import inspect
from pathlib import Path
import sys

project = Path(__file__).resolve().parents[1]
sys.stdout.reconfigure(encoding="utf-8")
import sympy as sp
from sympy.polys.fields import field

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'code'))
import verify_cmp_certificates as checker
scope = vars(checker)

prime = 73
row = sys.argv[1] if len(sys.argv) > 1 else "1"
F, d = field("d", sp.GF(prime))
params = (F(4) / 5, F(2) / 7, F(-1) / 9, F(3), F(5), F(1), F(2), F(1), F(3), F(2))
evaluate, columns, curvature, torsion = scope["t3_response"](*params[:5], d, *params[5:])
if row == "Qtargets":
    def scalar(symbol):
        if not symbol:
            return 0
        numer, pole = scope["t3_laurent"](symbol, prime)
        assert pole == 0 and numer.degree() == 0
        return int(numer.nth(0)) % prime

    aa, ww, pp, cc, tt, i4, p4, sine, odd1, odd3 = params
    ii = ww*(1+aa**4)/(2*aa**2)
    data = inspect.getclosurevars(evaluate).nonlocals
    ae, w, pressure, c, t, I4, s, j, l, I2, mean, cubic_u, shear = map(scalar, (
        aa, ww, pp, cc, tt, i4, sine, odd1, odd3, ii, data["mean"], data["b30"], data["shear"],
    ))
    u, v = sp.symbols("u v")
    r = u**2+v**2
    b1 = ae*u
    b2 = (mean+c)*u**2+2*s*u*v+(mean-c)*v**2
    b3 = cubic_u*u**3+j*u**2*v+t*u*v**2+l*v**3
    H = 1-pressure*r
    T = H*(1-2*b1+3*b1**2-2*b2-4*b1**3+6*b1*b2-2*b3)
    inv_w = pow(w, -1, prime)
    beta = inv_w*(-4*ae*pressure*v+2*pressure*s*(u**2-v**2)+pressure*(3*ae**2-4*c)*u*v)
    current = I2+I4*r
    for name, value in (("pitch", w+shear*r), ("metric", H*T), ("jacobian", T),
                        ("covU", T*(beta*u-current*v)), ("covV", T*(beta*v+current*u))):
        p = sp.Poly(value, u, v, modulus=prime)
        print(name, [[int(p.coeff_monomial(u**(n-i)*v**i)) % prime for i in range(n+1)] for n in range(4)])
elif row in {"Q", "Qtrace", "Qtrace4"}:
    k, t = d**2*torsion[0], -d**2*curvature[0]
    doubled_curvature, doubled_torsion = columns(2*d)
    captured = {}

    def collect(frame, event, _):
        if event == "return" and frame.f_code == scope["qs_kernel"].__code__:
            captured.update(frame.f_locals)
        return collect

    sys.settrace(collect if row.startswith("Qtrace") else None)
    try:
        quadratic_rows = [jet.c for jet in evaluate(d,k,t)]
    finally:
        sys.settrace(None)
    determinant = scope["det3"](doubled_curvature, doubled_torsion, quadratic_rows)
    symbols = ("k", "t", "doubled curvature", "doubled torsion", "quadratic", "Q")
    blocks = ([k], [t], doubled_curvature, doubled_torsion, quadratic_rows, [determinant])
    x = sp.Symbol("d")
    tails = {"Qtrace": ([25,7,49],), "Qtrace4": ([58,6,3,15],)}.get(
        row, ([25,7,49], [58,6,3,15], [63,45,39,18,64,15,64]),
    )
    for tail in tails:
        n = len(tail)
        p = sp.Poly(x**n+sum(v*x**j for j,v in enumerate(tail)), x, modulus=prime)
        root_inv = sp.Poly(x, x, modulus=prime).invert(p)

        def coords(symbol):
            if not symbol:
                return [0]*n
            numer, pole = scope["t3_laurent"](symbol, prime)
            residue = (numer*(root_inv**pole)).rem(p)
            return [int(residue.nth(j)) % prime for j in range(n)]

        for name, block in zip(symbols, blocks, strict=True):
            print(n, name, [coords(symbol) for symbol in block])
        for name, jet in captured.items():
            if (name.startswith(("Z_", "X_", "Ypart_", "h_", "F2_", "F3_")) or name == "sigma") and isinstance(jet, scope["Jet"]):
                print(name, [coords(z) for z in (jet.a, jet.b, jet.c)])
else:
    i = int(row)
    for label, symbol in (("curvature", curvature[i]), ("torsion", torsion[i]),
                          ("minor", torsion[0]*curvature[i]-curvature[0]*torsion[i])):
        cleared, pole = scope["t3_laurent"](d*symbol, prime)
        assert pole == 0
        values = [int(cleared.eval(j)) % prime for j in range(1, 9)]
        coeffs = [int(cleared.nth(j)) % prime for j in range(cleared.degree()+1)]
        print(label, "ascending coefficients", coeffs, "frequencies 1–8", values)
