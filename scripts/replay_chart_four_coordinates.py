"""Replay the scalar finite-field coordinates of the symmetric pressure-slice witness."""

import inspect
import json
from fractions import Fraction
from pathlib import Path
import sys
import types

project = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(project / 'scripts'))
sys.path.insert(0, str(project / "code"))
if sys.platform == 'win32':
    # These computations do not call the manuscript's RSS reporter.
    sys.modules.setdefault('resource', types.ModuleType('resource'))

from generate_pressure_obstruction import Jet, invert_polynomial_jet
from sympy import GF, Poly, symbols
from sympy.polys.fields import field
from verify_cmp_certificates import det3, t3_laurent, t3_response


def evaluate_laurent(value, frequency, prime):
    numerator, pole = t3_laurent(value, prime)
    return int(numerator.eval(frequency)) * pow(frequency, -pole, prime) % prime


def recurrence_trace(prime, settings, project_frequency, *, raw_cubic=False):
    ring, d = field('d', GF(prime))
    parameters = tuple(ring(Fraction(x).numerator)/Fraction(x).denominator for x in settings)
    a, w, pressure, cosine, cubic, i4, p4, sine, odd1, odd3 = parameters
    original_inverse = Jet.inverse
    original_trace = sys.gettrace()
    Jet.inverse = lambda j: invert_polynomial_jet(j) if hasattr(j.a, 'ring') else original_inverse(j)
    captured = {}

    def collect(frame, event, _):
        if event == 'return' and frame.f_code.co_name == 'qs_kernel':
            captured.update(frame.f_locals)
        return collect

    try:
        response, columns, curvature, torsion = t3_response(*parameters[:5], d, *parameters[5:])
        k, t = d**2*torsion[0], -d**2*curvature[0]
        sys.settrace(collect)
        force = [jet.c for jet in response(d, k, t)]
        sys.settrace(original_trace)
        doubled_k, doubled_t = columns(2*d)
        determinant = det3(doubled_k, doubled_t, force)
    finally:
        sys.settrace(original_trace)
        Jet.inverse = original_inverse

    def value(p):
        return project_frequency(p)

    def values(entries):
        return list(map(value, entries))

    result = {'first': values([curvature[0], torsion[0]]), 'amplitude': values([k,t]),
              'doubled_k': values(doubled_k), 'doubled_t': values(doubled_t),
              'force': values(force), 'Q': value(determinant)}
    result['stages'] = {
        name: values([jet.a, jet.b, jet.c]) for name, jet in captured.items()
        if isinstance(jet, Jet) and (name == 'sigma' or name.startswith(('Z_', 'X_', 'Ypart_', 'h_', 'F2_', 'F3_')))
    }
    sigma = captured['sigma']
    result['leading'] = {
        'a': values([a, -a*k, a*k*k]),
        'b': values([ring(0), sigma.b/a, (sigma.c+k*sigma.b)/a]),
        'c': values([1/a, k/a, ring(0)]),
        'nu': values([ring(1), -k, k*k]),
    }

    data = inspect.getclosurevars(response).nonlocals
    u, v = symbols('u v')
    static_entries = [a, w, pressure, cosine, cubic, i4, sine, odd1, odd3,
                      data['mean'], data['b30'], data['shear'], w*(1+a**4)/(2*a**2)]

    def constant(entry):
        numerator, pole = t3_laurent(entry, prime)
        if not numerator:
            return 0
        if pole != 0 or numerator.degree() != 0:
            raise ValueError('a background target depends on the frequency')
        return int(numerator.nth(0)) % prime

    ae, w0, p0, c0, t0, i40, s0, j0, l0, mean, b30, shear, i2 = (
        constant(z) for z in static_entries)
    r = u**2+v**2
    b1 = ae*u
    b2 = (mean+c0)*u**2+2*s0*u*v+(mean-c0)*v**2
    b3 = b30*u**3+j0*u**2*v+t0*u*v**2+l0*v**3
    H = 1-p0*r
    T = H*(1-2*b1+3*b1**2-2*b2-4*b1**3+6*b1*b2-2*b3)
    beta = pow(w0, -1, prime)*(-4*ae*p0*v+2*p0*s0*(u**2-v**2)+p0*(3*ae**2-4*c0)*u*v)
    current = i2+i40*r
    targets = [('pitch', w0+shear*r), ('metric', H*T), ('jacobian', T),
               ('covU', T*(beta*u-current*v)), ('covV', T*(beta*v+current*u))]
    result['targets'] = {}
    for name, expr in targets:
        polynomial = Poly(expr, u, v, modulus=prime)
        result['targets'][name] = [[int(polynomial.coeff_monomial(u**(n-j)*v**j)) % prime
                                    for j in range(n+1)] for n in range(4)]
    result['completion'] = [mean, b30, shear]
    result['cosine_cubic'] = [c0, t0]
    if raw_cubic:
        from generate_chart_six_exact_traces import raw_cubic_covariants

        covariants = raw_cubic_covariants(
            ring, a, w, d, k, t, data['shear'], captured, result['targets']
        )
        result['raw_cubic_covariants'] = {
            name: values([jet.a, jet.b, jet.c]) for name, jet in covariants.items()
        }
    return result


def scalar_trace(frequency, prime=73):
    cosine, cubic = {73: (14, 2), 113: (59, 87)}[prime]
    settings = (1, Fraction(1, 3), Fraction(-1, 7), cosine, cubic, 0, 0, 0, 0, 0)
    return recurrence_trace(prime, settings, lambda value: evaluate_laurent(value, frequency, prime))


if __name__ == '__main__':
    print(json.dumps(scalar_trace(*map(int, sys.argv[1:])), indent=2))
