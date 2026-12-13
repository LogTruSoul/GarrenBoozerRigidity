"""Replay the two mode-two linear columns in exact Gaussian rational polynomials."""

import argparse
import inspect
import json
from pathlib import Path
import re
import sys
import types


ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'scripts'),
                str(ROOT / 'code')]
if sys.platform == 'win32':
    sys.modules.setdefault('resource', types.ModuleType('resource'))

from sympy import I, Poly, QQ_I, Rational, symbols
from sympy.polys.fields import field
from verify_cmp_certificates import Jet, qs_kernel, t3_response


def witness_data():
    source = (ROOT / 'GarrenBoozer/Generic/WitnessData.lean').read_text(encoding='utf-8')

    def coefficients(name):
        values = re.search(rf'{name} .*?\[([^]]+)\]', source, re.S)[1]
        return [int(value) for value in values.split(',')]

    denominator = int(re.search(r'chart6WitnessTDenominator .*?:=\s*(\d+)', source, re.S)[1])
    return coefficients('chart6WitnessQuartic'), coefficients('chart6WitnessTNumerator'), denominator


def collect_stage_rows(evaluate, d, k, t):
    captured = {}
    saved_trace = sys.gettrace()

    def collect(frame, event, _):
        if event == 'return' and frame.f_code == qs_kernel.__code__:
            captured.update(frame.f_locals)
        return collect

    try:
        sys.settrace(collect)
        rows = evaluate(d, k, t)
    finally:
        sys.settrace(saved_trace)
    return captured, rows


def raw_cubic_covariants(ring, a, w, d, k, t, shear, capture, targets):
    """Read the two covariant rows from the resolved shape before curling."""
    zero = Jet(ring.zero, ring.zero, ring.zero)

    def constant(value):
        return Jet(value, ring.zero, ring.zero)

    def add(*polys):
        result = {}
        for poly in polys:
            for key, value in poly.items():
                result[key] = result.get(key, zero) + value
        return result

    def scale(value, poly):
        return {key: value*entry for key, entry in poly.items()}

    def mul(p, q):
        result = {}
        for (i, j), left in p.items():
            for (k, l), right in q.items():
                if i+j+k+l <= 3:
                    key = (i+k, j+l)
                    result[key] = result.get(key, zero) + left*right
        return result

    def derivative(poly, axis):
        return {(i-(axis == 0), j-(axis == 1)): (i, j)[axis]*value
                for (i, j), value in poly.items() if (i, j)[axis]}

    def angle(poly):
        return {key: Jet(ring.zero, d*value.b, 2*d*value.c) for key, value in poly.items()}

    def shape(prefix, linear):
        result = dict(linear)
        for i, j in ((2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3)):
            original = f'{prefix}_{i}{j}'
            if original in capture:
                result[i, j] = capture[original]
        return result

    curvature = Jet(ring.one, k, ring.zero)
    torsion = Jet(ring.zero, t, ring.zero)
    normal = constant(a) / curvature
    binormal = curvature / constant(a)
    tilted = capture['sigma'] * binormal
    X = shape('X', {(1, 0): normal})
    Y = shape('Ypart', {(1, 0): tilted, (0, 1): binormal, (2, 0): capture['h_20']})
    Z = shape('Z', {})
    change = (add(angle(X), scale(-torsion, Y), scale(curvature, Z)),
              add(angle(Y), scale(torsion, X)),
              add(angle(Z), scale(-curvature, X), {(0, 0): constant(ring.one)}))
    u, v = {(1, 0): constant(ring.one)}, {(0, 1): constant(ring.one)}
    pitch = {(0, 0): constant(w), (2, 0): constant(shear), (0, 2): constant(shear)}
    dU = tuple(derivative(poly, 0) for poly in (X, Y, Z))
    dV = tuple(derivative(poly, 1) for poly in (X, Y, Z))
    fieldline = tuple(add(part, mul(pitch, add(mul(u, dv), scale(constant(-ring.one), mul(v, du)))))
                      for part, du, dv in zip(change, dU, dV))
    results = {}
    for axis, partial, target, indices in (('A', dU, targets['covU'], ((2, 1), (1, 2), (0, 3))),
                                          ('C', dV, targets['covV'], ((3, 0), (2, 1), (1, 2)))):
        raw = add(*[mul(p, q) for p, q in zip(fieldline, partial)])
        for i, j in indices:
            coefficient = constant(ring.from_expr(target[i+j][j]))
            results[f'{axis}_{i}{j}'] = raw.get((i, j), zero)-coefficient
    return results


def replay():
    ring, c, t = field('c,t', QQ_I)
    a, w, p, d = (ring(QQ_I.convert(v)) for v in (Rational(4, 5), Rational(2, 7), Rational(-1, 9), 2 * I))
    evaluate, _, curvature, torsion = t3_response(a, w, p, c, t, d, *([ring.zero] * 5))
    data = inspect.getclosurevars(evaluate).nonlocals
    cv, tv = c.as_expr(), t.as_expr()
    coeffs, numerator, denominator = witness_data()
    modulus = Poly(sum(n * cv**i for i, n in enumerate(coeffs)), cv, domain=QQ_I)
    solved = sum(Rational(v, denominator) * cv**i for i, v in enumerate(numerator))

    def coordinates(value):
        expression = value.as_expr() if hasattr(value, 'as_expr') else value
        polynomial = Poly(expression.subs(tv, solved), cv, domain=QQ_I).rem(modulus)
        pairs = [polynomial.nth(i).as_real_imag() for i in range(4)]
        return [[str(re) for re, _ in pairs], [str(im / 2) for _, im in pairs]]

    def background(value):
        real, frequency = coordinates(value)
        assert all(coefficient == '0' for coefficient in frequency)
        return real

    def pair(jet):
        return [background(jet.a), coordinates(jet.b)]

    mean, cubic, shear = (data[key] for key in ('mean', 'b30', 'shear'))
    u, v = symbols('u v')
    ae, w0, p0, c0, t0, mean0, cubic0, shear0 = (entry.as_expr() for entry in (a, w, p, c, t, mean, cubic, shear))
    r = u**2 + v**2
    b1 = ae * u
    b2 = (mean0 + c0) * u**2 + (mean0 - c0) * v**2
    b3 = cubic0 * u**3 + t0 * u * v**2
    H = 1 - p0 * r
    T = H * (1 - 2*b1 + 3*b1**2 - 2*b2 - 4*b1**3 + 6*b1*b2 - 2*b3)
    beta = (-4*ae*p0*v + p0*(3*ae**2 - 4*c0)*u*v) / w0
    current = w0 * (1 + ae**4) / (2 * ae**2)
    targets = {
        'pitch': w0+shear0*r, 'metric': H*T, 'jacobian': T,
        'covU': T*(beta*u-current*v), 'covV': T*(beta*v+current*u),
    }
    target_coefficients = {}
    target_coordinates = {}
    for key, expression in targets.items():
        polynomial = Poly(expression, u, v)
        entries = [[polynomial.coeff_monomial(u**(n-j)*v**j) for j in range(n+1)] for n in range(4)]
        target_coefficients[key] = entries
        target_coordinates[key] = [list(map(background, row)) for row in entries]

    columns = {}
    for name, k, t, source in (('Curvature', ring.one, ring.zero, curvature),
                               ('Torsion', ring.zero, ring.one, torsion)):
        capture, rows = collect_stage_rows(evaluate, d, k, t)
        assert all(row.a == ring.zero for row in rows)
        assert [row.b for row in rows] == list(source)
        stages = {key: pair(value) for key, value in capture.items()
                  if isinstance(value, Jet) and (key == 'sigma' or key.startswith(('Z_', 'X_', 'Ypart_', 'h_', 'F2_', 'F3_')))}
        covariants = raw_cubic_covariants(ring, a, w, d, k, t, shear, capture, target_coefficients)
        C30, C21, C12 = (covariants[key] for key in ('C_30', 'C_21', 'C_12'))
        A21, A12, A03 = (covariants[key] for key in ('A_21', 'A_12', 'A_03'))
        for key, value in zip(('F3_20', 'F3_11', 'F3_02'), (3*C30-A21, 2*C21-2*A12, C12-3*A03)):
            assert pair(value) == stages[key]
        stages.update({key: pair(value) for key, value in covariants.items()})
        sigma = capture['sigma']
        leading = {
            'nu': [background(ring.one), coordinates(-k)],
            'a': [background(a), coordinates(-a*k)],
            'b': [background(ring.zero), coordinates(sigma.b/a)],
            'c': [background(1/a), coordinates(k/a)],
        }
        columns[name] = {'stages': stages, 'leading': leading, 'amplitude': [int(k == ring.one), int(t == ring.one)],
                         'rows': [background(row.b) for row in rows]}
    return {'completion': [background(value) for value in (mean, cubic, shear)],
            'targets': target_coordinates, 'columns': columns}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    data = json.dumps(replay(), indent=2) + '\n'
    if args.output:
        args.output.write_text(data, encoding='utf-8')
    else:
        print(data, end='')
