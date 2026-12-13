"""Generate exact coefficient data for the pressure obstruction in main.tex.

The staged near-axis evaluator is the author's accompanying SymPy program.
Lean independently checks the algebraic implications of the coefficients.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path
from types import ModuleType

import sympy as sp
from sympy.polys.rings import ring


PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT / "code"))
# The ancillary program uses `resource` only to report peak RSS when run as a CLI.
if sys.platform == "win32":
    sys.modules.setdefault("resource", ModuleType("resource"))
from verify_cmp_certificates import Jet, _quartic, _t_numbers, det3, generic_rows


def coefficients(poly: sp.Poly) -> list[int]:
    """Return coefficients in increasing degree."""
    return [int(poly.nth(i)) for i in range(poly.degree() + 1)]


def bivariate_coefficients(poly: sp.Poly) -> list[list[int]]:
    c, x = poly.gens
    return [
        coefficients(sp.Poly(poly.as_expr().coeff(c, i), x, domain=sp.ZZ))
        if poly.as_expr().coeff(c, i) else [0]
        for i in range(poly.degree(c) + 1)
    ]


def invert_polynomial_jet(jet: Jet) -> Jet:
    """Invert the ancillary jet using exact division in SymPy's polynomial ring."""
    inverse = jet.a.ring.one.exquo(jet.a)
    return Jet(inverse, -jet.b * inverse**2, (jet.b**2 * inverse - jet.c) * inverse**2)


def compute() -> dict:
    original_inverse = Jet.inverse
    try:
        # PolyElement.__pow__ rejects a negative exponent even for a unit.
        Jet.inverse = invert_polynomial_jet
        linear, curvature, torsion, force = generic_rows()
    finally:
        Jet.inverse = original_inverse
    r, c, x = ring("c,x", sp.QQ)
    p = _quartic(c, x)
    t_num, t_den = _t_numbers(c, x)
    cleared = r.zero
    for (d_power, c_power, t_power), value in det3(curvature, torsion, force).items():
        assert d_power % 2 == 0 and t_power <= 2
        cleared_term = value * (-x) ** (d_power // 2) * c ** c_power
        cleared += cleared_term * t_num ** t_power * t_den ** (2 - t_power)
    content, remainder = cleared.rem(p).primitive()
    C, X = sp.symbols("c x")
    quartic = sp.Poly(p.as_expr(), C, X, domain=sp.ZZ)
    remainder = sp.Poly(remainder.as_expr(), C, X, domain=sp.ZZ)
    resultant = sp.Poly(p.resultant(r.from_expr(remainder.as_expr())).as_expr(), X, domain=sp.ZZ)
    assert resultant.degree() == 43
    known_factor = sp.Poly(X**8 * (7 * X + 4)**12, X, domain=sp.ZZ)
    constant, h23 = resultant.exquo(known_factor).primitive()
    if h23.LC() > 0:
        constant, h23 = -constant, -h23
    assert h23.degree() == 23
    assert [int(h23.eval(i) % 17) for i in range(17)] == [2, 12, 7, 9, 14, 2, 11, 8, 11, 6, 4, 1, 14, 6, 11, 12, 3]
    fraction_field = sp.QQ.frac_field(X)
    a, b, gcd = sp.gcdex(sp.Poly(quartic.as_expr(), C, domain=fraction_field),
                         sp.Poly(remainder.as_expr(), C, domain=fraction_field))
    assert gcd.is_one
    a = sp.Poly(a.mul_ground(resultant.as_expr()).as_expr(), C, X, domain=sp.ZZ)
    b = sp.Poly(b.mul_ground(resultant.as_expr()).as_expr(), C, X, domain=sp.ZZ)
    assert a * quartic + b * remainder == sp.Poly(resultant.as_expr(), C, X, domain=sp.ZZ)

    def affine_pairs(vector):
        scale = math.lcm(*(int(value.denominator) for entry in vector for value in entry.values()))
        polys = []
        for entry in vector:
            normalized, slope = r.zero, r.zero
            for (d_power, c_power, t_power), value in entry.items():
                assert d_power % 2 == 0 and t_power <= 1
                term = scale * value * (-x) ** (d_power // 2) * c ** c_power
                if t_power == 0:
                    normalized += term
                else:
                    slope += term
            polys.append((normalized, slope))
        return scale, polys

    def to_coefficients(poly):
        return bivariate_coefficients(sp.Poly(poly.as_expr(), C, X, domain=sp.ZZ)) if poly else [[0]]

    pressure_columns = [affine_pairs(vector) for vector in (curvature, torsion, force)]
    combined_scale = math.prod(scale for scale, _ in pressure_columns)
    balanced_columns = [[const * t_den + slope * t_num for const, slope in col]
                        for _, col in pressure_columns]
    balanced_determinant = det3(*balanced_columns)
    assert balanced_determinant == combined_scale * t_den * cleared
    determinant_scale = combined_scale * content
    assert determinant_scale.denominator == 1 and determinant_scale != 0
    determinant_quotient = (balanced_determinant - determinant_scale * t_den * r.from_expr(
        remainder.as_expr())).exquo(p)
    linear_scale, linear_rows = affine_pairs(linear)
    return {
        "quartic": bivariate_coefficients(quartic),
        "primitiveRemainderScale": str(content),
        "primitiveRemainder": bivariate_coefficients(remainder),
        "resultantScale": int(constant),
        "h23": coefficients(h23),
        "bezoutA": bivariate_coefficients(a),
        "bezoutB": bivariate_coefficients(b),
        "tNum": to_coefficients(t_num),
        "tDen": to_coefficients(t_den),
        "columnScales": [scale for scale, _ in pressure_columns],
        "columnEntries": [[[to_coefficients(const), to_coefficients(slope)] for const, slope in col]
                          for _, col in pressure_columns],
        "determinantScale": int(determinant_scale),
        "determinantQuotient": to_coefficients(determinant_quotient),
        "linearScale": linear_scale,
        "linearRows": [[to_coefficients(const), to_coefficients(slope)] for const, slope in linear_rows],
    }


def lean_source(data: dict) -> str:
    """Emit exact integer literals in ascending coefficient order."""
    def lean_literal(values, depth):
        if depth == 0:
            return str(values)
        delimiter = ", " if depth == 1 else ",\n" + " " * (depth + 1)
        return "[" + delimiter.join(lean_literal(row, depth - 1) for row in values) + "]"

    depths = {"quartic": 2, "primitiveRemainder": 2, "bezoutA": 2, "bezoutB": 2,
              "h23": 1, "resultantScale": 0, "tNum": 2, "tDen": 2, "columnScales": 1,
              "columnEntries": 5, "determinantScale": 0, "determinantQuotient": 2,
              "linearScale": 0, "linearRows": 4}
    rows = []
    for name, depth in depths.items():
        ty = "ℤ"
        for _ in range(depth):
            ty = f"List ({ty})"
        rows.append(f"def {name} : {ty} :=\n  {lean_literal(data[name], depth)}")
    return ("import Mathlib.Data.Int.Basic\n\n"
            "-- Exact coefficient data generated by scripts/generate_pressure_obstruction.py.\n"
            "namespace GarrenBoozer.Pressure.Coefficients\n\n"
            + "\n\n".join(rows) + "\n\nend GarrenBoozer.Pressure.Coefficients\n")


if __name__ == "__main__":
    data = compute()
    if "--lean" in sys.argv:
        sys.stdout.reconfigure(encoding="utf-8")
        print(lean_source(data), end="")
    else:
        print(json.dumps(data, indent=2))
