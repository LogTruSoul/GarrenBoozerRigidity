"""Generate the high-frequency pressure denominator nonvanishing certificate."""

from __future__ import annotations

import math
import sys

import sympy as sp
from sympy.polys.rings import ring

from generate_pressure_comparison import compute as comparison_data, lean_source
from generate_pressure_obstruction import _quartic, bivariate_coefficients, coefficients


def compute():
    data = comparison_data()
    r, c, x = ring("c,x", sp.QQ)
    quartic = _quartic(c, x)
    denominator = r.from_dict({(i,j): a for i, row in enumerate(data["ratioDenominator"])
                               for j, a in enumerate(row) if a})
    C, X = sp.symbols("c x")
    result = sp.Poly(quartic.resultant(denominator).as_expr(), X, domain=sp.ZZ)
    assert result.degree() == 72
    factors = sorted(result.sqf_list()[1], key=lambda item: item[1], reverse=True)
    assert [(p.degree(), multiplicity) for p, multiplicity in factors] == [(1,24), (1,16), (6,2), (20,1)]
    factors_int = [p.clear_denoms(convert=True)[1].primitive()[1] for p, _ in factors]
    factors_int = [p if p.LC() > 0 else -p for p in factors_int]
    factors_shifted = [p.shift(49) for p in factors_int]
    assert all(all(a > 0 for a in p.all_coeffs()) for p in factors_shifted)
    scale = result.exquo(math.prod(p**k for p, (_, k) in zip(factors_int, factors)))
    assert scale.degree() == 0
    field = sp.QQ.frac_field(X)
    p = sp.Poly(quartic.as_expr(), C, domain=field)
    q = sp.Poly(denominator.as_expr(), C, domain=field)
    a, b, gcd = sp.gcdex(p, q)
    assert gcd.is_one
    a = a.mul_ground(result.as_expr())
    b = b.mul_ground(result.as_expr())
    assert a*p+b*q == sp.Poly(result.as_expr(), C, domain=field)

    def biv(poly):
        return bivariate_coefficients(sp.Poly(poly.as_expr(), C, X, domain=sp.ZZ))

    output = {"denBezoutA": biv(a), "denBezoutB": biv(b), "denResultantScale": int(scale.LC())}
    output.update({f"denFactor{k}": coefficients(factor)
                   for factor, (_, k) in zip(factors_shifted, factors)})
    return output


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    print(lean_source(compute()).replace("generate_pressure_comparison.py", "generate_pressure_denominator.py")
          .replace("Pressure.ComparisonData", "Pressure.DenominatorData"), end="")
