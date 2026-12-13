"""Generate the quotient identities linking the pressure ratio to the response columns."""

from __future__ import annotations

import sys

import sympy as sp
from sympy.polys.rings import ring

from generate_pressure_comparison import compute as comparison_data, lean_source
from generate_pressure_obstruction import _quartic, bivariate_coefficients, compute as obstruction_data


def compute():
    comparison = comparison_data()
    obstruction = obstruction_data()
    r, c, x = ring("c,x", sp.QQ)
    quartic = _quartic(c, x)

    def poly(rows):
        return r.from_dict({(i,j): a for i, row in enumerate(rows) for j, a in enumerate(row) if a})

    C, X = sp.symbols("c x")
    def biv(p):
        return bivariate_coefficients(sp.Poly(p.as_expr(), C, X, domain=sp.ZZ))

    num = poly(comparison["ratioNumerator"])
    den = poly(comparison["ratioDenominator"])
    scale = comparison["ratioPolynomialScale"]
    rem = poly(obstruction["primitiveRemainder"])
    numeq = (441**2 * num - scale * 4096**2 * rem**2 * (x-1)**4).exquo(quartic)

    tn = poly(obstruction["tNum"])
    td = poly(obstruction["tDen"])
    def entry(i, j):
        a, b = obstruction["columnEntries"][i][j]
        return td * poly(a) + tn * poly(b)

    a1 = entry(0,2)*entry(1,0) - entry(0,0)*entry(1,2)
    a2 = entry(0,0)*entry(1,1) - entry(0,1)*entry(1,0)
    dual = ((324*x*x-27*x+1)*a1*a1 + 2*(27*x-1)*a1*a2 + (9*x+1)*a2*a2)
    axis_a = -2*(84*c+63*x+79)
    axis_b = 6*(84*c+43)
    axis_norm = x*axis_b*axis_b + axis_a*axis_a
    sk, ss, _ = obstruction["columnScales"]
    deneq = (9*21**4*(sk*ss)**2 * den - 128*scale*x*x*axis_norm*axis_norm*dual).exquo(quartic)
    return {"numeratorBridgeQuotient": biv(numeq), "denominatorBridgeQuotient": biv(deneq)}


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    print(lean_source(compute()).replace("generate_pressure_comparison.py", "generate_pressure_cost_bridge.py")
          .replace("Pressure.ComparisonData", "Pressure.CostBridgeData"), end="")
