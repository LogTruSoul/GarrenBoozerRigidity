"""Generate weighted cancellation certificates for the pressure cost limits."""

from __future__ import annotations

import math
import sys

import sympy as sp

from generate_pressure_comparison import compute as comparison_data, lean_source
from generate_pressure_obstruction import _quartic, bivariate_coefficients


def compute():
    data = comparison_data()
    y, e = sp.symbols("y e")
    s1 = 2**39 * 3**22 * 5 * 7**10
    s2 = 2**36 * 3**16 * 7**12 * (15-96*y)**2
    scale = data["ratioPolynomialScale"]

    def weighted(rows, k, weight):
        return sp.Poly(sum(a*y**i*e**(weight-k*i-2*j) for i,row in enumerate(rows)
                           for j,a in enumerate(row) if a), y, e, domain=sp.QQ)

    def ints(poly):
        return bivariate_coefficients(sp.Poly(poly.as_expr(), y, e, domain=sp.ZZ))

    c, x = sp.symbols("c x")
    quartic_rows = bivariate_coefficients(sp.Poly(_quartic(c,x),c,x,domain=sp.ZZ))
    p1 = weighted(quartic_rows,1,6)
    p0 = sp.Poly(p1.as_expr().subs(e,0), y, domain=sp.QQ)
    output = {}
    for name, target, leading, order, weight, weight2, large_lead in (
        ("Num", "ratioNumerator", 1000*s1, 8, 54, 56, 9*s2),
        ("Den", "ratioDenominator", 49*s1, 6, 38, 40, 8*s2),
    ):
        f = weighted(data[target],1,weight)
        partial_q = sp.Poly(0,y,e, domain=sp.QQ)
        residual = f
        for n in range(order+1):
            coefficient = sp.Poly(residual.as_expr().coeff(e,n), y, domain=sp.QQ)
            if n == order:
                coefficient -= scale*leading
            correction = sp.Poly(coefficient.exquo(p0).as_expr()*e**n, y,e, domain=sp.QQ)
            partial_q += correction
            residual -= correction*p1
        residual = residual.exquo(sp.Poly(e**order,y,e,domain=sp.QQ))
        assert residual.as_expr().subs(e,0) == scale*leading
        common = math.lcm(*(int(a.q) for poly in (partial_q, residual) for a in poly.coeffs()))
        output.update({f"small{name}Scale": common, f"small{name}Quotient": ints(common*partial_q),
                       f"small{name}Residual": ints(common*residual)})

        f2 = weighted(data[target],2,weight2)
        q2 = sp.Poly(f2.as_expr().subs(e,0)-scale*large_lead,y,domain=sp.QQ)
        q2 = q2.exquo(sp.Poly(24*y*y+4*y-1,y,domain=sp.QQ))
        assert all(a.q == 1 for a in q2.coeffs())
        output[f"large{name}Quotient"] = [int(q2.nth(i)) for i in range(q2.degree()+1)]
    return output


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    print(lean_source(compute()).replace("generate_pressure_comparison.py", "generate_pressure_asymptotic_cost.py")
          .replace("Pressure.ComparisonData", "Pressure.AsymptoticCostData"), end="")
