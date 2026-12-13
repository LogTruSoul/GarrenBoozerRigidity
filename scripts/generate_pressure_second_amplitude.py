"""Regenerate the transverse pressure shape through the doubled harmonic."""

import argparse
from pathlib import Path
import sys

import sympy as sp
from sympy.polys.rings import ring


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from near_axis import phi
from phase2_ls import Jet
from phase2_operator import symbolic_program


def declarations(order: int) -> str:
    rationals, c, t, d, k, k2, sigma, sigma2 = ring("c,t,d,k,k2,sigma,sigma2", sp.QQ)
    zero, one = rationals.zero, rationals.one
    omega = one / 3
    mean = 661 * one / 252
    b30 = (7056*c**2 + 61992*c - 1764*t + 54373*one) / 5292
    shear = -(5292*c**2 + 8127*c + 5513*one) / 2646
    tau = -d*sigma/2
    tau2 = -d*sigma2 + 2*k*tau - (sigma**2+4*k**2)/6

    def scalar(value):
        return Jet(value, zero, zero)

    constants = dict(length=one, eta=one, omega=omega, iota2=shear, I2=omega,
                     I4=zero, p2=-one/7, p4=zero)
    constants.update({f"b2_{j}": value for j, value in enumerate((mean+c, zero, mean-c))})
    constants.update({f"b3_{j}": value for j, value in enumerate((b30, zero, t, zero))})
    values = {
        sp.Function("kappa")(phi): Jet(one, k, k2),
        sp.Function("tau")(phi): Jet(zero, tau, tau2),
        sp.Function("sigma")(phi): Jet(zero, sigma, sigma2),
    }

    def evaluate(expr):
        if expr in values:
            return values[expr]
        if expr.is_Symbol and expr.name in constants:
            return scalar(constants[expr.name])
        if expr.is_Rational:
            return scalar(rationals(expr))
        if isinstance(expr, sp.Derivative):
            argument = values[expr.expr]
            order = len(expr.variables)
            return Jet(zero, d**order*argument.b, (2*d)**order*argument.c)
        if isinstance(expr, sp.Add):
            return sum(map(evaluate, expr.args), scalar(zero))
        if isinstance(expr, sp.Mul):
            product = scalar(one)
            for argument in expr.args:
                product *= evaluate(argument)
            return product
        if isinstance(expr, sp.Pow) and expr.exp.is_Integer:
            argument = evaluate(expr.base)
            power = int(expr.exp)
            if power < 0:
                inverse = one.exquo(argument.a)
                argument = Jet(inverse, -argument.b*inverse**2,
                               (argument.b**2*inverse-argument.c)*inverse**2)
                power = -power
            return argument**power
        raise ValueError(f"Unsupported input expression {expr}")

    def render(expression):
        return (sp.sstr(sp.factor(expression.as_expr())).replace("**", "^")
                .replace("sigma2", "σ₂").replace("sigma", "σ").replace("k2", "k₂"))

    definitions, _ = symbolic_program()
    result = []
    for label, expression in definitions:
        name = label.func.__name__
        if name.startswith(f"F{order}_"):
            break
        coefficient = evaluate(expression)
        values[label] = coefficient
        if name.startswith("F2_") or (order == 3 and name != "h_20" and
                                      sum(map(int, name.rsplit("_", 1)[1])) != 3):
            continue
        arguments = ",\n    ".join(render(x) for x in (coefficient.a, coefficient.b, coefficient.c))
        parameters = "c t d k k₂ σ σ₂" if order == 3 else "c d k k₂ σ σ₂"
        result.append(f"private def shape{name.replace('_', '')} ({parameters} : ℂ) : SecondShapeJet :=\n"
                      f"  ⟨{arguments}⟩")
    return "\n\n".join(result) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cubic", action="store_true", help="select the cubic transverse coefficients")
    parser.add_argument("--check", action="store_true", help="compare with the Lean declarations")
    args = parser.parse_args()
    exact = declarations(3 if args.cubic else 2)
    if not args.check:
        sys.stdout.reconfigure(encoding="utf-8")
        sys.stdout.write(exact)
        return 0
    source = ROOT / "GarrenBoozer" / "Pressure" / "DerivedSecondAmplitude.lean"
    matches = exact in source.read_text(encoding="utf-8")
    label = "cubic" if args.cubic else "quadratic"
    print(f"{source.name} {label} shape: {'matches' if matches else 'DIFFERS'}")
    return int(not matches)


if __name__ == "__main__":
    raise SystemExit(main())
