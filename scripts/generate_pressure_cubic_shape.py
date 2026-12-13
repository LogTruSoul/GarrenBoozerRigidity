"""Regenerate the exact cubic modal shape declarations checked in Lean."""

import argparse
from pathlib import Path
import sys

import sympy as s


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from derive_qs import build_qs
from near_axis import Profiles, phi
from phase2_linear import Jet, linearize


def declarations() -> str:
    c, t, d = s.symbols("c t d")
    kappa, tau, sigma = (s.Function(name)(phi) for name in ("kappa", "tau", "sigma"))
    known = {
        kappa: Jet(1, s.ImmutableMatrix([1, 0, 0])),
        tau: Jet(0, s.ImmutableMatrix([0, 1, 0])),
        sigma: Jet(0, s.ImmutableMatrix([0, 0, 1])),
    }

    def save_coefficients(name, shape, _order):
        labels = {}
        for (i, j), value in shape.items():
            label = s.Function(f"{name}{i}{j}")(phi)
            known[label] = linearize(value, known, d)
            labels[i, j] = label
        return labels

    omega = s.Rational(1, 3)
    b20 = s.Rational(661, 252)
    b30 = (7056*c**2 + 61992*c - 1764*t + 54373)/5292
    shear = -(5292*c**2 + 8127*c + 5513)/2646
    build_qs(
        Profiles(1, kappa, tau, 1, omega, I2=omega, p2=-s.Rational(1, 7), iota2=shear),
        1, sigma, (b20+c, 0, b20-c), (b30, 0, t, 0), save_coefficients,
    )

    def render(expr):
        return s.sstr(s.factor(expr)).replace("**", "^")

    lines = []
    for name, indices in (
        ("X", (30, 21, 12, 3)),
        ("Ypart", (21, 12, 3)),
        ("Z", (30, 21, 12, 3)),
    ):
        for index in indices:
            label = f"{name}{index:02d}"
            coefficient = known[s.Function(label)(phi)]
            curvature, torsion, tilt = coefficient.delta
            base, k, sig = (render(e) for e in (coefficient.base, curvature, tilt-d*torsion/2))
            lines.append(f"private def derivedCubic{label} (c t d k σ : ℂ) : FirstShapeJet :=")
            lines.append(f"  jet ({base}) (({k})*k+({sig})*σ)")
    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the Lean declarations")
    args = parser.parse_args()
    generated = declarations()
    if not args.check:
        sys.stdout.reconfigure(encoding="utf-8")
        sys.stdout.write(generated)
        return 0
    source = ROOT / "GarrenBoozer" / "Pressure" / "DerivedFirstRow.lean"
    matches = generated in source.read_text(encoding="utf-8")
    print(f"{source.name} cubic shape: {'matches' if matches else 'DIFFERS'}")
    return int(not matches)


if __name__ == "__main__":
    raise SystemExit(main())
