"""Replay the manuscript's six generic witnesses in exact arithmetic."""

from pathlib import Path
import sys
import types


def main() -> None:
    project = Path(__file__).resolve().parents[1]
    sys.path.insert(0, str(project / "code"))
    if sys.platform == "win32":
        # The generic computations do not use the process RSS reporter.
        sys.modules.setdefault("resource", types.ModuleType("resource"))

    from generate_pressure_obstruction import Jet, invert_polynomial_jet
    from verify_cmp_certificates import t3_certificates

    original_inverse = Jet.inverse

    def inverse(jet):
        if hasattr(jet.a, "ring"):
            return invert_polynomial_jet(jet)
        return original_inverse(jet)

    Jet.inverse = inverse
    try:
        t3_certificates()
    finally:
        Jet.inverse = original_inverse


if __name__ == "__main__":
    main()
