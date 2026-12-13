"""Regenerate exact coefficient tables and compare them with the checked sources."""

from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
TABLES = (
    ("Pressure/ObstructionCoefficients", ("generate_pressure_obstruction.py", "--lean")),
    ("Pressure/ComparisonData", ("generate_pressure_comparison.py",)),
    ("Pressure/DenominatorData", ("generate_pressure_denominator.py",)),
    ("Pressure/CostBridgeData", ("generate_pressure_cost_bridge.py",)),
    ("Pressure/AsymptoticCostData", ("generate_pressure_asymptotic_cost.py",)),
    ("Pressure/UneliminatedData", ("generate_uneliminated.py",)),
    ("Pressure/UneliminatedRankData", ("generate_uneliminated_ranks.py",)),
    ("Generic/WitnessData", ("generate_frequency_chart_witnesses.py",)),
)
SHAPES = (
    ("generate_pressure_cubic_shape.py", "--check"),
    ("generate_pressure_second_amplitude.py", "--check"),
    ("generate_pressure_second_amplitude.py", "--cubic", "--check"),
)


def main() -> int:
    failed = []
    for module, (script, *args) in TABLES:
        generated = subprocess.run(
            [sys.executable, str(ROOT / "scripts" / script), *args],
            cwd=ROOT,
            check=True,
            stdout=subprocess.PIPE,
            encoding="utf-8",
        ).stdout
        source = ROOT / "GarrenBoozer" / f"{module}.lean"
        if generated != source.read_text(encoding="utf-8"):
            failed.append(module)
        print(f"{module}: {'DIFFERS' if module in failed else 'matches'}", flush=True)
    for script, *args in SHAPES:
        shape = subprocess.run([sys.executable, str(ROOT / "scripts" / script), *args], cwd=ROOT)
        if shape.returncode:
            failed.append(script)
    return int(bool(failed))


if __name__ == "__main__":
    raise SystemExit(main())
