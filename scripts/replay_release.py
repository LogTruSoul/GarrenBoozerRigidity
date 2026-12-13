"""Replay the checked exact tables and independently recompute Appendix A witnesses."""

import os
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
CHECKS = (
    ('check_generated.py',),
    ('replay_generic_ancillary.py',),
    ('replay_chart_four_coordinates.py', '-19', '73'),
    ('replay_chart_six_coordinates.py', 'quadratic', '--chart', '6', '--prime', '73'),
    ('replay_chart_seven_coordinates.py', 'Q'),
)


def main():
    environment = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PYTHONUTF8='1')
    for script, *arguments in CHECKS:
        print(f"== {' '.join([script, *arguments])} ==", flush=True)
        subprocess.run([sys.executable, str(ROOT / 'scripts' / script), *arguments], cwd=ROOT,
                       env=environment, check=True)


if __name__ == '__main__':
    main()
