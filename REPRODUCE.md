# Reproduce the proofs

Use a fresh checkout or a source ZIP. Run commands at the repository root. Python 3.10 or later suffices for the release and Lean checks. On Windows use `python` for `python3`, enable Git long paths if necessary and choose a short root directory. Use a UTF-8 environment.

## 1. Confirm the inputs

```sh
python3 -B scripts/check_release.py
```

This verifies both sets of Lean files and project configuration, all 234 library snapshot files, the program and data manifest, the theorem index, and recorded axiom sets. It does not require Lake. The two optional comparisons below need external material only if requested.

```sh
python3 -B scripts/check_release.py --library ../LeanMagneticConfinement
python3 -B scripts/check_release.py --arxiv ../2612.03976-v2.tar.gz
```

The first comparison expects the separate Git checkout at the locked `v0.1.0+arxiv.2` tag. A source ZIP has no Git history, so omit `--library` in that case. For the second, save the revised arXiv source archive as `../2612.03976-v2.tar.gz`. The command reads the manuscript tarball without extracting it. It verifies `main.tex`, both source manifests and all 688 original Lean files by digest. The only translated Lake setting is the library path. A repacked gzip may have a different whole-file digest.

## 2. Build and audit with Lean

Install Git and Elan. The project selects `leanprover/lean4:v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Keep the supplied manifests. On a machine with network access, prefetch the Mathlib modules actually imported by the two packages.

```sh
python3 -B scripts/verify.py --fetch-cache
```

The default allows one Lean worker and requires both project build directories to be absent. Pinned external dependencies and their matching artifacts may be cached. Omit `--fetch-cache` when these are already available. For a rerun in an existing build add `--allow-existing-build`. Logs and step timings are written to `local-verification/`. The first run can take several hours.

The central commands used after input checks and cache preparation are

```sh
lake env lean --version
lake --fail-fast build MainTheorems
lake lean Audit.lean > paper-axioms.txt
python3 -B vendor/LeanMagneticConfinement/scripts/check_axioms.py paper-axioms.txt --audit Audit.lean --compare verification/axioms.txt
```

Use the verification script on Windows to avoid shell-dependent output encoding. To run the full independent library check, including its examples, run the following in a fresh extraction.

```sh
cd vendor/LeanMagneticConfinement
python3 -B scripts/verify.py --fetch-cache
```

## 3. Replay certificates independently

Return to the paper root. Use a fresh Python environment with assertions enabled. The reference run used Python 3.13, SymPy 1.14.0 and mpmath 1.3.0.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r scripts/requirements-replay.txt
python -B scripts/replay_release.py
python -B code/verify_revision.py
python -B code/verify_cmp_certificates.py
```

On Windows activate with `.venv\Scripts\activate.bat` in Command Prompt. The first program compares eight generated tables and three shape expansions, recomputes the six quotient norms and checks selected quotient coordinates. In dimensions 6, 4 and 7 the respective residues are `61, 19, 67` modulo 73 and `8, 26, 69` modulo 113. The next program checks the cubic cancellation, irreducibility tests and vacuum minor. The last program checks the pressure resultants and bounds, vacuum equations and witnesses. Other generation scripts may rewrite source fragments. Run them in a scratch copy.

## 4. Optional numerical work

The five CSV files in [paper/figures](paper/figures) and the fixed-axis [inputs](results/phase2_search.json) and [grid results](results/phase2_precision.json) support the figures. With NumPy and Matplotlib installed, `python -B code/paper_figures.py --from-csv` regenerates plots in a scratch copy. Use `python -B code/phase2_precision.py --output observed.json` for the multiprecision grid study. On Linux, `python -B code/reproduce_all.py` uses `resource` and `os.wait4`. The optional `--phase1` diagnostics also use SciPy. These computations are independent of the formal build.
