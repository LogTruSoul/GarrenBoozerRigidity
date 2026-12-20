# GarrenBoozerRigidity

Lean 4 proofs accompanying *Local Nonlinear Rigidity of Quasi-Axisymmetric Magnetohydrostatic Equilibria Near a Circular Axis* by Xinan Dai, Hanxiao Zhang and Tailin Wu.

[Main results](MainTheorems.lean) · [Theorem map](theorem_map.md) · [Proof overview](proof_overview.md) · [Reproduce](REPRODUCE.md) · [Verification](VERIFICATION.md) · [中文概览](OVERVIEW_CN.md)

## Verify this checkout

This repository contains the complete proof source, including the exact [LeanMagneticConfinement snapshot](vendor/LeanMagneticConfinement/README.md). No sibling checkout or Git submodule is needed. Install Git, Elan and Python 3.10 or later, then run from a fresh checkout of `v0.1.0+apache.1`

```sh
python3 -B scripts/verify.py --fetch-cache
```

The first build requires network access to the pinned Lean and Mathlib dependencies or a matching local cache. The default is one worker. The script builds `MainTheorems` and checks the transitive axiom sets of all requested declarations. For a fast source-only inspection use `python3 -B scripts/check_release.py`. It checks the stored reports without running Lean.

## What is proved

| Paper result | Formal scope |
| --- | --- |
| Proposition 1 | Finite-order compatibility and its first two parameter variations from the regular Boozer chart and MHD hypotheses |
| Theorem 1 | Decreasing-pressure resonances, second-order obstruction, mixed modes, sharp doubled-mode cubic costs and global minima |
| Corollary 1 | Total centered cubic RMS bound for a single resonant tangent |
| Proposition 2 | Four large-mode branches, cost asymptotics and normalization ratios |
| Theorem 2 | Toroidal vacuum rigidity and sharp bounds with actual local harmonic potentials |
| Theorem 3 | Uniform open-dense obstruction in ten parameters, with the symmetric slice and resonance witnesses |

The selected `+2m` cost uses a first parameter variation preserving cubic quasi-axisymmetry. The total centered RMS estimate allows an unrestricted first cubic variation. The pressure optimum and the harmonic cancellation calculation concern cubic jet equations. They make no assertion of nonlinear continuation to positive radius. The paper studies a local problem near a circle. The global Garren–Boozer conjecture remains outside this scope.

## Versions and credit

[The paper record](https://arxiv.org/abs/2612.03976) identifies the article. [Manuscript metadata](verification/manuscript.json) identifies the exact revised source used here, without presuming a public revision number. [The dependency lock](verification/infrastructure.json) fixes LeanMagneticConfinement `v0.1.0+apache.1` by commit and tree. The main package has 474 Lean files and the dependency has 214.

Hanxiao Zhang independently verified the results, prepared the revision and completed the Lean 4 formalization. Hanxiao Zhang and Tailin Wu are the corresponding authors. See [contributions and terms](AUTHORS.md), [citation metadata](CITATION.cff) and [maintenance guidance](CONTRIBUTING.md).

## License

The original Lean sources and software are available under [Apache-2.0](LICENSE). See [attribution and scope](AUTHORS.md) for third-party material. The tag `v0.1.0+apache.1` records a licensing update to `v0.1.0`. Both tags use the same Lean proofs and Lake package versions.
