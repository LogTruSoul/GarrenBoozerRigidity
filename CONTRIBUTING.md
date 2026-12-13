# Reproducing and proposing changes

For reproducibility reports, state the tag, Git commit, operating system, `lake env lean --version` and the first failing step. Remove personal paths and credentials before sharing logs.

Keep mathematical assumptions explicit. Give a small example for new public interfaces and preserve the distinction between a physical equilibrium, a finite jet and a numerical experiment. Add every new proof endpoint to `Audit.lean`. Accept only `propext`, `Classical.choice` and `Quot.sound` in the transitive axiom sets.

Use `lake build` for development. The release checks compare against a specific frozen set. For a new version review changes to the source and configuration digests, module ownership, audit declarations and reference output alongside the mathematics. Rebuild from a fresh directory before tagging. Do not run `lake update` when reproducing a release.

Make library changes in LeanMagneticConfinement. To update the dependency, export a reviewed tag with `git archive` into a fresh vendor directory, update `verification/infrastructure.json` and its file manifest, then check the Git tree against the tagged library. Keep canonical Lean modules in exactly one package. Recheck the arXiv correspondence and exact replay before tagging.
