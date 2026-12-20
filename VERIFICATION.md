# Verification record and scope

The source set is the revised article identified by [its TeX and submission digests](verification/manuscript.json). All 688 Lean files can be compared directly with the accompanying source archive. The two paper Lake files use `vendor/LeanMagneticConfinement` in place of the archive's sibling directory. The [paper input digests](verification/source.sha256) record the adjusted paths. The mathematical files preserve the archived bytes.

## Evidence shipped with this version

| Item | Count or value | Evidence |
| --- | --- | --- |
| Paper Lean files | 474, including 471 canonical modules | [Paper manifest](verification/source.sha256) |
| Library Lean files | 214, including 204 canonical modules | [Library manifest](vendor/LeanMagneticConfinement/verification/source.sha256) |
| Library dependency | `028cd310dca72b853b32688344c1479521b197a1` | [Commit, tree and file lock](verification/infrastructure.json) |
| Paper audit | 1,027 commands, 1,026 distinct declarations | [Audit input](Audit.lean) and [recorded output](verification/axioms.txt) |
| Library audit | 26 distinct declarations | [Audit input](vendor/LeanMagneticConfinement/Audit.lean) and [recorded output](vendor/LeanMagneticConfinement/verification/axioms.txt) |
| Combined | 1,032 distinct declarations, 20 in common | [Release checks](scripts/check_release.py) |
| Exact replay inputs | 50 programs, configuration and data files | [Computation hashes](verification/computations.sha256) |

The paper audit requests `GarrenBoozer.Generic.circularConstantRows_eq_zero_iff` twice. Both occurrences must agree. The checker verifies the full multiset of requested names, rejects unapproved axioms and compares every resulting set against the corresponding stored set. The paper and library share a namespace. Lake assigns each canonical source module to one package only.

## Trust and interpretation

The recorded results use only `propext`, `Classical.choice` and `Quot.sound`. The [verification command](REPRODUCE.md) regenerates the paper audit with Lean. It separately checks that the original reports, source digests, module lists and dependency locks agree. The independent library verification additionally builds examples and regenerates its 26-entry audit.

Lean checks the certificate identities and the conclusions formulated in the formal development. SymPy and mpmath regenerate exact data and provide independent checks. The plotted data and grid studies are numerical evidence. The declarations and [statement map](theorem_map.md) determine the mathematical scope. The count of audited declarations does not measure the number of paper theorems or the fraction of all mathematical claims.

Release integrity checks on pushes and pull requests use only the source and saved evidence. A manual [workflow run](.github/workflows/check.yml) additionally requests a Lean build and a separate exact replay. For resource-limited environments, use the command-line procedure with one worker.
