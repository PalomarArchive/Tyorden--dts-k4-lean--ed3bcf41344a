module

public import DTS

/-!
# Solution: twelve (n,4) difference triangle sets of least scope

This module imports the proofs. It adds no declaration of its own: every declaration of
`Challenge.lean` is already in the imported modules under the same name.

* The definitions `DTS.rulerDiffs`, `DTS.diffs`, `DTS.rulerLen`, `DTS.scope`, `DTS.sumLen`,
  `DTS.IsRuler`, `DTS.IsDTS` and `DTS.IsPerfect` are in `DTS/Defs.lean`, word for word as in
  `Challenge.lean` (tools/gen_lean.py copies them).
* The twelve sets `DTS.S16`, ..., `DTS.S20_3637` are in `DTS/Data.lean`, written by
  tools/gen_lean.py from the files of Zenodo record 10.5281/zenodo.24764695, as in
  `Challenge.lean`.
* `DTS.scope_ge` and `DTS.scope_ge_odd` are proved in `DTS/LowerBound.lean`.
* `DTS.<name>_main` and `DTS.<name>_optimal` for the twelve sets are proved in
  `DTS/Sets.lean`, by kernel computation (`decide +kernel`) and the two bounds.

Comparator checks that each compared theorem here has the same statement as in
`Challenge.lean`, built on the same definitions, and that its proof uses only `propext`,
`Quot.sound` and `Classical.choice`.
-/
