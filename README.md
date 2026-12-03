# Twelve (n,4) difference triangle sets, checked in Lean 4

**Author:** Tyler Satchel Orden, independent researcher, ORCID 0009-0004-9205-7422.

Lean 4 proofs about the twelve (n,4) difference triangle sets of Zenodo record 10.5281/zenodo.24764695: eight sets of optimal scope for n = 16, 17, 18, 19, 20, 21, 22 and 24, and four further perfect sets with small sum of lengths (n = 16 with 2333, n = 18 with 2948, n = 18 with 2950, n = 20 with 3637). Every computed property of each set (rulers, differences, scope, sum of lengths) is checked inside Lean's kernel (`decide +kernel`); optimality follows from the two general bounds. No `native_decide` is used, and no proof uses `sorry` (only `Challenge.lean`, the registry's statement file, has `sorry` placeholders, by design). The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions (DTS/Defs.lean)

- A ruler is a list of naturals. `IsRuler r`: `r` has exactly five entries, the first is 0, and they are strictly increasing.
- `rulerDiffs r`: the differences y - x for every mark x and every mark y after it (ten numbers for a ruler of five marks). `diffs R`: the differences of all rulers of `R`, in one list.
- `IsDTS n R`: `R` is a list of `n` rulers, each `IsRuler`, and `diffs R` has no repeated entry. This is an (n,4) difference triangle set.
- `scope R`: the largest mark of `R`. `sumLen R`: the sum over the rulers of their largest marks.
- `IsPerfect n R`: `diffs R` is a permutation of the list 1, 2, ..., 10n.

## What is proved

General bounds (DTS/LowerBound.lean), for every n and every list of rulers R:

- `DTS.scope_ge`: if `IsDTS n R`, then 10n ≤ `scope R`.
- `DTS.scope_ge_odd`: if `IsDTS n R` and n is odd, then 10n + 1 ≤ `scope R` (the parity argument: each ruler has an even number of odd differences, while 1, ..., 10n contains 5n odd numbers).

For each of the twelve sets (DTS/Sets.lean; the sets are in DTS/Data.lean):

| Lean name | Source file | Main theorem `<name>_main` states |
|---|---|---|
| `S16` | dts_16_4_scope160_perfect.txt | `IsDTS 16`, scope 160, perfect, sum of lengths 2337 |
| `S17` | dts_17_4_scope171.txt | `IsDTS 17`, scope 171, differences a permutation of 1, ..., 171 without 166, sum of lengths 2639 |
| `S18` | dts_18_4_scope180_perfect.txt | `IsDTS 18`, scope 180, perfect, sum of lengths 2958 |
| `S19` | dts_19_4_scope191.txt | `IsDTS 19`, scope 191, differences a permutation of 1, ..., 191 without 176, sum of lengths 3290 |
| `S20` | dts_20_4_scope200_perfect.txt | `IsDTS 20`, scope 200, perfect, sum of lengths 3646 |
| `S21` | dts_21_4_scope211.txt | `IsDTS 21`, scope 211, differences a permutation of 1, ..., 211 without 190, sum of lengths 4022 |
| `S22` | dts_22_4_scope220_perfect.txt | `IsDTS 22`, scope 220, perfect, sum of lengths 4403 |
| `S24` | dts_24_4_scope240_perfect.txt | `IsDTS 24`, scope 240, perfect, sum of lengths 5239 |
| `S16_2333` | dts_16_4_scope160_perfect_sumlen2333.txt | `IsDTS 16`, scope 160, perfect, sum of lengths 2333 |
| `S18_2948` | dts_18_4_scope180_perfect_sumlen2948.txt | `IsDTS 18`, scope 180, perfect, sum of lengths 2948 |
| `S18_2950` | dts_18_4_scope180_perfect_sumlen2950.txt | `IsDTS 18`, scope 180, perfect, sum of lengths 2950 |
| `S20_3637` | dts_20_4_scope200_perfect_sumlen3637.txt | `IsDTS 20`, scope 200, perfect, sum of lengths 3637 |

Each set also has `<name>_optimal`: for every R with `IsDTS n R`, `scope <name>` ≤ `scope R`. That is, the set has the least scope of all (n,4) difference triangle sets. It follows from the set's scope and `scope_ge` (even n) or `scope_ge_odd` (odd n).

The parts of each main theorem are also separate theorems: `<name>_isDTS`, `<name>_scope`, `<name>_diffs`, `<name>_sumLen`, with the kernel checks `<name>_rulers` (n rulers, each `IsRuler`) and `<name>_sorted` (the differences, sorted by insertion sort, equal 1, ..., 10n, or 1, ..., scope without the unused value).

How each is closed: `<name>_rulers`, `<name>_sorted`, `<name>_scope` and `<name>_sumLen` by `decide +kernel`; `<name>_diffs`, `<name>_isDTS`, `<name>_main` and `<name>_optimal` by short term proofs from these and from the general lemmas. `scope_ge` and `scope_ge_odd` are ordinary proofs (simp, omega, interval_cases) using Mathlib list lemmas.

## What is NOT proved

- That no set attaining these scopes was known before. That is a statement about the literature, not about the sets.
- Anything about the search that found the sets (the program, its correctness, its running times or the run logs).
- The consequence for the published memory limit of higher-order staircase codes (Zenodo README, section "Sum of lengths"), and the sum-of-lengths lower bound 9n^2 + 3n/2 that the README cites. The Lean files state the sums of lengths of the sets, nothing more.
- That the four low sum-of-lengths sets are optimal or near optimal in sum of lengths.
- The other parts of the preprint's Lemma 2.2 (a perfect set needs even n; for odd n and scope 10n + 1 the unused value is even; scope 10n forces perfect). Only its first sentence, the scope bound, is proved.
- Any claim about n = 23, n = 25 or values of n other than the twelve sets.

## Build

Lean 4.35.0 (`leanprover/lean4:v4.35.0`) and Mathlib v4.35.0 (commit 56a00585 in lake-manifest.json), as in the author's earlier Lean projects. Mathlib is used for list lemmas and tactics in the general lower bounds, and `Challenge.lean` imports it as the registry asks; the definitions and the checks of the sets need only Lean core.

```
lake exe cache get
lake build
lake env lean Axioms.lean
lake env lean --run tools/CompareStatements.lean $(cat tools/compare_names.txt)
```

`lake build` builds the libraries `DTS`, `Challenge` and `Solution`; the 26 `sorry` warnings come from `Challenge.lean` and are intended (it holds the statements only). On the author's machine the build reused an already built Mathlib v4.35.0 (`.lake/packages` is a local link to it, not committed) with network access denied; a clean build of this project took 33 s (BUILD_LOG.txt). `python3 tools/gen_lean.py <folder with the dts_*.txt files>` regenerates DTS/Data.lean, DTS/Sets.lean and Challenge.lean from the Zenodo files and refuses if a file disagrees with the stated values; `python3 tools/verify_dts.py <folder>` is a separate Python check. The scripts are not part of the proof: the kernel checks every claim.

## Files

- `DTS/Defs.lean` (definitions), `DTS/LowerBound.lean` (the two general bounds), `DTS/Data.lean` (the twelve sets, generated), `DTS/Sets.lean` (the claims about the sets, generated), `DTS.lean` (imports all four).
- Registry files, laid out as in the author's earlier Palomar entries: `Challenge.lean` (the definitions, the twelve sets and the 26 statements with `sorry`; imports only Mathlib; generated from DTS/Defs.lean, the Zenodo files and tools/challenge_header.txt), `Solution.lean` (imports `DTS`; adds no declaration), `comparator.json` (the 26 compared theorems and the three permitted axioms), `formalization.yaml` (registry metadata, v0.4), `LICENSE` (MIT).
- `Axioms.lean` (prints the axioms of the 26 theorems), `tools/CompareStatements.lean` (a local stand-in for Comparator: checks that each compared theorem has the same type in Challenge and Solution, that every constant behind it is identical in both, and that its proof uses only the three permitted axioms; it does not replay proofs through a kernel), `tools/compare_names.txt`.
- `INDEPENDENT_STATEMENT_AUDIT_2026-12-02_OPUS.md` (independent statement audit by a fresh Claude Opus 5.5 agent that did not write the formalization, 2 December 2026: faithful after prose fixes, all applied; no change to any Lean statement), `STATEMENT_AUDIT.md` (the earlier self-audit by the writing session), `BUILD_LOG.txt`. (`PALOMAR_ENTRY_DRAFT.md` and `PALOMAR_STEPS_FOR_TYLER.md` are internal notes, kept out of the repository by `.gitignore`.)

## Checks run on the author's machine (BUILD_LOG.txt)

- Clean `lake build`: success, no warning except the 26 intended `sorry` placeholders in `Challenge.lean`.
- `tools/CompareStatements.lean` on the 26 names of comparator.json: `RESULT: PASS` (every type identical, 0 differing constants, only the three permitted axioms).
- `lake env leanchecker DTS.Data DTS.Defs DTS.LowerBound DTS.Sets DTS Solution`: exit 0.
- `lake comparator --config comparator.json` (the registry's checker) could not run: on macOS it stops because its sandbox needs Linux (`bwrap`). Palomar runs it, with Lean's kernel and the NanoDa kernel, on its own machines. The NanoDa and con-ron kernels were not run locally.

## Axioms

Output of `lake env lean Axioms.lean` (the 26 theorems named in comparator.json), 2 December 2026:

```
'DTS.scope_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.scope_ge_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S16_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S17_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S18_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S19_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S20_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S21_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S22_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S24_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S16_2333_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S18_2948_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S18_2950_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S20_3637_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S16_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S17_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S18_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S19_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S20_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S21_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S22_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S24_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S16_2333_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S18_2948_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S18_2950_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S20_3637_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `Lean.ofReduceBool` (which `native_decide` would add) and no `sorryAx`.

## Data files

The sets are those of Zenodo record 10.5281/zenodo.24764695 (version 7, 2 December 2026), copied into DTS/Data.lean by tools/gen_lean.py. SHA-256 of the source files:

| File | SHA-256 |
|---|---|
| dts_16_4_scope160_perfect.txt | 11e57c2a1447c28d4d78e3ddc38710f8f6e2986ad6d7dc8fa4cf7c8e5747934d |
| dts_17_4_scope171.txt | 505e2e85d863a3e2ca913a100a451bb4a97c07deee76215ea4050a799d395380 |
| dts_18_4_scope180_perfect.txt | c6d5b29ae1f20fa819e597f7a335c30b36e2c62098f50c3c607a1f9d3b949f15 |
| dts_19_4_scope191.txt | cdb1b6e64f78b72319b9c5db4711439144676a8eb7f74b3d96963695c44ff438 |
| dts_20_4_scope200_perfect.txt | 61c49f6fc882c031eadc8c8e5410e328054236cf3be9fb50b08d3f7e7c51e522 |
| dts_21_4_scope211.txt | a78c06ce6d22341a2991124a643c3edf4cefcee7335024d33713cc6fe8baf54c |
| dts_22_4_scope220_perfect.txt | 325e9f8dc1cfa43146718e378d5458aa9f3db4e7267521e2537aa08b386dc500 |
| dts_24_4_scope240_perfect.txt | d45f92c6689dc2952fe2fc922225932cba390de9ac956ef26b60e1da4ef9ae41 |
| dts_16_4_scope160_perfect_sumlen2333.txt | 1d09db8f835db9e7dac770cd2c271b3ff911a6aa34e82b43c81e20db1c9f6bda |
| dts_18_4_scope180_perfect_sumlen2948.txt | 5415f6f8776fad84af3a5101dcb23ec0612729c3fb6cc098758bb13cd5451f3e |
| dts_18_4_scope180_perfect_sumlen2950.txt | b7d58946b31e42297942f26d9b0f7fb1f8bb985fac6b3bb2e42d61197716c2a3 |
| dts_20_4_scope200_perfect_sumlen3637.txt | 1e360ab58089c8deff9f0fd921404bc7d5e102e972c19dfebaf6ced1ea4cb11d |

## Use of AI

Claude (Anthropic), a large language model, assisted this work under my direction: it wrote and ran the search code that found the sets and the checking code, checked the results and the literature, and assisted with the writing throughout; the text is my own and I take full responsibility for it.

## License

MIT for the Lean code; the sets are CC BY 4.0 (Zenodo 10.5281/zenodo.24764695).
