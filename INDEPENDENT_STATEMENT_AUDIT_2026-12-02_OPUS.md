# Independent statement audit: twelve (n,4) difference triangle sets (Lean 4)

Auditor: Claude Opus 5.5 (Anthropic), a session separate from the one that wrote the
formalization. Date: 2 December 2026. I formed my reading of Challenge.lean before opening
STATEMENT_AUDIT.md. I edited nothing in the project; all Lean runs were in a copy of the
project in my scratch folder.

## Verdict: FAITHFUL AFTER LISTED FIXES

The 26 Lean statements and the eight definitions are faithful: they say what Definition 2.1,
the scope part of Lemma 2.2, Theorem 5.1 and Theorem 7.3 of the paper claim, no more and no
less (details in "What I verified"). There is no MUST FIX. The listed fixes concern only the
prose around the Lean (formalization.yaml and the internal PALOMAR_ENTRY_DRAFT.md), not any
Lean statement or definition.

## MUST FIX

None.

## SHOULD FIX

S1. PALOMAR_ENTRY_DRAFT.md, project description, misstates the definition. It says
"whose 10n differences (same ruler) are pairwise distinct", which reads as distinctness
inside each ruler only. The Lean (`(diffs R).Nodup` over all rulers) and the paper require
distinctness across all rulers. Change to:
"whose 10n differences x_j - x_i (i < j, same ruler), taken over all rulers together, are
pairwise distinct". (formalization.yaml already has the correct wording; only the draft is
wrong, but the draft is the text that may be pasted into the registry form.)

S2. formalization.yaml `project.description` (lines 22 to 26) and PALOMAR_ENTRY_DRAFT.md
(line 8) carry history and priority claims that no Lean statement proves: "The least scope
was previously known for n up to 15 (...)" and "first made public in the author's Zenodo
record". The yaml does say that "the literature account [is] not part of the formalization",
but "first made public" is a priority claim sitting in the same paragraph as the proved
results. Change "first made public in the author's Zenodo record" to "published in the
author's Zenodo record", and mark the literature sentence as background, for example:
"(Background, not formalized: the least scope was previously known for n up to 15 ...)".

S3. formalization.yaml `review` block is now out of date. It says "not yet reviewed by an AI
session separate from the one that wrote the Lean files". After this audit, change
`reviewers` to add "Claude Opus 5.5 (Anthropic), independent statement audit by a separate
session, 2 December 2026; see INDEPENDENT_STATEMENT_AUDIT_2026-12-02_OPUS.md", and change
the note to "Reviewed by one AI session separate from the one that wrote the Lean files; not
reviewed by a human other than the author." Same for PALOMAR_ENTRY_DRAFT.md `review` and
"Still needed before a submission", and the README "Files" line that says "an independent
audit is still needed". Keep `status: "self-assessed"` unless the registry has a value for
an independent AI review.

S4. Preprint relationship is inconsistent between files. formalization.yaml gives the
preprint `relationship: "formalizes"` (with location Definition 2.1, Lemma 2.2, Section 5,
Section 7); PALOMAR_ENTRY_DRAFT.md says "Relationship: background (describes the search;
not used by the proofs)". The yaml is right (the definitions and the scope bound are
formalized from the preprint). Change the draft to "Relationship: formalizes (Definition
2.1, the scope part of Lemma 2.2, Theorem 5.1, Theorem 7.3)".

## MINOR

M1. formalization.yaml sources[1] `location`: name the theorems by number, which I
confirmed in both paper.tex counters and the deposited paper_preprint_2026-12-02.pdf:
"Definition 2.1, Lemma 2.2 (scope bound), Theorem 5.1 (Results), Theorem 7.3 (perfect sets
with small sums of lengths)". Note that Theorem 7.3 also states the excess over the bound of
Corollary 3.3 (2333 = 2328 + 5 and so on); the Lean proves only the sums, not the bound.
The yaml note already says the sum-of-lengths bound is not formalized; adding "(the sums
only; the excess over Corollary 3.3 is not formalized)" makes it exact.

M2. formalization.yaml `alignment`: the two scope-bound lines say "(preprint, Lemma 2.2)".
Lemma 2.2 has four parts; the Lean proves the first two. Change to "(preprint, Lemma 2.2,
first sentence)". The other parts (a perfect set needs even n; the unused value h is even;
scope 10n forces perfect) are not stated. The sets lines could also cite "preprint Theorem
5.1" and "Theorem 7.3" besides the Zenodo files.

M3. formalization.yaml `alignment` definitions line: "sum of lengths ... (preprint,
Definition 2.1)". The sum of lengths is defined in the paragraph after Definition 2.1, not
in it. Change to "(preprint, Definition 2.1 and the paragraph after it)".

M4. README.md line 5 and formalization.yaml description: "Every claim about a set is
checked by computation inside Lean's kernel" / "Every property of each set is checked by
computation". The `_optimal` theorems are not computations; they follow from `scope_ge` /
`scope_ge_odd` (README line 39 and 43 say so correctly). Change to "Every computed property
of each set (rulers, differences, scope, sum of lengths) is checked inside Lean's kernel
(decide +kernel); optimality follows from the two general bounds."

M5. Definitions allow n = 0 (`IsDTS 0 []` holds, scope 0), while Definition 2.1 asks
n >= 1. This makes `scope_ge` slightly more general than Lemma 2.2, never weaker, and does
not touch any `_main` or `_optimal` (all have n >= 16). No change needed; optionally add to
the yaml `fidelity.divergences`: "n = 0 is allowed (the empty list); the bounds hold
trivially there."

M6. PALOMAR_ENTRY_DRAFT.md description says "They also prove four further perfect sets"
("prove ... sets" is loose). Suggest "They also prove that four further sets, for n = 16,
18, 18 and 20, are perfect, with sums of lengths 2333, 2948, 2950 and 3637."

## Findings by point of the brief

### 1. Definitions (Challenge.lean lines 60 to 94)

```lean
def IsRuler (r : List Nat) : Prop :=
  r.length = 5 ∧ r.head? = some 0 ∧ r.Pairwise (· < ·)
def IsDTS (n : Nat) (R : List (List Nat)) : Prop :=
  R.length = n ∧ (∀ r ∈ R, IsRuler r) ∧ (diffs R).Nodup
```

- Exactly five marks: `r.length = 5`. Starts at 0: `r.head? = some 0` (this fails for the
  empty list, since `[].head? = none`). Strictly increasing: `List.Pairwise (· < ·)` is
  strict and over all pairs, not only neighbours. Degenerate lists are excluded; I checked
  by kernel evaluation that `[]`, `[0,1,2,3]`, `[0,1,2,3,4,5]`, `[1,2,3,4,5]`,
  `[0,1,1,3,4]` and `[0,3,2,4,5]` all fail `IsRuler`.
- Differences: `rulerDiffs (x :: xs) = xs.map (fun y => y - x) ++ rulerDiffs xs`, so each
  mark is subtracted only from the marks after it: exactly the pairs i < j, each once.
  Checked: `rulerDiffs [0,1,4,9,11] = [1,4,9,11,3,8,10,5,7,2]` by `rfl`. Truncated Nat
  subtraction hides nothing, because `Pairwise (<)` makes every later mark strictly larger,
  so every difference is the true positive difference.
- Distinctness over all rulers: `diffs` concatenates `rulerDiffs` of every ruler into one
  list, and `Nodup` is on that list. Checked: `[[0,1,3,7,12],[0,1,5,13,20]]` (each ruler
  internally distinct, both containing difference 1) fails `IsDTS 2`.
- n is tied to the number of rulers by `R.length = n`. Checked: a valid one-ruler set fails
  `IsDTS 3`.
- Repeated rulers: two equal rulers give repeated differences, so `Nodup` excludes them.
  Checked: `[[0,1,3,7,12],[0,1,3,7,12]]` fails `IsDTS 2`.
- Scope: `rulerLen r = r.foldr max 0` is the largest mark; `scope` is the max over rulers;
  `scope [] = 0`. Not the last entry, so no ordering assumption is hidden. `sumLen` sums
  `rulerLen`, which for an increasing ruler is the last mark, as in the paper.
- Vacuity: the only vacuous instance is n = 0 with the empty list (M5). For n >= 1 the
  definition is satisfiable (`IsDTS 1 [[0,1,4,9,11]]` holds) and not trivially so.
- Marks are naturals rather than integers: harmless, since x_0 = 0 and the marks increase.

### 2. General bounds

```lean
theorem scope_ge {n : Nat} {R : List (List Nat)} (h : IsDTS n R) : 10 * n ≤ scope R
theorem scope_ge_odd {n : Nat} {R : List (List Nat)} (h : IsDTS n R) (hn : n % 2 = 1) :
    10 * n + 1 ≤ scope R
```

The only hypothesis is `IsDTS n R` (plus `n % 2 = 1` for the odd case). The normalization
x_0 = 0 is part of Definition 2.1 itself, so it is not an extra assumption. There is no
n > 0 hypothesis. The conclusions are exactly 10n <= scope and 10n + 1 <= scope for odd n.
For even n this is Lemma 2.2's first clause; for odd n `scope_ge` is the weaker 10n and
`scope_ge_odd` the stronger 10n + 1, together exactly the lemma's bound. The `#check` output
in my copy printed these types unchanged.

### 3. The per-set statements

My own script (not the project's tools) parsed all twelve set definitions from
Challenge.lean, read the twelve Zenodo files in zenodo_deposit_v7_2026-12-02, and checked:
SHA-256 of each file equals the hash in the Lean docstring (12 of 12); the Lean list equals
the file ruler by ruler, in order (12 of 12); every ruler has five increasing marks from 0;
the 10n differences are distinct; and the recomputed scope, sum of lengths and set of
missing values in 1..scope equal those asserted in `_main`. All twelve agree, including the
odd sets S17 (missing 166), S19 (176), S21 (190) and the sumlen sets S16_2333, S18_2948,
S18_2950, S20_3637. A second script compared the eight sets printed in paper.tex Section 5
with the Zenodo files: identical, including ruler order; F_20 printed in Section 7 is
S20_3637 as given.

What `_main` asserts: `IsDTS n S` (n rulers, DTS property), `scope S = value`,
`sumLen S = value`, and either `IsPerfect n S`, i.e. `(diffs S).Perm (List.range' 1 (10*n))`,
or for odd n `(diffs S).Perm ((List.range' 1 (10n+1)).erase h)`. `List.Perm` is multiset
equality, so `IsPerfect` is exactly "the differences are 1, ..., 10n, each once", which is
the paper's "perfect". For odd n, `erase h` removes the one occurrence of h (h is in the
range, checked), giving a list of 10n values; the Perm says the differences are exactly
1..scope without h, which also implies scope itself is a difference. This is the paper's
"1..10n+1 with h unused". Note the Lean uses `10*n` in `IsPerfect`, tied to the same n as
`IsDTS`.

### 4. The `_optimal` statements

```lean
theorem S17_optimal : ∀ R, IsDTS 17 R → scope S17 ≤ scope R
```

The quantifier is over all `R : List (List Nat)` with `IsDTS n R`, the same definition as
in point 1 and the same n as the set. With `_main` (which gives `IsDTS n S` and the scope),
this is exactly m(n,4) = scope S. Nothing weaker. The proofs (DTS/Sets.lean) go through
`scope_ge_odd` for odd n and `scope_ge` for even n.

### 5. Attempts to break it

In a copy of the project under my scratch folder (with `.lake/packages` pointed at the
same built Mathlib), I wrote Probe.lean importing `DTS` and ran `lake env lean Probe.lean`
(19 s). All examples below were accepted by the kernel (`decide`, `decide +kernel` or
`rfl`):

- `IsDTS 0 []` holds and `scope [] = 0` (the only vacuous case; consistent with both bounds).
- The six degenerate rulers of point 1 fail `IsRuler`.
- Repeated rulers fail `IsDTS 2`; two rulers sharing a difference across rulers fail
  `IsDTS 2`; a one-ruler set fails `IsDTS 3`.
- `IsDTS 1 [[0,1,4,9,11]]` holds, scope 11, and `scope_ge_odd` applies to it (11 >= 11).
- `¬ IsDTS 1 [[0,1,3,7,10]]`, and exhaustively: for all a, b, c, d < 11, `¬ IsDTS 1
  [[0,a,b,c,d]]` (no (1,4) set of scope at most 10, consistent with `scope_ge_odd`).
- `((List.range' 1 171).erase 166).length = 170` and `166 ∈ List.range' 1 171`.
- `#print axioms` for `S17_optimal` and `scope_ge_odd`: propext, Classical.choice,
  Quot.sound only.

Paper attempts: a ruler with a repeated mark, a non-zero start, fewer or more marks, an
unsorted list (which could hide negative differences as 0 under Nat subtraction), a set
with differences repeated only across rulers, a set with fewer or more rulers than n, and
the empty set. Each is excluded by the definition (or, for the empty set, only for n = 0
where the bounds are trivially true). I found no object satisfying `IsDTS n R` that is not
an (n,4) difference triangle set in the paper's sense, and no way to contradict the bounds.

### 6. Challenge.lean against the project

- Definitions: I extracted the block between `BEGIN CHALLENGE DEFINITIONS` and
  `END CHALLENGE DEFINITIONS` in DTS/Defs.lean and found it as an exact substring of
  Challenge.lean. The twelve set bodies in DTS/Data.lean and Challenge.lean are identical.
- comparator.json: its 26 `theorem_names` equal, as a set, the 26 `theorem` declarations
  of Challenge.lean (prefixed `DTS.`). I reran `lake env lean --run
  tools/CompareStatements.lean $(cat tools/compare_names.txt)` in my copy: `RESULT: PASS`.
- Solution.lean: only `public import DTS` and a doc comment; no declaration, no axiom, no
  `sorry`.
- grep over Challenge.lean, Solution.lean, DTS/*.lean: no `native_decide`, `unsafe`,
  `implemented_by`, `extern`, `opaque`, `admit`, `axiom` declaration, or `sorry` outside
  the 26 intended placeholders in Challenge.lean. The only instance is
  `Decidable (IsRuler r)` via `inferInstanceAs` in DTS/Defs.lean (outside the challenge
  block, harmless). `unsafe def main` appears only in tools/CompareStatements.lean, a local
  checker that is not part of the library.

### 7. The words

- Definition 2.1 and Lemma 2.2 are the right references: `def:dts` and `lem:scope` are the
  first two numbered environments of Section 2 under a shared per-section counter, and the
  deposited paper_preprint_2026-12-02.pdf prints "Definition 2.1" and "Lemma 2.2 (scope
  bound)". The main theorem is Theorem 5.1 and the low sum-of-lengths theorem is Theorem
  7.3 in the same PDF. I could not check the aixiv web version (no web access).
- README.md: its "What is NOT proved" list is accurate and complete (literature, search,
  memory limit, sum-of-lengths bound, optimality in sum of lengths, other n). No "first" or
  "new". Only M4 applies.
- Challenge.lean header: accurate, and says the theorems say nothing about earlier work,
  the search, or other n.
- formalization.yaml: S2, S3, M1, M2, M3, M4. Its `status.scope` and `fidelity` blocks are
  accurate. "versions 1 to 5" is correct per the Zenodo README table.
- PALOMAR_ENTRY_DRAFT.md: S1, S2, S3, S4, M6.

## What I verified and how

- Read Challenge.lean in full, then DTS/Defs.lean, the statements and structure of
  DTS/LowerBound.lean and DTS/Sets.lean, Solution.lean, comparator.json, lakefile.toml,
  formalization.yaml, README.md, PALOMAR_ENTRY_DRAFT.md, the comparison section of
  BUILD_LOG.txt, and, last, STATEMENT_AUDIT.md (its reading agrees with mine; it does not
  flag S1 to S4).
- paper.tex: Definition 2.1, Lemma 2.2 with proof, Theorem 5.1 with the eight printed
  sets, Theorem 7.3 and the F_20 table; the theorem counters; and the deposited preprint
  PDF (pdftotext) for the printed numbering.
- Python (my own scripts, run with `python3 -I` in my scratch folder): Lean data against
  Zenodo files with SHA-256 for all twelve sets; recomputation of all claimed values;
  paper-printed sets against Zenodo files for all eight.
- Lean, in a scratch copy of the project: the Probe.lean examples of point 5, `#check` of
  both bounds, `#print axioms`, and a rerun of tools/CompareStatements.lean (PASS).
- Not done: the registry's own Comparator (needs Linux), the NanoDa kernel, the aixiv
  version of the preprint.
