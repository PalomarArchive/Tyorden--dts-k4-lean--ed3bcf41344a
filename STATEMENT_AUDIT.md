# Statement audit of Challenge.lean (twelve (n,4) difference triangle sets)

Auditor: Claude Opus 5.5 (Anthropic), the same agent session that wrote the formalization.
Date: 2 December 2026. **This is a self-audit, not an independent audit.** The writer of a
formalization is the person least likely to see a gap in it. An independent audit by a fresh
reader (a separate session or a person) that has not seen this file is still needed; the
three places to look hardest are listed at the end.

**Update (2 December 2026):** that independent audit has now been done by a fresh Claude Opus 5.5
agent that did not write the formalization: INDEPENDENT_STATEMENT_AUDIT_2026-12-02_OPUS.md. Verdict: faithful after prose fixes,
with no change to any Lean statement; all its fixes are applied.

Reference for the definitions: the author's paper source
../paper_jcd_2026-11-30/paper.tex (outside this repository; the public version is the preprint
https://aixiv.online/abs/2612.01072), Section 2 (Definition 2.1 and Lemma 2.2; numbering from
the counters of that source).

## Verdict (self-assessed): FAITHFUL

Each of the 26 compared statements says what the Zenodo record and the paper claim, on
definitions that match Definition 2.1 of the paper. The local statement comparison
(tools/CompareStatements.lean) found every compared theorem identical in Challenge and
Solution, with identical definitions behind it, and only the three standard axioms in the
proofs (BUILD_LOG.txt).

## 1. Definitions

The paper (Definition 2.1): an (n,k)-DTS is a list of n rulers, each a set of k+1 integers
0 = x_0 < x_1 < ... < x_k; the nk(k+1)/2 differences x_j - x_i (0 <= i < j <= k), taken over
all rulers, are distinct. The length of a ruler is its largest mark x_k; the scope is the
largest length; the set is perfect if its differences are exactly 1, 2, ..., nk(k+1)/2. The
sum of lengths S is the total length of all rulers. Here k = 4, so nk(k+1)/2 = 10n.

```lean
def rulerDiffs : List Nat → List Nat
  | [] => []
  | x :: xs => xs.map (fun y => y - x) ++ rulerDiffs xs
def diffs : List (List Nat) → List Nat
  | [] => []
  | r :: R => rulerDiffs r ++ diffs R
def rulerLen (r : List Nat) : Nat := r.foldr max 0
def scope : List (List Nat) → Nat
  | [] => 0
  | r :: R => max (rulerLen r) (scope R)
def sumLen : List (List Nat) → Nat
  | [] => 0
  | r :: R => rulerLen r + sumLen R
def IsRuler (r : List Nat) : Prop :=
  r.length = 5 ∧ r.head? = some 0 ∧ r.Pairwise (· < ·)
def IsDTS (n : Nat) (R : List (List Nat)) : Prop :=
  R.length = n ∧ (∀ r ∈ R, IsRuler r) ∧ (diffs R).Nodup
def IsPerfect (n : Nat) (R : List (List Nat)) : Prop :=
  (diffs R).Perm (List.range' 1 (10 * n))
```

- **Ruler.** `IsRuler r`: exactly five entries (`length = 5`), the first is 0 (`head? = some 0`),
  and every entry is smaller than every later entry (`List.Pairwise (· < ·)`, which is strict
  increase over all pairs, not only neighbours). This is the paper's 0 = x_0 < ... < x_4.
  Marks are naturals rather than integers; since x_0 = 0 and the marks increase, every mark is
  a natural, so nothing is lost. A list in increasing order with no repeats is the same data as
  the paper's set.
- **Differences.** `rulerDiffs [x_0, ..., x_4]` is the list of x_j - x_i over all i < j: for
  each mark, the later marks minus it. It has exactly ten entries (checked in the proof,
  `ruler_facts`). Subtraction on naturals truncates at 0, but y > x for every later y, so every
  difference is the true positive difference. `diffs R` concatenates these lists over all
  rulers.
- **Distinct over all rulers.** `IsDTS` asks `(diffs R).Nodup`: the single list of all 10n
  differences of all rulers has no repeated entry. This rules out a repeat inside one ruler
  and a repeat between two rulers, as the paper's "taken over all rulers, are distinct" does.
- **Number of rulers.** `R.length = n`. Two equal rulers in R would give repeated differences,
  so `Nodup` also forces the rulers to be different; the list form loses nothing against the
  paper's "list of n rulers".
- **Length, scope, sum of lengths.** `rulerLen` is the maximum of the marks (`foldr max 0`),
  the paper's largest mark x_4; for an increasing ruler it is the last mark. `scope` is the
  maximum over rulers of `rulerLen` (0 for the empty list, which only matters for n = 0).
  `sumLen` is the sum of `rulerLen` over the rulers. These are the paper's definitions.
- **Perfect.** `IsPerfect n R`: the list of differences is a permutation (`List.Perm`) of
  `List.range' 1 (10 * n)`, the list 1, 2, ..., 10n. A permutation means equal as multisets, so
  each of 1, ..., 10n occurs exactly once and nothing else occurs. This is the paper's "the
  differences are exactly 1, 2, ..., 10n".

## 2. The compared theorems

### `DTS.scope_ge`

```lean
theorem scope_ge {n : Nat} {R : List (List Nat)} (h : IsDTS n R) : 10 * n ≤ scope R
```

Reading: every (n,4) difference triangle set has scope at least 10n. This is the first part
of the paper's Lemma 2.2. It holds for every n and every R, with no hidden hypothesis.

### `DTS.scope_ge_odd`

```lean
theorem scope_ge_odd {n : Nat} {R : List (List Nat)} (h : IsDTS n R) (hn : n % 2 = 1) :
    10 * n + 1 ≤ scope R
```

Reading: if n is odd, every (n,4) difference triangle set has scope at least 10n + 1. This is
the paper's m(n,4) >= 10n + 1 for odd n. The other parts of Lemma 2.2 (the unused value h is
even; scope 10n forces perfect) are not stated.

### `DTS.<name>_main`, eight optimal sets and four further perfect sets

For even n (S16, S18, S20, S22, S24, S16_2333, S18_2948, S18_2950, S20_3637), for example:

```lean
theorem S16_main : IsDTS 16 S16 ∧ scope S16 = 160 ∧ IsPerfect 16 S16 ∧ sumLen S16 = 2337
```

Reading: the explicit list S16 is a (16,4) difference triangle set, its largest mark is 160,
its 160 differences are exactly 1, ..., 160, and the sum of its rulers' lengths is 2337.

For odd n (S17, S19, S21), for example:

```lean
theorem S17_main : IsDTS 17 S17 ∧ scope S17 = 171 ∧
    (diffs S17).Perm ((List.range' 1 171).erase 166) ∧ sumLen S17 = 2639
```

Reading: S17 is a (17,4) difference triangle set of scope 171, its 170 differences are
exactly the integers 1, ..., 171 other than 166 (each once), and its sum of lengths is 2639.
`List.erase` removes the single occurrence of 166 from 1, ..., 171.

The stated values of all twelve match the table of the Zenodo README (version 7):

| Lean name | n | scope | differences | sum of lengths |
|---|---|---|---|---|
| S16 | 16 | 160 | perfect | 2337 |
| S17 | 17 | 171 | 1..171 without 166 | 2639 |
| S18 | 18 | 180 | perfect | 2958 |
| S19 | 19 | 191 | 1..191 without 176 | 3290 |
| S20 | 20 | 200 | perfect | 3646 |
| S21 | 21 | 211 | 1..211 without 190 | 4022 |
| S22 | 22 | 220 | perfect | 4403 |
| S24 | 24 | 240 | perfect | 5239 |
| S16_2333 | 16 | 160 | perfect | 2333 |
| S18_2948 | 18 | 180 | perfect | 2948 |
| S18_2950 | 18 | 180 | perfect | 2950 |
| S20_3637 | 20 | 200 | perfect | 3637 |

The data: tools/gen_lean.py writes each set into DTS/Data.lean and Challenge.lean from the
Zenodo file, and refuses if the file disagrees with the table; tools/verify_dts.py checks the
same table separately. The comparison confirmed that the sets in Challenge and in DTS/Data.lean
are the same constants. The SHA-256 of each source file is in the docstring of each set and
in README.md.

### `DTS.<name>_optimal`

```lean
theorem S16_optimal : ∀ R, IsDTS 16 R → scope S16 ≤ scope R
```

Reading: no (16,4) difference triangle set has smaller scope than S16. With `S16_main`, this
says m(16,4) = 160, in the paper's notation, without defining m(n,4) as an infimum. The
quantifier ranges over every list of lists of naturals satisfying `IsDTS 16`, so it covers
every (16,4) difference triangle set in the sense of Section 1 above. For odd n the proof uses
`scope_ge_odd`, so `S17_optimal` says m(17,4) = 171.

## 3. What the statements do not say

- Nothing about the literature (that these sets or these values were not known before).
- Nothing about the search that found the sets.
- Nothing about the sum-of-lengths lower bound, about how close the four "sumlen" sets are to
  it, or about the memory limit of higher-order staircase codes.
- Nothing about n = 23 or n >= 25.

## 4. Where a fresh reader should look hardest

1. **`IsDTS` and distinctness over all rulers.** Check that `diffs` really concatenates the
   differences of every ruler (not only the first, and not one ruler at a time), so that
   `Nodup` forbids a repeat between two different rulers. Check also that `rulerDiffs` lists
   every pair i < j once (ten entries for five marks) and no pair i >= j.
2. **`IsRuler`: start at 0 and strict increase.** Check that `r.head? = some 0` forces the
   first mark to be 0, that `List.Pairwise (· < ·)` is strict (not `≤`) and covers all pairs,
   and that `length = 5` is exact. A weaker ruler condition (for example allowing a ruler not
   starting at 0, or a repeated mark) would make `_optimal` a weaker claim, and would make
   natural-number subtraction able to hide negative differences as 0.
3. **Scope, length and the `_optimal` quantifier.** Check that `rulerLen` (a `foldr max`) and
   `scope` really give the largest mark of the whole set, that `scope_ge` and `scope_ge_odd` are
   stated for every n and every R with no extra hypothesis, and that `_optimal` quantifies over
   all R with `IsDTS n R` for the same n as the set. Check that `IsPerfect` uses `10 * n` with
   the same n as `IsDTS`, and that `(List.range' 1 m).erase h` is the intended set 1..m without h.
