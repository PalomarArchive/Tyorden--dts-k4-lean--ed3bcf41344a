module

public import Mathlib

@[expose] public section

/-!
# Difference triangle sets with five marks per ruler: definitions

A ruler is a list of naturals. An (n,4) difference triangle set is a list of `n` rulers, each a
strictly increasing list of five naturals starting at `0`, such that the `10n` differences
`x_j - x_i` (`i < j`, same ruler), taken over all rulers, are pairwise distinct.
-/

namespace DTS

-- BEGIN CHALLENGE DEFINITIONS (tools/gen_lean.py copies this block into Challenge.lean word for word)

/-- The differences `y - x` of a ruler, for every mark `x` and every mark `y` that comes after
`x` in the list. For a ruler of five marks this is a list of ten numbers. -/
def rulerDiffs : List Nat → List Nat
  | [] => []
  | x :: xs => xs.map (fun y => y - x) ++ rulerDiffs xs

/-- All differences of all rulers, as one list (with repetitions, if any). -/
def diffs : List (List Nat) → List Nat
  | [] => []
  | r :: R => rulerDiffs r ++ diffs R

/-- The length of a ruler: its largest mark (`0` for an empty ruler). -/
def rulerLen (r : List Nat) : Nat := r.foldr max 0

/-- The scope of a set of rulers: its largest mark. -/
def scope : List (List Nat) → Nat
  | [] => 0
  | r :: R => max (rulerLen r) (scope R)

/-- The sum of lengths: the sum over the rulers of their largest marks. -/
def sumLen : List (List Nat) → Nat
  | [] => 0
  | r :: R => rulerLen r + sumLen R

/-- A ruler with five marks: exactly five naturals, the first is `0`, strictly increasing. -/
def IsRuler (r : List Nat) : Prop :=
  r.length = 5 ∧ r.head? = some 0 ∧ r.Pairwise (· < ·)

/-- `R` is an (n,4) difference triangle set: `n` rulers of five marks each, and all `10n`
differences pairwise distinct. -/
def IsDTS (n : Nat) (R : List (List Nat)) : Prop :=
  R.length = n ∧ (∀ r ∈ R, IsRuler r) ∧ (diffs R).Nodup

/-- `R` is perfect: its differences are exactly `1, 2, ..., 10n`, each once
(the list of differences is a permutation of `1, ..., 10n`). -/
def IsPerfect (n : Nat) (R : List (List Nat)) : Prop :=
  (diffs R).Perm (List.range' 1 (10 * n))

-- END CHALLENGE DEFINITIONS

instance (r : List Nat) : Decidable (IsRuler r) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Insert `x` into a list sorted in increasing order (used only by the checks). -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertNat x ys

/-- Insertion sort on lists of naturals (used only by the checks). -/
def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

theorem insertNat_perm (x : Nat) (l : List Nat) : (insertNat x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold insertNat
    split
    · exact .refl _
    · exact (ih.cons y).trans (List.Perm.swap _ _ _)

theorem sortNat_perm (l : List Nat) : (sortNat l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insertNat_perm x _).trans (ih.cons x)

/-- The differences sorted into increasing order; used only by the checks. -/
def sortedDiffs (R : List (List Nat)) : List Nat := sortNat (diffs R)

theorem perm_of_sortedDiffs_eq {R : List (List Nat)} {L : List Nat}
    (h : sortedDiffs R = L) : (diffs R).Perm L := by
  rw [← h]; exact (sortNat_perm _).symm

theorem isDTS_of_perm {n : Nat} {R : List (List Nat)} {L : List Nat}
    (hR : R.length = n ∧ ∀ r ∈ R, IsRuler r) (hp : (diffs R).Perm L) (hL : L.Nodup) :
    IsDTS n R :=
  ⟨hR.1, hR.2, hp.nodup_iff.mpr hL⟩

end DTS
