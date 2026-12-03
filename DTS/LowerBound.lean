module

public import DTS.Defs

@[expose] public section

/-!
# The scope lower bounds

* `scope_ge`: every (n,4) difference triangle set has scope at least `10n`.
  Its `10n` differences are distinct, positive and at most the scope.
* `scope_ge_odd`: if `n` is odd, the scope is at least `10n + 1`.
  If the scope were `10n`, the differences would be exactly `1, ..., 10n`, which contain `5n`
  odd numbers, an odd count; but each ruler has an even number of odd differences
  (their sum is congruent mod 2 to the sum of all ten differences, `-4a - 2b + 2d + 4e`).
-/

namespace DTS

/-- The number of odd entries of a list. -/
def oddCount (l : List Nat) : Nat := (l.map (· % 2)).sum

theorem oddCount_append (l m : List Nat) : oddCount (l ++ m) = oddCount l + oddCount m := by
  simp [oddCount]

theorem oddCount_perm {l m : List Nat} (h : l.Perm m) : oddCount l = oddCount m :=
  (h.map _).sum_eq

theorem oddCount_range' (m s : Nat) : oddCount (List.range' s (2 * m)) = m := by
  induction m generalizing s with
  | zero => simp [oddCount]
  | succ m ih =>
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [e, List.range'_succ, List.range'_succ]
    have := ih (s + 1 + 1)
    simp only [oddCount, List.map_cons, List.sum_cons] at this ⊢
    omega

/-- The facts about one ruler of five marks used by both bounds. -/
theorem ruler_facts {r : List Nat} (h : IsRuler r) :
    (rulerDiffs r).length = 10 ∧ (∀ d ∈ rulerDiffs r, 1 ≤ d ∧ d ≤ rulerLen r) ∧
      oddCount (rulerDiffs r) % 2 = 0 := by
  obtain ⟨hl, hh, hp⟩ := h
  match r, hl, hh, hp with
  | [a, b, c, d, e], _, hh, hp =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hp
    obtain ⟨⟨hab, -, -, -⟩, ⟨hbc, -, -⟩, ⟨hcd, -⟩, hde, -⟩ := hp
    -- Write the marks as a, a+p, a+p+q, ... so that every difference is a sum of gaps.
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hab.le
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hbc.le
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hcd.le
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hde.le
    refine ⟨rfl, ?_, ?_⟩
    · -- The ten differences are p, p+q, p+q+s, p+q+s+t, q, q+s, q+s+t, s, s+t, t.
      intro x hx
      simp only [rulerDiffs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, Nat.add_assoc, Nat.add_sub_add_left,
        Nat.add_sub_cancel_left] at hx
      simp only [rulerLen, List.foldr_cons, List.foldr_nil]
      omega
    · simp only [oddCount, rulerDiffs, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.sum_cons, List.sum_nil, Nat.add_assoc, Nat.add_sub_add_left,
        Nat.add_sub_cancel_left]
      simp only [Nat.add_mod p, Nat.add_mod q, Nat.add_mod s]
      have hp := Nat.mod_lt p (by decide : 2 > 0)
      have hq := Nat.mod_lt q (by decide : 2 > 0)
      have hs := Nat.mod_lt s (by decide : 2 > 0)
      have ht := Nat.mod_lt t (by decide : 2 > 0)
      generalize p % 2 = P at *
      generalize q % 2 = Q at *
      generalize s % 2 = S at *
      generalize t % 2 = T at *
      interval_cases P <;> interval_cases Q <;> interval_cases S <;> interval_cases T <;> rfl

theorem diffs_length {R : List (List Nat)} (h : ∀ r ∈ R, IsRuler r) :
    (diffs R).length = 10 * R.length := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [diffs, List.length_append, (ruler_facts h.1).1, ih h.2, List.length_cons]
    omega

theorem mem_diffs_bounds {R : List (List Nat)} (h : ∀ r ∈ R, IsRuler r) {x : Nat}
    (hx : x ∈ diffs R) : 1 ≤ x ∧ x ≤ scope R := by
  induction R with
  | nil => simp [diffs] at hx
  | cons r R ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [diffs, List.mem_append] at hx
    simp only [scope]
    rcases hx with hx | hx
    · have := (ruler_facts h.1).2.1 x hx; omega
    · have := ih h.2 hx; omega

theorem oddCount_diffs {R : List (List Nat)} (h : ∀ r ∈ R, IsRuler r) :
    oddCount (diffs R) % 2 = 0 := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have h1 := (ruler_facts h.1).2.2
    have h2 := ih h.2
    simp only [diffs, oddCount_append]
    omega

/-- If the scope is at most `m`, the differences form a sub-permutation of `1, ..., m`. -/
theorem diffs_subperm {n : Nat} {R : List (List Nat)} (h : IsDTS n R) {m : Nat}
    (hm : scope R ≤ m) : (diffs R).Subperm (List.range' 1 m) := by
  obtain ⟨_, hr, hnd⟩ := h
  refine hnd.subperm fun x hx => ?_
  have := mem_diffs_bounds hr hx
  rw [List.mem_range'_1]; omega

/-- **Lower bound.** Every (n,4) difference triangle set has scope at least `10n`. -/
theorem scope_ge {n : Nat} {R : List (List Nat)} (h : IsDTS n R) : 10 * n ≤ scope R := by
  have := (diffs_subperm h le_rfl).length_le
  rw [diffs_length h.2.1, h.1, List.length_range'] at this
  exact this

/-- **Lower bound, odd n.** If `n` is odd, every (n,4) difference triangle set has scope at
least `10n + 1`. -/
theorem scope_ge_odd {n : Nat} {R : List (List Nat)} (h : IsDTS n R) (hn : n % 2 = 1) :
    10 * n + 1 ≤ scope R := by
  have h10 := scope_ge h
  by_contra hlt
  have hperm : (diffs R).Perm (List.range' 1 (10 * n)) := by
    refine (diffs_subperm h (m := 10 * n) (by omega)).perm_of_length_le ?_
    rw [diffs_length h.2.1, h.1, List.length_range']
  have hc := oddCount_perm hperm
  rw [show 10 * n = 2 * (5 * n) by omega, oddCount_range'] at hc
  have := oddCount_diffs h.2.1
  omega

end DTS
