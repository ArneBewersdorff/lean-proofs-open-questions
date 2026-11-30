import Mathlib

/-!
# Existence of a Skolem sequence of quadruplets

Source: https://mathoverflow.net/questions/99012

A Skolem sequence of multiplicity `s` (here `s = 4`, quadruplets) and order `n` is a sequence of
length `4 * n` over `{1, ..., n}` such that each integer `k ∈ {1, ..., n}` appears four times at
evenly spaced positions `p, p + k, p + 2k, p + 3k` (equivalently, consecutive occurrences of `k`
have `k - 1` entries between them).

The source notes that Langford sequences of quadruplets (where consecutive occurrences of `k` have
`k` entries between them, i.e., spacing `k + 1`) are known to exist for `n = 24`, and asks whether
Skolem sequences of quadruplets exist. Excluding the trivial order `n = 1` sequence `(1, 1, 1, 1)`,
the answer is yes: shifting every entry of a Langford sequence of quadruplets of order `24` by `+1`
(so differences become `2, 3, ..., 25`) and prepending `(1, 1, 1, 1)` produces an explicit Skolem
sequence of quadruplets of order `n = 25` (length `100`).

Conventions:
* Positions are `0`-indexed via `Fin (4 * n)`.
* We require `2 ≤ n` to exclude the trivial `n = 1` sequence `(1, 1, 1, 1)`.
-/

namespace OMA.S_mo_99012

/-- A sequence `s : Fin (4 * n) → ℕ` is a Skolem sequence of quadruplets of order `n` if every
entry lies in `{1, ..., n}` and, for each `k ∈ {1, ..., n}`, the set of indices `i` with `s i = k`
is a 4-term arithmetic progression `p, p + k, p + 2 * k, p + 3 * k` inside `{0, ..., 4 * n - 1}`. -/
def IsSkolemQuadruplet (n : ℕ) (s : Fin (4 * n) → ℕ) : Prop :=
  (∀ i : Fin (4 * n), 1 ≤ s i ∧ s i ≤ n) ∧
  ∀ k : ℕ, 1 ≤ k → k ≤ n →
    ∃ p : ℕ, p + 3 * k < 4 * n ∧
      ∀ i : Fin (4 * n),
        s i = k ↔ (i.val = p ∨ i.val = p + k ∨ i.val = p + 2 * k ∨ i.val = p + 3 * k)

/-- There exists a nontrivial (`n ≥ 2`) Skolem sequence of quadruplets. -/
def Statement : Prop :=
    ∃ n : ℕ, 2 ≤ n ∧ ∃ s : Fin (4 * n) → ℕ, IsSkolemQuadruplet n s

end OMA.S_mo_99012

-- Problem: mo-99012 (existence of a Skolem sequence of quadruplets)
-- An explicit sequence of order 25; each number k occupies positions p, p+k, p+2k, p+3k.

/-- A Skolem sequence of quadruplets of order 25, found by exhaustive search:
entry `i` is the number at position `i` (positions `0, ..., 99`). -/
def OMA.skolemSeq : List ℕ := [
  24, 25, 14, 10, 17, 22, 11, 12, 7, 1, 1, 1, 1, 10, 20, 7, 14, 11, 23, 12,
  16, 17, 7, 10, 24, 21, 25, 22, 11, 7, 14, 12, 5, 10, 20, 15, 16, 5, 17, 11,
  19, 23, 5, 12, 14, 18, 21, 5, 24, 22, 15, 25, 16, 8, 20, 17, 2, 13, 2, 19,
  2, 8, 2, 18, 23, 15, 9, 21, 16, 8, 13, 22, 24, 6, 20, 9, 25, 8, 19, 6,
  15, 18, 4, 13, 9, 6, 4, 23, 21, 3, 4, 6, 3, 9, 4, 3, 13, 19, 3, 18]

/-- `OMA.skolemStart.getD k 0` is the first position of `k` in `OMA.skolemSeq` (index `0` unused). -/
def OMA.skolemStart : List ℕ := [
  0, 9, 56, 89, 82, 32, 73, 8, 53, 66, 3, 6, 7,
  57, 2, 35, 20, 4, 45, 40, 14, 25, 5, 18, 0, 1]

set_option maxRecDepth 100000 in
theorem OMA.S_mo_99012.solution : OMA.S_mo_99012.Statement := by
  unfold OMA.S_mo_99012.Statement
  refine ⟨25, by norm_num, fun i => OMA.skolemSeq.getD i.val 0, ?_, ?_⟩
  · decide
  · intro k hk1 hk2
    refine ⟨OMA.skolemStart.getD k 0, ?_, ?_⟩
    · interval_cases k <;> decide
    · interval_cases k <;> decide

#print axioms OMA.S_mo_99012.solution
