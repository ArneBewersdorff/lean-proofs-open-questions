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

/-- A Skolem sequence of quadruplets of order 25, found by a computer search:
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

/-!
## Beyond the statement: which orders are possible

The statement only asks for some order `n ≥ 2`, and the solution above gives order `25`. This
section adds two facts:

* `order_mod_eight`: every order `n` of such a sequence satisfies `n ≡ 0` or `1 (mod 8)`;
* `exists_order_24`: a sequence of order `24` exists.

Together they leave only the orders `8`, `9`, `16` and `17` below `24` (`order_small_cases`).
These four orders are excluded in `Proofs/Mo99012Smallest.lean`, from search certificates that
the Lean kernel checks (`Proofs/Mo99012Checker.lean`, `Proofs/Mo99012Certificates.lean`). So `24`
is the smallest order; this is the theorem `smallest_order` there.

These additions are not part of any Left to Solve submission, and they are not new mathematics.
The numbers of such sequences are OEIS A284757 (F. A. C. Cariboni, 2017): none for `2 ≤ n ≤ 23`,
`10` for `n = 24` and `55` for `n = 25`, up to reversal, found by computer. The same entry records
the congruence (M. Alekseyev, 2023). What is added here is the Lean proof of the congruence, the
kernel check of one sequence of order `24` and, in the three files named above, a search for the
orders `8`, `9`, `16` and `17` that the kernel checks.
-/

/-! ## The necessary condition

A Skolem sequence of quadruplets of order `n` can exist only if `n ≡ 0` or `1 (mod 8)`.

Proof idea. Give every position `i` a weight `w i = ±1` and add the weights over all `4 * n`
positions in two ways: position by position, and number by number.

* With `w i = (-1) ^ i` the total over all positions is `0`. An odd `k` contributes `0`, an even
  `k` contributes `4 * w (p k)`. So the weights `w (p k)` of the even `k` add up to `0`; they are
  `n / 2` values `±1`, hence `n / 2` is even.
* With `w i = 1` for `i % 4 < 2` and `w i = -1` otherwise the total is again `0`. A `k` that is
  not divisible by `4` contributes `0`, a `k` divisible by `4` contributes `4 * w (p k)`. So
  `n / 4` is even.

Both together give `n % 8 = 0` or `n % 8 = 1`. -/

namespace OMA.S_mo_99012

open Finset

/-- Weight `+1` on even positions and `-1` on odd positions. -/
def wA (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

/-- Weight `+1` on positions `0, 1 (mod 4)` and `-1` on positions `2, 3 (mod 4)`. -/
def wB (i : ℕ) : ℤ := if i % 4 < 2 then 1 else -1

/-- A sum of values `±1` has the same parity as the number of terms. -/
lemma sum_pm_one_parity (T : Finset ℕ) (f : ℕ → ℤ) (hf : ∀ k ∈ T, f k = 1 ∨ f k = -1) :
    (∑ k ∈ T, f k) % 2 = (T.card : ℤ) % 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a T)
    have h2 := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    push_cast
    rcases h1 with h | h <;> rw [h] <;> omega

/-- Summing `if i = a then w i else 0` over all positions picks out `w a`. -/
lemma sum_single (N a : ℕ) (ha : a < N) (w : ℕ → ℤ) :
    ∑ i : Fin N, (if i.val = a then w i.val else 0) = w a := by
  rw [Finset.sum_eq_single (⟨a, ha⟩ : Fin N)]
  · simp
  · intro b _ hb
    have : b.val ≠ a := fun h => hb (Fin.ext h)
    simp [this]
  · simp

/-- Double counting: the total weight of all positions is the sum, over the numbers `k`, of the
weights of the four positions of `k`. -/
lemma sum_weights (n : ℕ) (s : Fin (4 * n) → ℕ) (p : ℕ → ℕ)
    (hs : ∀ i : Fin (4 * n), 1 ≤ s i ∧ s i ≤ n)
    (hp : ∀ k : ℕ, 1 ≤ k → k ≤ n → p k + 3 * k < 4 * n ∧ ∀ i : Fin (4 * n),
      s i = k ↔ (i.val = p k ∨ i.val = p k + k ∨ i.val = p k + 2 * k ∨ i.val = p k + 3 * k))
    (w : ℕ → ℤ) :
    ∑ i : Fin (4 * n), w i.val =
      ∑ k ∈ Ioc 0 n, (w (p k) + w (p k + k) + w (p k + 2 * k) + w (p k + 3 * k)) := by
  have hmaps : ∀ i ∈ (univ : Finset (Fin (4 * n))), s i ∈ Ioc 0 n := by
    intro i _
    have := hs i
    simp only [mem_Ioc]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := mem_Ioc.mp hk
  obtain ⟨hlt, hiff⟩ := hp k (by omega) hk'.2
  rw [Finset.sum_filter]
  have hpt : ∀ i : Fin (4 * n), (if s i = k then w i.val else 0) =
      (if i.val = p k then w i.val else 0) + (if i.val = p k + k then w i.val else 0) +
      (if i.val = p k + 2 * k then w i.val else 0) +
      (if i.val = p k + 3 * k then w i.val else 0) := by
    intro i
    rw [if_congr (hiff i) rfl rfl]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun i _ => hpt i)]
  simp only [Finset.sum_add_distrib]
  rw [sum_single _ _ (by omega) w, sum_single _ _ (by omega) w, sum_single _ _ (by omega) w,
    sum_single _ _ hlt w]

/-- If the weight `w` takes values `±1`, has total `0` over all positions, and the four positions
of a number `k` have total weight `4 * w (p k)` when `d ∣ k` and `0` otherwise, then `n / d` is
even. -/
lemma div_even (n : ℕ) (s : Fin (4 * n) → ℕ) (p : ℕ → ℕ)
    (hs : ∀ i : Fin (4 * n), 1 ≤ s i ∧ s i ≤ n)
    (hp : ∀ k : ℕ, 1 ≤ k → k ≤ n → p k + 3 * k < 4 * n ∧ ∀ i : Fin (4 * n),
      s i = k ↔ (i.val = p k ∨ i.val = p k + k ∨ i.val = p k + 2 * k ∨ i.val = p k + 3 * k))
    (w : ℕ → ℤ) (d : ℕ)
    (hzero : ∑ i : Fin (4 * n), w i.val = 0)
    (hfour : ∀ q k : ℕ, w q + w (q + k) + w (q + 2 * k) + w (q + 3 * k) =
      if d ∣ k then 4 * w q else 0)
    (hpm : ∀ i, w i = 1 ∨ w i = -1) :
    (n / d) % 2 = 0 := by
  have h1 := sum_weights n s p hs hp w
  rw [hzero] at h1
  have h2 : ∑ k ∈ Ioc 0 n, (w (p k) + w (p k + k) + w (p k + 2 * k) + w (p k + 3 * k)) =
      4 * ∑ k ∈ (Ioc 0 n).filter (fun k => d ∣ k), w (p k) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun k _ => hfour (p k) k)
  rw [h2] at h1
  have h3 := sum_pm_one_parity ((Ioc 0 n).filter (fun k => d ∣ k)) (fun k => w (p k))
    (fun k _ => hpm (p k))
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h3
  have h4 : (∑ k ∈ (Ioc 0 n).filter (fun k => d ∣ k), w (p k)) = 0 := by omega
  rw [h4] at h3
  omega

lemma wA_total (n : ℕ) : ∑ i : Fin (4 * n), wA i.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => wA i) (4 * n)]
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    unfold wA
    split_ifs <;> omega

lemma wB_total (n : ℕ) : ∑ i : Fin (4 * n), wB i.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => wB i) (4 * n)]
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    unfold wB
    split_ifs <;> omega

lemma wA_four (q k : ℕ) : wA q + wA (q + k) + wA (q + 2 * k) + wA (q + 3 * k) =
    if 2 ∣ k then 4 * wA q else 0 := by
  unfold wA
  split_ifs <;> omega

lemma wB_four (q k : ℕ) : wB q + wB (q + k) + wB (q + 2 * k) + wB (q + 3 * k) =
    if 4 ∣ k then 4 * wB q else 0 := by
  unfold wB
  split_ifs <;> omega

/-- **Necessary condition.** A Skolem sequence of quadruplets of order `n` exists only if
`n ≡ 0` or `1 (mod 8)`. -/
theorem order_mod_eight (n : ℕ) (s : Fin (4 * n) → ℕ) (h : IsSkolemQuadruplet n s) :
    n % 8 = 0 ∨ n % 8 = 1 := by
  obtain ⟨hs, hex⟩ := h
  choose! p hp using hex
  have hA := div_even n s p hs hp wA 2 (wA_total n) wA_four
    (fun i => by unfold wA; split_ifs <;> simp)
  have hB := div_even n s p hs hp wB 4 (wB_total n) wB_four
    (fun i => by unfold wB; split_ifs <;> simp)
  omega

/-! ## A sequence of order 24

The order `25` of the solution above is not the smallest one. The sequence below has order `24`.
It was found by a computer search (exact cover, dancing links) and turned out to be the reversal of
the first of the ten sequences listed in OEIS A284757. Its four `1`s are in the middle of the
sequence, so it is not obtained from a Langford sequence of quadruplets by shifting. -/

/-- A Skolem sequence of quadruplets of order 24: entry `i` is the number at position `i`
(positions `0, ..., 95`). -/
def skolemSeq24 : List ℕ := [
  23, 24, 2, 4, 2, 21, 2, 4, 2, 5, 17, 4, 8, 22, 5, 4, 18, 14, 15, 5,
  8, 11, 20, 23, 5, 24, 21, 17, 8, 12, 10, 14, 11, 15, 18, 22, 8, 19, 13, 16,
  10, 12, 20, 11, 17, 14, 23, 21, 15, 24, 10, 13, 18, 12, 11, 16, 19, 22, 9, 14,
  10, 17, 20, 15, 13, 12, 6, 9, 21, 23, 18, 16, 6, 24, 7, 19, 9, 13, 6, 22,
  3, 7, 20, 3, 6, 9, 3, 16, 7, 3, 1, 1, 1, 1, 19, 7]

/-- `skolemStart24.getD k 0` is the first position of `k` in `skolemSeq24` (index `0` unused). -/
def skolemStart24 : List ℕ := [
  0, 90, 2, 80, 3, 9, 66, 74, 12, 58, 30, 21, 29,
  38, 17, 18, 39, 10, 16, 37, 22, 5, 13, 0, 1]

set_option maxRecDepth 100000 in
/-- A Skolem sequence of quadruplets of order 24 exists. -/
theorem exists_order_24 : ∃ s : Fin (4 * 24) → ℕ, IsSkolemQuadruplet 24 s := by
  refine ⟨fun i => skolemSeq24.getD i.val 0, ?_, ?_⟩
  · decide
  · intro k hk1 hk2
    refine ⟨skolemStart24.getD k 0, ?_, ?_⟩
    · interval_cases k <;> decide
    · interval_cases k <;> decide

/-- What the congruence gives about the smallest order: a nontrivial Skolem sequence of
quadruplets has order `8`, `9`, `16`, `17`, or at least `24`. The four small orders are ruled out
in `Proofs/Mo99012Smallest.lean` (`order_ge_24`), which uses this theorem. -/
theorem order_small_cases (n : ℕ) (hn : 2 ≤ n) (s : Fin (4 * n) → ℕ)
    (h : IsSkolemQuadruplet n s) : n = 8 ∨ n = 9 ∨ n = 16 ∨ n = 17 ∨ 24 ≤ n := by
  have := order_mod_eight n s h
  omega

end OMA.S_mo_99012

#print axioms OMA.S_mo_99012.solution
#print axioms OMA.S_mo_99012.order_mod_eight
#print axioms OMA.S_mo_99012.exists_order_24
#print axioms OMA.S_mo_99012.order_small_cases
