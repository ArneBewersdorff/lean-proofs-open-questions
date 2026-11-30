import Mathlib

/-!
# MathOverflow 375255: Set of discontinuities for Thomae's function in $\mathbb{R}^2$

Source: https://mathoverflow.net/questions/375255
Credit: @YevhenDiachenko0

The question concerns two functions on the unit square, defined in the two linked posts.
Part A (Spivak 3-7): `f(x,y) = 0` if `x` is irrational, `0` if `x` is rational and `y` irrational,
`1/q` if `x` is rational and `y = p/q` in lowest terms.  Part B: `f(x,y) = 1/q + 1/n` if
`(x,y) = (m/n, p/q)` is a rational pair in lowest terms, and `0` if `x` or `y` is irrational or equal to
`0` or `1`.  The asker believed both sets of discontinuity are `[0,1]^2 ∩ Q x Q`, found more points
of discontinuity with sequences, and asks what the set looks like if it is larger.  The statement
gives both sets exactly (both are larger): for A the points with rational `y`, for B the points
with at least one coordinate rational and strictly between `0` and `1`.  Conventions: lowest terms
denominators are `Rat.den`; continuity is that of the restriction to the closed unit square
(`ContinuousWithinAt` on `sq`).
-/

namespace OMA.S_mo_375255

open Classical in
/-- `1/q` when `y = p/q` is rational in lowest terms (`q > 0`), and `0` when `y` is irrational. -/
noncomputable def invDen (y : ℝ) : ℝ :=
  if h : ∃ s : ℚ, (s : ℝ) = y then 1 / (h.choose.den : ℝ) else 0

open Classical in
/-- Part A (Spivak, Calculus on Manifolds, 3-7): `0` if `x` is irrational, `0` if `x` is rational and
`y` irrational, `1/q` if `x` is rational and `y = p/q` in lowest terms. -/
noncomputable def fA (p : ℝ × ℝ) : ℝ :=
  if ∃ r : ℚ, (r : ℝ) = p.1 then invDen p.2 else 0

open Classical in
/-- Part B: `1/q + 1/n` if `(x, y) = (m/n, p/q)` with both rational, in lowest terms and strictly
between `0` and `1`; `0` if `x` or `y` is irrational or equal to `0` or `1`. -/
noncomputable def fB (p : ℝ × ℝ) : ℝ :=
  if ((∃ r : ℚ, (r : ℝ) = p.1) ∧ 0 < p.1 ∧ p.1 < 1) ∧ ((∃ s : ℚ, (s : ℝ) = p.2) ∧ 0 < p.2 ∧ p.2 < 1)
  then invDen p.2 + invDen p.1 else 0

/-- The unit square. -/
def sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

def Statement : Prop :=
    (∀ p ∈ sq, ¬ ContinuousWithinAt fA sq p ↔ ∃ s : ℚ, (s : ℝ) = p.2) ∧
    (∀ p ∈ sq, ¬ ContinuousWithinAt fB sq p ↔
      (((∃ r : ℚ, (r : ℝ) = p.1) ∧ 0 < p.1 ∧ p.1 < 1) ∨
        ((∃ s : ℚ, (s : ℝ) = p.2) ∧ 0 < p.2 ∧ p.2 < 1)))

end OMA.S_mo_375255

namespace OMA.P_mo_375255

open OMA.S_mo_375255 Filter Topology

lemma invDen_rat (s : ℚ) : invDen (s : ℝ) = 1 / (s.den : ℝ) := by
  have h : ∃ t : ℚ, (t : ℝ) = (s : ℝ) := ⟨s, rfl⟩
  unfold invDen
  rw [dif_pos h]
  have e : h.choose = s := Rat.cast_injective h.choose_spec
  rw [e]

lemma invDen_irr {y : ℝ} (h : ¬ ∃ s : ℚ, (s : ℝ) = y) : invDen y = 0 := by
  unfold invDen
  rw [dif_neg h]

lemma invDen_pos (s : ℚ) : 0 < invDen (s : ℝ) := by
  rw [invDen_rat]
  have := s.den_pos
  positivity

lemma invDen_nonneg (y : ℝ) : 0 ≤ invDen y := by
  by_cases h : ∃ s : ℚ, (s : ℝ) = y
  · obtain ⟨s, rfl⟩ := h
    exact (invDen_pos s).le
  · rw [invDen_irr h]

lemma fA_rat {p : ℝ × ℝ} (h : ∃ r : ℚ, (r : ℝ) = p.1) : fA p = invDen p.2 := by
  unfold fA
  rw [if_pos h]

lemma fA_irr {p : ℝ × ℝ} (h : ¬ ∃ r : ℚ, (r : ℝ) = p.1) : fA p = 0 := by
  unfold fA
  rw [if_neg h]

lemma fB_pos {p : ℝ × ℝ}
    (h : ((∃ r : ℚ, (r : ℝ) = p.1) ∧ 0 < p.1 ∧ p.1 < 1) ∧
      ((∃ s : ℚ, (s : ℝ) = p.2) ∧ 0 < p.2 ∧ p.2 < 1)) :
    fB p = invDen p.2 + invDen p.1 := by
  unfold fB
  rw [if_pos h]

lemma fB_neg {p : ℝ × ℝ}
    (h : ¬ (((∃ r : ℚ, (r : ℝ) = p.1) ∧ 0 < p.1 ∧ p.1 < 1) ∧
      ((∃ s : ℚ, (s : ℝ) = p.2) ∧ 0 < p.2 ∧ p.2 < 1))) :
    fB p = 0 := by
  unfold fB
  rw [if_neg h]

/-- Thomae key lemma: near any real `y₀`, every other point has small `invDen`. -/
lemma key (y₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 y₀, y ≠ y₀ → invDen y < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hcl : ∀ n : ℕ, IsClosed ((fun m : ℤ => (n : ℝ)⁻¹ * (m : ℝ)) ''
      {m : ℤ | (n : ℝ)⁻¹ * (m : ℝ) ≠ y₀}) := by
    intro n
    have hmap : IsClosedMap (fun m : ℤ => (n : ℝ)⁻¹ * (m : ℝ)) :=
      (isClosedMap_smul₀ ((n : ℝ)⁻¹)).comp Int.isClosedEmbedding_coe_real.isClosedMap
    exact hmap _ (isClosed_discrete _)
  have hcl' : IsClosed (⋃ n ∈ Finset.range (N + 1),
      ((fun m : ℤ => (n : ℝ)⁻¹ * (m : ℝ)) '' {m : ℤ | (n : ℝ)⁻¹ * (m : ℝ) ≠ y₀})) :=
    isClosed_biUnion_finset (fun n _ => hcl n)
  have hmem : y₀ ∈ (⋃ n ∈ Finset.range (N + 1),
      ((fun m : ℤ => (n : ℝ)⁻¹ * (m : ℝ)) '' {m : ℤ | (n : ℝ)⁻¹ * (m : ℝ) ≠ y₀}))ᶜ := by
    intro hy
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, exists_prop] at hy
    obtain ⟨n, -, m, hm, hm'⟩ := hy
    exact hm hm'
  filter_upwards [hcl'.isOpen_compl.mem_nhds hmem] with y hy hne
  by_cases h : ∃ s : ℚ, (s : ℝ) = y
  · obtain ⟨s, rfl⟩ := h
    rw [invDen_rat]
    have hcast : ((s.den : ℝ))⁻¹ * (s.num : ℝ) = (s : ℝ) := by
      rw [Rat.cast_def, div_eq_inv_mul]
    have hden : N < s.den := by
      by_contra hle
      apply hy
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, exists_prop]
      exact ⟨s.den, Finset.mem_range.mpr (by omega), s.num, by rw [hcast]; exact hne, hcast⟩
    have hden' : (N : ℝ) + 1 ≤ (s.den : ℝ) := by exact_mod_cast hden
    calc 1 / (s.den : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hden'
      _ < ε := hN
  · rw [invDen_irr h]
    exact hε

lemma near_rat {x₀ δ : ℝ} (h0 : 0 ≤ x₀) (h1 : x₀ ≤ 1) (hδ : 0 < δ) :
    ∃ s : ℚ, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ |(s : ℝ) - x₀| < δ := by
  have hlt : max 0 (x₀ - δ) < min 1 (x₀ + δ) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    constructor <;> constructor <;> linarith
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hlt
  rw [max_lt_iff] at hs1
  rw [lt_min_iff] at hs2
  exact ⟨s, hs1.1, hs2.1, by rw [abs_lt]; constructor <;> linarith⟩

lemma near_irr {x₀ δ : ℝ} (h0 : 0 ≤ x₀) (h1 : x₀ ≤ 1) (hδ : 0 < δ) :
    ∃ x : ℝ, (¬ ∃ s : ℚ, (s : ℝ) = x) ∧ 0 < x ∧ x < 1 ∧ |x - x₀| < δ := by
  have hlt : max 0 (x₀ - δ) < min 1 (x₀ + δ) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    constructor <;> constructor <;> linarith
  obtain ⟨x, hx, hs1, hs2⟩ := exists_irrational_btwn hlt
  rw [max_lt_iff] at hs1
  rw [lt_min_iff] at hs2
  exact ⟨x, hx, hs1.1, hs2.1, by rw [abs_lt]; constructor <;> linarith⟩

lemma mem_sq {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (a, b) ∈ sq :=
  show (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) from ⟨⟨ha0, ha1⟩, hb0, hb1⟩

lemma dist_fst {p : ℝ × ℝ} {x δ : ℝ} (hδ : 0 < δ) (hx : |x - p.1| < δ) :
    dist (x, p.2) p < δ := by
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa [Real.dist_eq] using hx, by simpa using hδ⟩

lemma dist_snd {p : ℝ × ℝ} {y δ : ℝ} (hδ : 0 < δ) (hy : |y - p.2| < δ) :
    dist (p.1, y) p < δ := by
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa using hδ, by simpa [Real.dist_eq] using hy⟩

lemma not_cont {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ δ > 0, ∃ q ∈ sq, dist q p < δ ∧ ε ≤ |f q - f p|) :
    ¬ ContinuousWithinAt f sq p := by
  intro hc
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδ, hd⟩ := hc ε hε
  obtain ⟨q, hq, hqd, hqe⟩ := h δ hδ
  have := hd hq hqd
  rw [Real.dist_eq] at this
  linarith

lemma A_cont {p : ℝ × ℝ} (hs : ¬ ∃ s : ℚ, (s : ℝ) = p.2) : ContinuousAt fA p := by
  have h0 : fA p = 0 := by
    by_cases hr : ∃ r : ℚ, (r : ℝ) = p.1
    · rw [fA_rat hr, invDen_irr hs]
    · exact fA_irr hr
  rw [ContinuousAt, h0, Metric.tendsto_nhds]
  intro ε hε
  have hk := (continuous_snd.tendsto p).eventually (key p.2 hε)
  filter_upwards [hk] with q hq
  rw [Real.dist_eq, sub_zero]
  by_cases hr : ∃ r : ℚ, (r : ℝ) = q.1
  · rw [fA_rat hr, abs_of_nonneg (invDen_nonneg _)]
    by_cases he : q.2 = p.2
    · rw [he, invDen_irr hs]
      exact hε
    · exact hq he
  · rw [fA_irr hr, abs_zero]
    exact hε

lemma A_disc {p : ℝ × ℝ} (hp : p ∈ sq) (hs : ∃ s : ℚ, (s : ℝ) = p.2) :
    ¬ ContinuousWithinAt fA sq p := by
  obtain ⟨s, hs⟩ := hs
  have hpos : 0 < invDen p.2 := by
    rw [← hs]
    exact invDen_pos s
  have hp' : (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := hp
  obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hp'
  apply not_cont hpos
  intro δ hδ
  by_cases hr : ∃ r : ℚ, (r : ℝ) = p.1
  · obtain ⟨x, hx, hx0, hx1, hxd⟩ := near_irr h10 h11 hδ
    refine ⟨(x, p.2), mem_sq hx0.le hx1.le h20 h21, dist_fst hδ hxd, ?_⟩
    have e1 : fA (x, p.2) = 0 := fA_irr (p := (x, p.2)) hx
    have e2 : fA p = invDen p.2 := fA_rat hr
    rw [e1, e2, zero_sub, abs_neg, abs_of_pos hpos]
  · obtain ⟨t, ht0, ht1, htd⟩ := near_rat h10 h11 hδ
    refine ⟨((t : ℝ), p.2), mem_sq ht0.le ht1.le h20 h21, dist_fst hδ htd, ?_⟩
    have e1 : fA ((t : ℝ), p.2) = invDen p.2 := fA_rat (p := ((t : ℝ), p.2)) ⟨t, rfl⟩
    have e2 : fA p = 0 := fA_irr hr
    rw [e1, e2, sub_zero, abs_of_pos hpos]

lemma B_cont {p : ℝ × ℝ}
    (h1 : ¬ ((∃ r : ℚ, (r : ℝ) = p.1) ∧ 0 < p.1 ∧ p.1 < 1))
    (h2 : ¬ ((∃ s : ℚ, (s : ℝ) = p.2) ∧ 0 < p.2 ∧ p.2 < 1)) : ContinuousAt fB p := by
  have h0 : fB p = 0 := fB_neg (fun hh => h1 hh.1)
  rw [ContinuousAt, h0, Metric.tendsto_nhds]
  intro ε hε
  have hk1 := (continuous_fst.tendsto p).eventually (key p.1 (half_pos hε))
  have hk2 := (continuous_snd.tendsto p).eventually (key p.2 (half_pos hε))
  filter_upwards [hk1, hk2] with q hq1 hq2
  rw [Real.dist_eq, sub_zero]
  by_cases hC : ((∃ r : ℚ, (r : ℝ) = q.1) ∧ 0 < q.1 ∧ q.1 < 1) ∧
      ((∃ s : ℚ, (s : ℝ) = q.2) ∧ 0 < q.2 ∧ q.2 < 1)
  · rw [fB_pos hC]
    have a1 : invDen q.1 < ε / 2 := hq1 (fun he => h1 (by rw [← he]; exact hC.1))
    have a2 : invDen q.2 < ε / 2 := hq2 (fun he => h2 (by rw [← he]; exact hC.2))
    have b1 := invDen_nonneg q.1
    have b2 := invDen_nonneg q.2
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [fB_neg hC, abs_zero]
    exact hε

lemma B_disc1 {p : ℝ × ℝ} (hp : p ∈ sq)
    (h : (∃ r : ℚ, (r : ℝ) = p.1) ∧ 0 < p.1 ∧ p.1 < 1) :
    ¬ ContinuousWithinAt fB sq p := by
  obtain ⟨⟨r, hr⟩, h0, h1⟩ := h
  have hpos : 0 < invDen p.1 := by
    rw [← hr]
    exact invDen_pos r
  have hp' : (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := hp
  obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hp'
  apply not_cont hpos
  intro δ hδ
  by_cases hC : ((∃ r : ℚ, (r : ℝ) = p.1) ∧ 0 < p.1 ∧ p.1 < 1) ∧
      ((∃ s : ℚ, (s : ℝ) = p.2) ∧ 0 < p.2 ∧ p.2 < 1)
  · obtain ⟨x, hx, hx0, hx1, hxd⟩ := near_irr h10 h11 hδ
    refine ⟨(x, p.2), mem_sq hx0.le hx1.le h20 h21, dist_fst hδ hxd, ?_⟩
    have e1 : fB (x, p.2) = 0 := fB_neg (p := (x, p.2)) (fun hh => hx hh.1.1)
    have e2 : fB p = invDen p.2 + invDen p.1 := fB_pos hC
    have b2 := invDen_nonneg p.2
    rw [e1, e2, zero_sub, abs_neg, abs_of_pos (by linarith)]
    linarith
  · obtain ⟨t, ht0, ht1, htd⟩ := near_rat h20 h21 hδ
    refine ⟨(p.1, (t : ℝ)), mem_sq h10 h11 ht0.le ht1.le, dist_snd hδ htd, ?_⟩
    have e1 : fB (p.1, (t : ℝ)) = invDen (t : ℝ) + invDen p.1 :=
      fB_pos (p := (p.1, (t : ℝ))) ⟨⟨⟨r, hr⟩, h0, h1⟩, ⟨⟨t, rfl⟩, ht0, ht1⟩⟩
    have e2 : fB p = 0 := fB_neg hC
    have b2 := invDen_nonneg (t : ℝ)
    rw [e1, e2, sub_zero, abs_of_pos (by linarith)]
    linarith

lemma B_disc2 {p : ℝ × ℝ} (hp : p ∈ sq)
    (h : (∃ s : ℚ, (s : ℝ) = p.2) ∧ 0 < p.2 ∧ p.2 < 1) :
    ¬ ContinuousWithinAt fB sq p := by
  obtain ⟨⟨s, hs⟩, h0, h1⟩ := h
  have hpos : 0 < invDen p.2 := by
    rw [← hs]
    exact invDen_pos s
  have hp' : (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := hp
  obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hp'
  apply not_cont hpos
  intro δ hδ
  by_cases hC : ((∃ r : ℚ, (r : ℝ) = p.1) ∧ 0 < p.1 ∧ p.1 < 1) ∧
      ((∃ s : ℚ, (s : ℝ) = p.2) ∧ 0 < p.2 ∧ p.2 < 1)
  · obtain ⟨y, hy, hy0, hy1, hyd⟩ := near_irr h20 h21 hδ
    refine ⟨(p.1, y), mem_sq h10 h11 hy0.le hy1.le, dist_snd hδ hyd, ?_⟩
    have e1 : fB (p.1, y) = 0 := fB_neg (p := (p.1, y)) (fun hh => hy hh.2.1)
    have e2 : fB p = invDen p.2 + invDen p.1 := fB_pos hC
    have b1 := invDen_nonneg p.1
    rw [e1, e2, zero_sub, abs_neg, abs_of_pos (by linarith)]
    linarith
  · obtain ⟨t, ht0, ht1, htd⟩ := near_rat h10 h11 hδ
    refine ⟨((t : ℝ), p.2), mem_sq ht0.le ht1.le h20 h21, dist_fst hδ htd, ?_⟩
    have e1 : fB ((t : ℝ), p.2) = invDen p.2 + invDen (t : ℝ) :=
      fB_pos (p := ((t : ℝ), p.2)) ⟨⟨⟨t, rfl⟩, ht0, ht1⟩, ⟨⟨s, hs⟩, h0, h1⟩⟩
    have e2 : fB p = 0 := fB_neg hC
    have b1 := invDen_nonneg (t : ℝ)
    rw [e1, e2, sub_zero, abs_of_pos (by linarith)]
    linarith

end OMA.P_mo_375255

open OMA.P_mo_375255 OMA.S_mo_375255

theorem OMA.S_mo_375255.solution : OMA.S_mo_375255.Statement := by
  unfold OMA.S_mo_375255.Statement
  refine ⟨fun p hp => ⟨fun h => ?_, fun h => A_disc hp h⟩,
    fun p hp => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hs
    exact h (A_cont hs).continuousWithinAt
  · by_contra hn
    rw [not_or] at hn
    exact h (B_cont hn.1 hn.2).continuousWithinAt
  · rcases h with h | h
    · exact B_disc1 hp h
    · exact B_disc2 hp h

#print axioms OMA.S_mo_375255.solution

/-!
## Beyond the statement

The statement speaks about the restriction of the two functions to the closed unit square. Both
functions are defined on the whole plane, and the same method gives their sets of discontinuity
there: for part A all points with rational second coordinate; for part B the points of the closed
square with a rational coordinate strictly between `0` and `1` (outside the closed square the
function of part B vanishes on a neighbourhood).
-/

namespace OMA.P_mo_375255

open OMA.S_mo_375255 Filter Topology

lemma near_rat' (x₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ s : ℚ, |(s : ℝ) - x₀| < δ := by
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show x₀ < x₀ + δ by linarith)
  exact ⟨s, by rw [abs_lt]; constructor <;> linarith⟩

lemma near_irr' (x₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : ℝ, (¬ ∃ s : ℚ, (s : ℝ) = x) ∧ |x - x₀| < δ := by
  obtain ⟨x, hx, hs1, hs2⟩ := exists_irrational_btwn (show x₀ < x₀ + δ by linarith)
  exact ⟨x, hx, by rw [abs_lt]; constructor <;> linarith⟩

lemma not_contAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ δ > 0, ∃ q, dist q p < δ ∧ ε ≤ |f q - f p|) : ¬ ContinuousAt f p := by
  intro hc
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hd⟩ := hc ε hε
  obtain ⟨q, hqd, hqe⟩ := h δ hδ
  have := hd hqd
  rw [Real.dist_eq] at this
  linarith

lemma A_disc_plane {p : ℝ × ℝ} (hs : ∃ s : ℚ, (s : ℝ) = p.2) : ¬ ContinuousAt fA p := by
  obtain ⟨s, hs⟩ := hs
  have hpos : 0 < invDen p.2 := by
    rw [← hs]
    exact invDen_pos s
  apply not_contAt hpos
  intro δ hδ
  by_cases hr : ∃ r : ℚ, (r : ℝ) = p.1
  · obtain ⟨x, hx, hxd⟩ := near_irr' p.1 hδ
    refine ⟨(x, p.2), dist_fst hδ hxd, ?_⟩
    have e1 : fA (x, p.2) = 0 := fA_irr (p := (x, p.2)) hx
    have e2 : fA p = invDen p.2 := fA_rat hr
    rw [e1, e2, zero_sub, abs_neg, abs_of_pos hpos]
  · obtain ⟨t, htd⟩ := near_rat' p.1 hδ
    refine ⟨((t : ℝ), p.2), dist_fst hδ htd, ?_⟩
    have e1 : fA ((t : ℝ), p.2) = invDen p.2 := fA_rat (p := ((t : ℝ), p.2)) ⟨t, rfl⟩
    have e2 : fA p = 0 := fA_irr hr
    rw [e1, e2, sub_zero, abs_of_pos hpos]

lemma B_cont_of_snd {p : ℝ × ℝ} (h : p.2 < 0 ∨ 1 < p.2) : ContinuousAt fB p := by
  have hev : ∀ᶠ q in 𝓝 p, fB q = 0 := by
    rcases h with h | h
    · filter_upwards [(continuous_snd.tendsto p).eventually (Iio_mem_nhds h)] with q hq
      have hq' : q.2 < 0 := hq
      exact fB_neg (fun hh => by linarith [hh.2.2.1])
    · filter_upwards [(continuous_snd.tendsto p).eventually (Ioi_mem_nhds h)] with q hq
      have hq' : 1 < q.2 := hq
      exact fB_neg (fun hh => by linarith [hh.2.2.2])
  exact (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun q hq => hq.symm)

lemma B_cont_of_fst {p : ℝ × ℝ} (h : p.1 < 0 ∨ 1 < p.1) : ContinuousAt fB p := by
  have hev : ∀ᶠ q in 𝓝 p, fB q = 0 := by
    rcases h with h | h
    · filter_upwards [(continuous_fst.tendsto p).eventually (Iio_mem_nhds h)] with q hq
      have hq' : q.1 < 0 := hq
      exact fB_neg (fun hh => by linarith [hh.1.2.1])
    · filter_upwards [(continuous_fst.tendsto p).eventually (Ioi_mem_nhds h)] with q hq
      have hq' : 1 < q.1 := hq
      exact fB_neg (fun hh => by linarith [hh.1.2.2])
  exact (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun q hq => hq.symm)

end OMA.P_mo_375255

/-- Part A on the whole plane: `fA` is discontinuous exactly at the points with rational second
coordinate. -/
theorem OMA.S_mo_375255.discontinuities_A_plane (p : ℝ × ℝ) :
    ¬ ContinuousAt fA p ↔ ∃ s : ℚ, (s : ℝ) = p.2 :=
  ⟨fun h => by
    by_contra hs
    exact h (A_cont hs), A_disc_plane⟩

/-- Part B on the whole plane: `fB` is discontinuous exactly at the points of the closed unit
square that have a rational coordinate strictly between `0` and `1`. -/
theorem OMA.S_mo_375255.discontinuities_B_plane (p : ℝ × ℝ) :
    ¬ ContinuousAt fB p ↔
      ((((∃ r : ℚ, (r : ℝ) = p.1) ∧ 0 < p.1 ∧ p.1 < 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∨
        (((∃ s : ℚ, (s : ℝ) = p.2) ∧ 0 < p.2 ∧ p.2 < 1) ∧ 0 ≤ p.1 ∧ p.1 ≤ 1)) := by
  constructor
  · intro h
    by_contra hn
    rw [not_or] at hn
    obtain ⟨hn1, hn2⟩ := hn
    apply h
    by_cases h1 : (∃ r : ℚ, (r : ℝ) = p.1) ∧ 0 < p.1 ∧ p.1 < 1
    · have h2 : p.2 < 0 ∨ 1 < p.2 := by
        by_contra hc
        rw [not_or, not_lt, not_lt] at hc
        exact hn1 ⟨h1, hc.1, hc.2⟩
      exact B_cont_of_snd h2
    · by_cases h2 : (∃ s : ℚ, (s : ℝ) = p.2) ∧ 0 < p.2 ∧ p.2 < 1
      · have h3 : p.1 < 0 ∨ 1 < p.1 := by
          by_contra hc
          rw [not_or, not_lt, not_lt] at hc
          exact hn2 ⟨h2, hc.1, hc.2⟩
        exact B_cont_of_fst h3
      · exact B_cont h1 h2
  · rintro (⟨h, h0, h1⟩ | ⟨h, h0, h1⟩) hc
    · have hp : p ∈ sq := mem_sq (a := p.1) (b := p.2) h.2.1.le h.2.2.le h0 h1
      exact B_disc1 hp h hc.continuousWithinAt
    · have hp : p ∈ sq := mem_sq (a := p.1) (b := p.2) h0 h1 h.2.1.le h.2.2.le
      exact B_disc2 hp h hc.continuousWithinAt

#print axioms OMA.S_mo_375255.discontinuities_A_plane
#print axioms OMA.S_mo_375255.discontinuities_B_plane
