import Mathlib

/-!
# A388269: Odd numbers k for which A000005(k) >= A017665(k)

Source: https://oeis.org/A388269

Name of the entry: odd numbers k for which A000005(k) >= A017665(k), where A000005 is the number of
divisors function, and A017665 is the numerator of the abundancy ratio, sigma(k)/k.

The comment stated here: All odd terms of A001599 and of A007691 are also included in this
sequence.

`main` is that comment. A001599 is the sequence of harmonic (Ore) numbers, the n > 0 for which
sigma(n) divides n * tau(n); A007691 is the sequence of multiply-perfect numbers, the n > 0 that
divide sigma(n). Here sigma is `ArithmeticFunction.sigma 1` and tau(n) is the number of divisors,
`(Nat.divisors n).card`.

Asks left out: the next sentence of the comment (the conjecture that A001599 and A007691 each
contain only the odd term 1), and the question whether the sequence is a subsequence of A388277.

The comment is stated in the entry without proof. This is an OEIS entry, so there is no accepted
answer; it was read on 2026-11-29 UTC. The proof here is this submission's own, not taken from the
source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a388269

/-- A388269: odd k whose number of divisors is at least the numerator of sigma(k)/k. -/
def A388269 : Set ℕ :=
  {k | Odd k ∧ ((Nat.divisors k).card : ℤ) ≥ ((ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ)).num}

/-- A001599: harmonic (Ore) numbers, sigma(n) divides n * tau(n). -/
def A001599 : Set ℕ :=
  {n | 0 < n ∧ ArithmeticFunction.sigma 1 n ∣ n * (Nat.divisors n).card}

/-- A007691: multiply-perfect numbers, n divides sigma(n). -/
def A007691 : Set ℕ :=
  {n | 0 < n ∧ n ∣ ArithmeticFunction.sigma 1 n}

def Statement : Prop :=
    (∀ k ∈ A001599, Odd k → k ∈ A388269) ∧ (∀ k ∈ A007691, Odd k → k ∈ A388269)

end OMA.S_oeis_a388269

-- Problem: oeis-a388269 (odd harmonic numbers and odd multiply-perfect numbers are terms)
-- With g = gcd(sigma k, k), the numerator of sigma(k)/k is sigma(k)/g. If sigma(k) divides
-- k * tau(k), then sigma(k)/g divides tau(k). If k divides sigma(k), the numerator is
-- sigma(k)/k, which is at most tau(k) because every divisor of k is at most k.

/-- The numerator of `s / k` is at most `t` as soon as `s / gcd s k ≤ t`. -/
theorem OMA.num_le_of_quot_le (s k t : ℕ) (hk : 0 < k) (h : s / Nat.gcd s k ≤ t) :
    (((s : ℚ) / (k : ℚ)).num : ℤ) ≤ (t : ℤ) := by
  have hg : 0 < Nat.gcd s k := Nat.gcd_pos_of_pos_right s hk
  obtain ⟨a, b, hcop, hs', hk', hb⟩ : ∃ a b : ℕ, Nat.Coprime a b ∧ s = Nat.gcd s k * a ∧
      k = Nat.gcd s k * b ∧ 0 < b :=
    ⟨s / Nat.gcd s k, k / Nat.gcd s k, Nat.coprime_div_gcd_div_gcd hg,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left s k)).symm,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right s k)).symm,
      Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right s k)) hg⟩
  have ha : s / Nat.gcd s k = a := Nat.div_eq_of_eq_mul_right hg hs'
  rw [ha] at h
  have hgq : ((Nat.gcd s k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have e1 : (s : ℚ) = ((Nat.gcd s k : ℕ) : ℚ) * (a : ℚ) := by exact_mod_cast hs'
  have e2 : (k : ℚ) = ((Nat.gcd s k : ℕ) : ℚ) * (b : ℚ) := by exact_mod_cast hk'
  have hrat : (s : ℚ) / (k : ℚ) = ((a : ℤ) : ℚ) / ((b : ℤ) : ℚ) := by
    rw [e1, e2]
    push_cast
    field_simp
  rw [hrat, Rat.num_div_eq_of_coprime (by exact_mod_cast hb) (by simpa using hcop)]
  exact_mod_cast h

theorem OMA.S_oeis_a388269.solution : OMA.S_oeis_a388269.Statement := by
  unfold OMA.S_oeis_a388269.Statement
  constructor
  · rintro k ⟨hk, hdiv⟩ hodd
    refine ⟨hodd, ?_⟩
    apply OMA.num_le_of_quot_le _ _ _ hk
    set s := ArithmeticFunction.sigma 1 k with hs
    set t := (Nat.divisors k).card with ht
    have hg : 0 < Nat.gcd s k := Nat.gcd_pos_of_pos_right s hk
    have htpos : 0 < t := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk.ne'⟩
    have h1 : s / Nat.gcd s k ∣ k / Nat.gcd s k * t := by
      have h2 : s / Nat.gcd s k * Nat.gcd s k ∣ k / Nat.gcd s k * t * Nat.gcd s k := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left s k)]
        have : k / Nat.gcd s k * t * Nat.gcd s k = k * t := by
          rw [mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right s k)]
        rw [this]
        exact hdiv
      exact Nat.dvd_of_mul_dvd_mul_right hg h2
    have hcop : Nat.Coprime (s / Nat.gcd s k) (k / Nat.gcd s k) := Nat.coprime_div_gcd_div_gcd hg
    exact Nat.le_of_dvd htpos (hcop.dvd_of_dvd_mul_left h1)
  · rintro k ⟨hk, hdiv⟩ hodd
    refine ⟨hodd, ?_⟩
    apply OMA.num_le_of_quot_le _ _ _ hk
    set s := ArithmeticFunction.sigma 1 k with hs
    have hgk : Nat.gcd s k = k := Nat.gcd_eq_right hdiv
    rw [hgk]
    have hsum : s ≤ (Nat.divisors k).card * k := by
      rw [hs, ArithmeticFunction.sigma_one_apply]
      calc ∑ d ∈ Nat.divisors k, d ≤ ∑ _d ∈ Nat.divisors k, k :=
            Finset.sum_le_sum fun d hd => Nat.divisor_le hd
        _ = (Nat.divisors k).card * k := by rw [Finset.sum_const, smul_eq_mul]
    exact Nat.div_le_of_le_mul (by rwa [mul_comm] at hsum)

#print axioms OMA.S_oeis_a388269.solution

/-!
## Beyond the statement

The proof above never uses that `k` is odd. The theorems below drop the parity hypothesis: they
hold for every harmonic number and every multiply-perfect number (for instance 6, 28, 120), and
for harmonic numbers the inequality comes from a divisibility.
-/

/-- The numerator of `s / k` is `s / gcd s k`. -/
theorem OMA.num_div_eq (s k : ℕ) (hk : 0 < k) :
    ((s : ℚ) / (k : ℚ)).num = ((s / Nat.gcd s k : ℕ) : ℤ) := by
  have hg : 0 < Nat.gcd s k := Nat.gcd_pos_of_pos_right s hk
  obtain ⟨a, b, hcop, hs', hk', hb⟩ : ∃ a b : ℕ, Nat.Coprime a b ∧ s = Nat.gcd s k * a ∧
      k = Nat.gcd s k * b ∧ 0 < b :=
    ⟨s / Nat.gcd s k, k / Nat.gcd s k, Nat.coprime_div_gcd_div_gcd hg,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left s k)).symm,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right s k)).symm,
      Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right s k)) hg⟩
  have ha : s / Nat.gcd s k = a := Nat.div_eq_of_eq_mul_right hg hs'
  rw [ha]
  have hgq : ((Nat.gcd s k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have e1 : (s : ℚ) = ((Nat.gcd s k : ℕ) : ℚ) * (a : ℚ) := by exact_mod_cast hs'
  have e2 : (k : ℚ) = ((Nat.gcd s k : ℕ) : ℚ) * (b : ℚ) := by exact_mod_cast hk'
  have hrat : (s : ℚ) / (k : ℚ) = ((a : ℤ) : ℚ) / ((b : ℤ) : ℚ) := by
    rw [e1, e2]
    push_cast
    field_simp
  rw [hrat, Rat.num_div_eq_of_coprime (by exact_mod_cast hb) (by simpa using hcop)]

/-- For every harmonic number `k`, odd or even, the numerator of `σ(k)/k` divides the number of
divisors `τ(k)`. -/
theorem OMA.harmonic_num_dvd_card_divisors (k : ℕ) (hk : k ∈ OMA.S_oeis_a388269.A001599) :
    ((ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ)).num ∣ ((Nat.divisors k).card : ℤ) := by
  obtain ⟨hk, hdiv⟩ := hk
  rw [OMA.num_div_eq _ _ hk]
  apply Int.natCast_dvd_natCast.mpr
  set s := ArithmeticFunction.sigma 1 k with hs
  set t := (Nat.divisors k).card with ht
  have hg : 0 < Nat.gcd s k := Nat.gcd_pos_of_pos_right s hk
  have h1 : s / Nat.gcd s k ∣ k / Nat.gcd s k * t := by
    have h2 : s / Nat.gcd s k * Nat.gcd s k ∣ k / Nat.gcd s k * t * Nat.gcd s k := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left s k)]
      have : k / Nat.gcd s k * t * Nat.gcd s k = k * t := by
        rw [mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right s k)]
      rw [this]
      exact hdiv
    exact Nat.dvd_of_mul_dvd_mul_right hg h2
  have hcop : Nat.Coprime (s / Nat.gcd s k) (k / Nat.gcd s k) := Nat.coprime_div_gcd_div_gcd hg
  exact hcop.dvd_of_dvd_mul_left h1

/-- Every harmonic number `k`, odd or even, satisfies `τ(k) ≥` numerator of `σ(k)/k`. -/
theorem OMA.harmonic_card_divisors_ge (k : ℕ) (hk : k ∈ OMA.S_oeis_a388269.A001599) :
    ((Nat.divisors k).card : ℤ) ≥ ((ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ)).num := by
  have htpos : 0 < (Nat.divisors k).card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk.1.ne'⟩
  exact Int.le_of_dvd (by exact_mod_cast htpos) (OMA.harmonic_num_dvd_card_divisors k hk)

/-- Every multiply-perfect number `k`, odd or even, satisfies `τ(k) ≥` numerator of `σ(k)/k`. -/
theorem OMA.multiperfect_card_divisors_ge (k : ℕ) (hk : k ∈ OMA.S_oeis_a388269.A007691) :
    ((Nat.divisors k).card : ℤ) ≥ ((ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ)).num := by
  obtain ⟨hk, hdiv⟩ := hk
  apply OMA.num_le_of_quot_le _ _ _ hk
  set s := ArithmeticFunction.sigma 1 k with hs
  have hgk : Nat.gcd s k = k := Nat.gcd_eq_right hdiv
  rw [hgk]
  have hsum : s ≤ (Nat.divisors k).card * k := by
    rw [hs, ArithmeticFunction.sigma_one_apply]
    calc ∑ d ∈ Nat.divisors k, d ≤ ∑ _d ∈ Nat.divisors k, k :=
          Finset.sum_le_sum fun d hd => Nat.divisor_le hd
      _ = (Nat.divisors k).card * k := by rw [Finset.sum_const, smul_eq_mul]
  exact Nat.div_le_of_le_mul (by rwa [mul_comm] at hsum)

#print axioms OMA.harmonic_num_dvd_card_divisors
#print axioms OMA.harmonic_card_divisors_ge
#print axioms OMA.multiperfect_card_divisors_ge
