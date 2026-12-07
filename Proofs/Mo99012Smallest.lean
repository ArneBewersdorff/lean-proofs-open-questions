import Mathlib
import Proofs.Mo99012Certificates

/-!
# The smallest order of a Skolem sequence of quadruplets is 24 (for `mo-99012`)

`Proofs/Mo99012.lean` proves that every order `n` satisfies `n ≡ 0` or `1 (mod 8)` and that a
sequence of order `24` exists. This file adds that there is no sequence of order `8`, `9`, `16`
or `17`, from the search certificates in `Proofs/Mo99012Certificates.lean` and the soundness of
the checker (`sk_no_order` in `Proofs/Mo99012Checker.lean`). So `24` is the smallest order of a
nontrivial Skolem sequence of quadruplets (`smallest_order`).

The fact is not new: OEIS A284757 (F. A. C. Cariboni, 2017) records, from computer searches, that
there is no such sequence for `2 ≤ n ≤ 23` and that there are `10` for `n = 24`, up to reversal.
What is added here is a proof that the Lean kernel checks completely, with no compiled code and
only the three standard axioms. These theorems are not part of any Left to Solve submission.
-/

namespace OMA.S_mo_99012

/-- There is no Skolem sequence of quadruplets of order `8`. -/
theorem no_order_8 (s : Fin (4 * 8) → ℕ) : ¬ IsSkolemQuadruplet 8 s :=
  sk_no_order 8 (by norm_num) skR8 1 skC8_top skTop8 s

/-- There is no Skolem sequence of quadruplets of order `9`. -/
theorem no_order_9 (s : Fin (4 * 9) → ℕ) : ¬ IsSkolemQuadruplet 9 s :=
  sk_no_order 9 (by norm_num) skR9 1 skC9_top skTop9 s

/-- There is no Skolem sequence of quadruplets of order `16`. -/
theorem no_order_16 (s : Fin (4 * 16) → ℕ) : ¬ IsSkolemQuadruplet 16 s :=
  sk_no_order 16 (by norm_num) skR16 1 skC16_top skTop16 s

/-- There is no Skolem sequence of quadruplets of order `17`. -/
theorem no_order_17 (s : Fin (4 * 17) → ℕ) : ¬ IsSkolemQuadruplet 17 s :=
  sk_no_order 17 (by norm_num) skR17 1 skC17_top skTop17 s

/-- A nontrivial Skolem sequence of quadruplets has order at least `24`. -/
theorem order_ge_24 (n : ℕ) (hn : 2 ≤ n) (s : Fin (4 * n) → ℕ)
    (h : IsSkolemQuadruplet n s) : 24 ≤ n := by
  rcases order_small_cases n hn s h with rfl | rfl | rfl | rfl | h24
  · exact absurd h (no_order_8 s)
  · exact absurd h (no_order_9 s)
  · exact absurd h (no_order_16 s)
  · exact absurd h (no_order_17 s)
  · exact h24

/-- **The smallest order.** Among the orders `n ≥ 2` for which a Skolem sequence of quadruplets
exists, `24` is the least. -/
theorem smallest_order :
    IsLeast {n : ℕ | 2 ≤ n ∧ ∃ s : Fin (4 * n) → ℕ, IsSkolemQuadruplet n s} 24 :=
  ⟨⟨by norm_num, exists_order_24⟩, fun n hn => order_ge_24 n hn.1 hn.2.choose hn.2.choose_spec⟩

end OMA.S_mo_99012

#print axioms OMA.S_mo_99012.no_order_8
#print axioms OMA.S_mo_99012.no_order_9
#print axioms OMA.S_mo_99012.no_order_16
#print axioms OMA.S_mo_99012.no_order_17
#print axioms OMA.S_mo_99012.order_ge_24
#print axioms OMA.S_mo_99012.smallest_order
