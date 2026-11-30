import Mathlib

/-!
# MathOverflow 163354: The Alexander-Conway polynomial: from knots to braids?

Source: https://mathoverflow.net/questions/163354
Credit: @YevhenDiachenko0

For a fixed `n` the post asks for the existence and unicity of a map `AC_n : B_n → ℝ[z]` on the
braid group with `AC_n(1) = 1` and, for all braids `u, v` and all generators `σ_i`, the displayed
relation `AC_n(uv) = z (AC_n(u σ_i v) - AC_n(u σ_i⁻¹ v))`, said to be the Conway skein relation.
The displayed formula has `z` on the other side than the Conway skein relation
`AC(u σ_i v) - AC(u σ_i⁻¹ v) = z AC(uv)`, so the statement covers BOTH readings: it claims that for
some `n ≥ 2` there is exactly one such map for the relation as displayed, or exactly one for the
standard skein relation. (For `n ≤ 1` the group is trivial and there are no generators, so both
claims hold vacuously; that case is excluded.) Conventions: `B_n` is Artin's presentation with
generators `σ_0, …, σ_{n-2}` (the post writes `i ∈ [n]`, but `B_n` has `n - 1` generators),
`z` is the polynomial variable `X`, and no invariance under conjugation or Markov moves is
imposed, exactly as in the post. The proof file refutes the statement for every `n ≥ 2`: the
displayed relation has no solution, and the standard skein relation has several.
-/

namespace OMA.S_mo_163354

open Polynomial

/-- Artin's relations for the braid group on `n` strands, with generators indexed by
`Fin (n - 1)`: far commutation and the braid relation for neighbours. -/
def braidRels (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | ∃ i j : Fin (n - 1),
      ((i : ℕ) + 2 ≤ (j : ℕ) ∧
        r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹) ∨
      ((i : ℕ) + 1 = (j : ℕ) ∧
        r = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
          (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹)}

/-- The braid group `B_n` (Artin presentation). -/
abbrev B (n : ℕ) := PresentedGroup (braidRels n)

/-- The Artin generators of `B_n`. -/
def σ {n : ℕ} (i : Fin (n - 1)) : B n := PresentedGroup.of i

def Statement : Prop := ∃ n : ℕ, 2 ≤ n ∧
    ((∃! f : B n → ℝ[X], f 1 = 1 ∧ ∀ (u v : B n) (i : Fin (n - 1)),
        f (u * v) = X * (f (u * σ i * v) - f (u * (σ i)⁻¹ * v))) ∨
     (∃! f : B n → ℝ[X], f 1 = 1 ∧ ∀ (u v : B n) (i : Fin (n - 1)),
        f (u * σ i * v) - f (u * (σ i)⁻¹ * v) = X * f (u * v)))

end OMA.S_mo_163354

namespace OMA.P_mo_163354

open OMA.S_mo_163354 Polynomial

/-- `2 × 2` matrices over `ℝ[X]`. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ[X]

/-- The common image of all braid generators. -/
noncomputable def M : Mat := !![X, 1; 1, 0]

/-- The inverse of `M`. -/
noncomputable def Minv : Mat := !![0, 1; 1, -X]

/-- `M` as a unit of the matrix ring. -/
noncomputable def U : Matˣ :=
  ⟨M, Minv,
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma M_sub : M - Minv = (X : ℝ[X]) • (1 : Mat) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv]

lemma rels (n : ℕ) :
    ∀ r ∈ braidRels n, FreeGroup.lift (fun _ : Fin (n - 1) => U) r = 1 := by
  rintro r ⟨i, j, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ <;>
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of] <;> group

/-- The representation of `B n` sending every Artin generator to `M`. -/
noncomputable def F (n : ℕ) : B n →* Matˣ := PresentedGroup.toGroup (rels n)

lemma F_σ {n : ℕ} (i : Fin (n - 1)) : F n (σ i) = U :=
  PresentedGroup.toGroup.of (rels n)

lemma key (n : ℕ) (u v : B n) (i : Fin (n - 1)) :
    ((F n (u * σ i * v) : Matˣ) : Mat) - ((F n (u * (σ i)⁻¹ * v) : Matˣ) : Mat)
      = (X : ℝ[X]) • ((F n (u * v) : Matˣ) : Mat) := by
  have h1 : ((F n (u * σ i * v) : Matˣ) : Mat)
      = ((F n u : Matˣ) : Mat) * M * ((F n v : Matˣ) : Mat) := by
    rw [map_mul, map_mul, F_σ]; rfl
  have h2 : ((F n (u * (σ i)⁻¹ * v) : Matˣ) : Mat)
      = ((F n u : Matˣ) : Mat) * Minv * ((F n v : Matˣ) : Mat) := by
    rw [map_mul, map_mul, map_inv, F_σ]; rfl
  have h3 : ((F n (u * v) : Matˣ) : Mat)
      = ((F n u : Matˣ) : Mat) * ((F n v : Matˣ) : Mat) := by
    rw [map_mul]; rfl
  rw [h1, h2, h3, ← sub_mul, ← mul_sub, M_sub, mul_smul_comm, mul_one, smul_mul_assoc]

/-- The diagonal entries of the representation: two solutions of the skein relation. -/
noncomputable def fj (n : ℕ) (j : Fin 2) : B n → ℝ[X] :=
  fun b => ((F n b : Matˣ) : Mat) j j

lemma fj_sol (n : ℕ) (j : Fin 2) :
    fj n j 1 = 1 ∧ ∀ (u v : B n) (i : Fin (n - 1)),
      fj n j (u * σ i * v) - fj n j (u * (σ i)⁻¹ * v) = X * fj n j (u * v) := by
  refine ⟨?_, fun u v i => ?_⟩
  · simp [fj]
  · have h := congrFun (congrFun (key n u v i) j) j
    simpa only [fj, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using h

lemma fj_σ {n : ℕ} (j : Fin 2) (i : Fin (n - 1)) : fj n j (σ i) = M j j := by
  unfold fj
  rw [F_σ]
  rfl

end OMA.P_mo_163354

theorem OMA.S_mo_163354.disproof : ¬ OMA.S_mo_163354.Statement := by
  unfold OMA.S_mo_163354.Statement
  rintro ⟨n, hn, h | h⟩
  · obtain ⟨f, ⟨h1, h2⟩, -⟩ := h
    have h3 := congrArg (Polynomial.eval 0) (h2 1 1 ⟨0, by omega⟩)
    simp [h1] at h3
  · have h01 := h.unique (OMA.P_mo_163354.fj_sol n 0) (OMA.P_mo_163354.fj_sol n 1)
    have h3 := congrFun h01 (OMA.S_mo_163354.σ ⟨0, by omega⟩)
    rw [OMA.P_mo_163354.fj_σ, OMA.P_mo_163354.fj_σ] at h3
    simp [OMA.P_mo_163354.M] at h3

#print axioms OMA.S_mo_163354.disproof
