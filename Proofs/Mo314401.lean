import Mathlib

/-!
# Support of Matlis dual (MathOverflow 314401)

Source: https://mathoverflow.net/questions/314401 (asked 2018-11-02, tag ac.commutative-algebra).
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

> Let $(A,m)$ be a commutative noetherian local ring, $E$ the injective hull of $A/m$, and $M$ a
> finitely generated $A$-module.
>
> What is the connection between the support of $M$ and the support of the Matlis dual
> $M^* = Hom_A(M,E)$? are they the same? do they have the same Krull dimension?

## How every notion is read

* `(A, m)`: `A : Type u` with `[CommRing A] [IsNoetherianRing A] [IsLocalRing A]`,
  `m = IsLocalRing.maximalIdeal A`; the point `m ∈ Spec A` is `IsLocalRing.closedPoint A`.
* `A/m` is `IsLocalRing.ResidueField A`, viewed as an `A`-module.
* "`E` the injective hull of `A/m`": Mathlib has no injective hull, so we use its standard
  characterisation (an injective module that is an essential extension of `A/m`): we are given
  an `A`-linear `ι : A/m →ₗ[A] E` such that `E` is an injective `A`-module (`Module.Injective`),
  `ι` is injective, and `ι` is essential: every nonzero submodule of `E` meets `range ι`
  nontrivially (`IsInjectiveHullOfResidueField`). This determines `E` up to isomorphism
  over `A/m`. All three types live in one universe `u` (as `Module.Injective` requires).
* `M`: `[AddCommGroup M] [Module A M] [Module.Finite A M]`.
* `M^* = Hom_A(M,E)` is `M →ₗ[A] E`, with its natural `A`-module structure.
* "support" is `Module.support A _ ⊆ PrimeSpectrum A` (primes `p` with `X_p ≠ 0`).
* "Krull dimension" of a module is `Module.supportDim A _ = Order.krullDim (Module.support A _)`
  (valued in `WithBot ℕ∞`, equal to `⊥` for the zero module).

## The answer that is formalised (all three questions at once)

1. `Supp(M^*) = {m}` if `M ≠ 0`, and `Supp(M^*) = ∅` if `M = 0`.
2. `Supp(M^*) = Supp(M)` holds **if and only if** `Supp(M) ⊆ {m}` (i.e. `M` has finite length);
   so in general the answer is "no" (e.g. `M = A` whenever `dim A > 0`).
3. `dim M^* = dim M` holds **if and only if** `dim M ≤ 0`; so again "no" in general.
-/

universe u

namespace OMA.S_mo_314401

open IsLocalRing

/-- `ι : A/m →ₗ[A] E` exhibits `E` as an injective hull of the residue field `A/m`:
`E` is injective and `ι` is an injective essential extension. -/
def IsInjectiveHullOfResidueField {A : Type u} [CommRing A] [IsLocalRing A]
    {E : Type u} [AddCommGroup E] [Module A E] (ι : ResidueField A →ₗ[A] E) : Prop :=
  Module.Injective A E ∧ Function.Injective ι ∧
    ∀ N : Submodule A E, N ≠ ⊥ → N ⊓ LinearMap.range ι ≠ ⊥

def Statement : Prop :=
    ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      {E : Type u} [AddCommGroup E] [Module A E] (ι : ResidueField A →ₗ[A] E),
      IsInjectiveHullOfResidueField ι →
      ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
        (Nontrivial M → Module.support A (M →ₗ[A] E) = {closedPoint A}) ∧
        (Subsingleton M → Module.support A (M →ₗ[A] E) = ∅) ∧
        (Module.support A (M →ₗ[A] E) = Module.support A M ↔
          Module.support A M ⊆ {closedPoint A}) ∧
        (Module.supportDim A (M →ₗ[A] E) = Module.supportDim A M ↔
          Module.supportDim A M ≤ 0)

end OMA.S_mo_314401

namespace OMA.P_mo_314401

open OMA.S_mo_314401 IsLocalRing

/-- The maximal ideal acts as zero on the residue field. -/
lemma smul_residueField_eq_zero {A : Type u} [CommRing A] [IsLocalRing A] {r : A}
    (hr : r ∈ maximalIdeal A) (w : ResidueField A) : r • w = 0 := by
  rw [Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff r).mpr hr, zero_mul]

/-- Key lemma: a finitely generated submodule of an essential extension of the residue field
is killed by a power of the maximal ideal (Artin-Rees). -/
lemma exists_pow_smul_eq_zero {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {E : Type u} [AddCommGroup E] [Module A E] (ι : ResidueField A →ₗ[A] E)
    (hess : ∀ N : Submodule A E, N ≠ ⊥ → N ⊓ LinearMap.range ι ≠ ⊥)
    (N : Submodule A E) (hN : N.FG) :
    ∃ n : ℕ, ∀ r ∈ maximalIdeal A, ∀ y ∈ N, r ^ n • y = 0 := by
  have : Module.Finite A N := Module.Finite.iff_fg.mpr hN
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal A)
    ((LinearMap.range ι).comap N.subtype)
  have h1 := hk (k + 1) (Nat.le_succ k)
  have hIK : maximalIdeal A • ((LinearMap.range ι).comap N.subtype) = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]
    intro r hr z hz
    obtain ⟨w, hw⟩ := hz
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hw' : ι w = (z : E) := hw
    rw [Submodule.coe_smul, ← hw', ← map_smul, smul_residueField_eq_zero hr, map_zero]
    rfl
  have h2 : maximalIdeal A ^ (k + 1) • (⊤ : Submodule A N) ⊓
      ((LinearMap.range ι).comap N.subtype) = ⊥ := by
    rw [h1, Nat.add_sub_cancel_left, pow_one, eq_bot_iff, ← hIK]
    exact Submodule.smul_mono le_rfl inf_le_right
  have h3 : (maximalIdeal A ^ (k + 1) • (⊤ : Submodule A N)).map N.subtype = ⊥ := by
    by_contra hne
    apply hess _ hne
    rw [eq_bot_iff]
    rintro y ⟨⟨z, hz, rfl⟩, hy⟩
    have hz' : z ∈ maximalIdeal A ^ (k + 1) • (⊤ : Submodule A N) ⊓
        ((LinearMap.range ι).comap N.subtype) := ⟨hz, hy⟩
    rw [h2, Submodule.mem_bot] at hz'
    rw [hz', map_zero]
    exact Submodule.zero_mem _
  refine ⟨k + 1, fun r hr y hy => ?_⟩
  have h4 : r ^ (k + 1) • (⟨y, hy⟩ : N) ∈ maximalIdeal A ^ (k + 1) • (⊤ : Submodule A N) :=
    Submodule.smul_mem_smul (Ideal.pow_mem_pow hr _) Submodule.mem_top
  have h5 := Submodule.mem_map_of_mem (f := N.subtype) h4
  rw [h3, Submodule.mem_bot] at h5
  simpa using h5

/-- The support of the Matlis dual is contained in the closed point. -/
lemma support_subset {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {E : Type u} [AddCommGroup E] [Module A E] (ι : ResidueField A →ₗ[A] E)
    (hess : ∀ N : Submodule A E, N ≠ ⊥ → N ⊓ LinearMap.range ι ≠ ⊥)
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.support A (M →ₗ[A] E) ⊆ {closedPoint A} := by
  intro p hp
  rw [Set.mem_singleton_iff]
  by_contra hne
  revert hp
  rw [imp_false, Module.notMem_support_iff']
  intro φ
  have hlt : ¬ maximalIdeal A ≤ p.asIdeal := fun hle =>
    hne (PrimeSpectrum.ext (le_antisymm (le_maximalIdeal p.2.ne_top) hle))
  obtain ⟨r, hr, hrp⟩ := Set.not_subset.mp hlt
  have hfg : (LinearMap.range φ).FG := by
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map φ
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero ι hess (LinearMap.range φ) hfg
  refine ⟨r ^ n, fun h => hrp (p.2.mem_of_pow_mem n h), ?_⟩
  ext x
  rw [LinearMap.smul_apply, LinearMap.zero_apply]
  exact hn r hr (φ x) (LinearMap.mem_range_self φ x)

/-- A nontrivial module over a local ring has a nonzero map to any injective module containing
the residue field. -/
lemma exists_ne_zero {A : Type u} [CommRing A] [IsLocalRing A]
    {E : Type u} [AddCommGroup E] [Module A E] (hinj : Module.Injective A E)
    (ι : ResidueField A →ₗ[A] E) (hι : Function.Injective ι)
    (M : Type u) [AddCommGroup M] [Module A M] [Nontrivial M] :
    ∃ h : M →ₗ[A] E, h ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hfg : LinearMap.ker (LinearMap.toSpanSingleton A M x) ≤
      LinearMap.ker (ι ∘ₗ LinearMap.toSpanSingleton A (ResidueField A) 1) := by
    intro a ha
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at ha
    have ham : a ∈ maximalIdeal A := by
      by_contra hna
      have hu : IsUnit a := by
        by_contra hnu
        exact hna ((mem_maximalIdeal a).mpr hnu)
      exact hx (hu.smul_eq_zero.mp ha)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      smul_residueField_eq_zero ham, map_zero]
  obtain ⟨h, hh⟩ := hinj.out
    ((LinearMap.ker (LinearMap.toSpanSingleton A M x)).liftQ
      (LinearMap.toSpanSingleton A M x) le_rfl)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    ((LinearMap.ker (LinearMap.toSpanSingleton A M x)).liftQ _ hfg)
  refine ⟨h, fun h0 => ?_⟩
  have h1 := hh (Submodule.Quotient.mk 1)
  rw [Submodule.liftQ_apply, Submodule.liftQ_apply, h0, LinearMap.zero_apply,
    LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul] at h1
  exact one_ne_zero (hι (h1.symm.trans (map_zero ι).symm))

end OMA.P_mo_314401

theorem OMA.S_mo_314401.solution : OMA.S_mo_314401.Statement := by
  unfold OMA.S_mo_314401.Statement
  intro A _ _ _ E _ _ ι hE M _ _ _
  obtain ⟨hinj, hι, hess⟩ := hE
  have hsub : Module.support A (M →ₗ[A] E) ⊆ {IsLocalRing.closedPoint A} :=
    OMA.P_mo_314401.support_subset ι hess M
  have hnt : Nontrivial M → Module.support A (M →ₗ[A] E) = {IsLocalRing.closedPoint A} := by
    intro hM
    obtain ⟨h, hh⟩ := OMA.P_mo_314401.exists_ne_zero hinj ι hι M
    have : Nontrivial (M →ₗ[A] E) := ⟨⟨h, 0, hh⟩⟩
    exact Set.Subset.antisymm hsub
      (Set.singleton_subset_iff.mpr (IsLocalRing.closedPoint_mem_support A _))
  have hss : Subsingleton M → Module.support A (M →ₗ[A] E) = ∅ := by
    intro hM
    have : Subsingleton (M →ₗ[A] E) :=
      ⟨fun a b => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    exact Module.support_eq_empty
  refine ⟨hnt, hss, ?_, ?_⟩
  · rcases subsingleton_or_nontrivial M with hM | hM
    · rw [hss hM, Module.support_eq_empty (R := A) (M := M)]
      simp
    · rw [hnt hM]
      constructor
      · intro h
        rw [← h]
      · intro h
        exact (Set.Subset.antisymm h
          (Set.singleton_subset_iff.mpr (IsLocalRing.closedPoint_mem_support A M))).symm
  · rcases subsingleton_or_nontrivial M with hM | hM
    · have h1 : Module.supportDim A (M →ₗ[A] E) = ⊥ := by
        unfold Module.supportDim
        rw [hss hM]
        simp
      rw [h1, Module.supportDim_eq_bot_of_subsingleton]
      simp
    · have h1 : Module.supportDim A (M →ₗ[A] E) = 0 := by
        unfold Module.supportDim
        rw [hnt hM]
        exact Order.krullDim_eq_zero_of_unique
      have h2 : 0 ≤ Module.supportDim A M := by
        have : Nonempty (Module.support A M) := Module.nonempty_support_of_nontrivial.to_subtype
        exact Order.krullDim_nonneg
      rw [h1]
      exact ⟨fun h => h ▸ le_rfl, fun h => le_antisymm h2 h⟩

#print axioms OMA.S_mo_314401.solution
