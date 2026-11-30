import Mathlib

/-!
# Counting matchings in the middle levels of the Boolean lattice

Source: https://mathoverflow.net/questions/378051
Credit: @saphitv

A perfect matching pairs each `k`-subset of a `2k + 1` element ground set with a
unique containing `(k + 1)`-subset. We give a recursive enumeration for every `k`
and counts for `k = 0, 1, 2`, as the question asks for evaluations even in
specific cases. The recursion chooses a compatible upper subset for each lower
subset and removes it from the remaining pool.
-/

namespace OMA.S_mo_378051

/-- Ordered representatives of assignments from a list of left vertices to available right vertices. -/
def assignments {α β : Type} [DecidableEq β] (r : α → β → Prop) [DecidableRel r] :
    List α → Finset β → Finset (List β)
  | [], B => if B = ∅ then {[]} else ∅
  | a :: as, B => (B.filter (r a)).biUnion fun b =>
      (assignments r as (B.erase b)).image (List.cons b)

/-- All subsets of size `k`, in a fixed order. -/
def levelList (m k : ℕ) : List (Finset (Fin m)) :=
  (((List.finRange m).sublistsLen k).map List.toFinset).dedup

/-- The column choices of perfect matchings in the fixed order of the lower level. -/
def middleAssignments (k : ℕ) : Finset (List (Finset (Fin (2*k + 1)))) :=
  assignments (· ⊆ ·) (levelList (2*k + 1) k)
    ((Finset.univ : Finset (Fin (2*k + 1))).powersetCard (k + 1))

abbrev Level (m t : ℕ) := {S : Finset (Fin m) // S.card = t}

/-- A perfect matching is an inclusion-preserving bijection between the two levels. -/
abbrev Perfect (k : ℕ) :=
  {f : Level (2*k + 1) k ≃ Level (2*k + 1) (k + 1) // ∀ S, S.val ⊆ (f S).val}

def Statement : Prop :=
    (∀ k : ℕ, Nat.card (Perfect k) = (middleAssignments k).card) ∧
    Nat.card (Perfect 0) = 1 ∧ Nat.card (Perfect 1) = 2 ∧ Nat.card (Perfect 2) = 60

end OMA.S_mo_378051

-- Problem: mo-378051 (perfect matchings between the middle levels of the Boolean lattice)
-- A list lies in `assignments r as B` exactly when it is matched entrywise with `as` under `r`,
-- has no repetition, and its entries are exactly `B`. Sending a perfect matching to the list of
-- images of the lower level (in the fixed order) is therefore a bijection onto
-- `middleAssignments k`; the three counts are then evaluated by the kernel.

/-- Membership in `assignments`: the lists matched entrywise with `as` under `r`, without
repetition, whose entries are exactly the elements of `B`. -/
theorem OMA.mem_assignments {α β : Type} [DecidableEq β] (r : α → β → Prop) [DecidableRel r] :
    ∀ (as : List α) (B : Finset β) (l : List β),
      l ∈ OMA.S_mo_378051.assignments r as B ↔
        List.Forall₂ r as l ∧ l.Nodup ∧ l.toFinset = B := by
  intro as
  induction as with
  | nil =>
    intro B l
    by_cases hB : B = ∅
    · subst hB
      simp only [OMA.S_mo_378051.assignments, if_true, Finset.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨h, -, -⟩
        simpa using h
    · simp only [OMA.S_mo_378051.assignments, hB, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨h, -, h3⟩
      have hl : l = [] := by simpa using h
      subst hl
      exact hB (by simpa using h3.symm)
  | cons a as ih =>
    intro B l
    simp only [OMA.S_mo_378051.assignments, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_image, ih]
    constructor
    · rintro ⟨b, ⟨hbB, hab⟩, l', ⟨hF, hN, hT⟩, rfl⟩
      refine ⟨List.Forall₂.cons hab hF, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, hN⟩
        intro hmem
        have h1 : b ∈ l'.toFinset := List.mem_toFinset.mpr hmem
        rw [hT] at h1
        exact (Finset.notMem_erase b B) h1
      · rw [List.toFinset_cons, hT, Finset.insert_erase hbB]
    · rintro ⟨hF, hN, hT⟩
      cases hF with
      | @cons _ b _ l' hab hF' =>
        rw [List.nodup_cons] at hN
        rw [List.toFinset_cons] at hT
        refine ⟨b, ⟨?_, hab⟩, l', ⟨hF', hN.2, ?_⟩, rfl⟩
        · rw [← hT]
          exact Finset.mem_insert_self _ _
        · rw [← hT, Finset.erase_insert]
          exact fun h => hN.1 (List.mem_toFinset.mp h)

/-- `levelList m k` lists exactly the subsets of size `k`. -/
theorem OMA.mem_levelList (m k : ℕ) (S : Finset (Fin m)) :
    S ∈ OMA.S_mo_378051.levelList m k ↔ S.card = k := by
  unfold OMA.S_mo_378051.levelList
  rw [List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [List.mem_sublistsLen] at hl
    have hnd : l.Nodup := (List.nodup_finRange m).sublist hl.1
    rw [List.toFinset_card_of_nodup hnd, hl.2]
  · intro hS
    have hnd : ((List.finRange m).filter (fun x => decide (x ∈ S))).Nodup :=
      (List.nodup_finRange m).filter _
    have hfin : ((List.finRange m).filter (fun x => decide (x ∈ S))).toFinset = S := by
      ext x
      simp
    refine ⟨(List.finRange m).filter (fun x => decide (x ∈ S)), ?_, hfin⟩
    rw [List.mem_sublistsLen]
    refine ⟨List.filter_sublist, ?_⟩
    rw [← List.toFinset_card_of_nodup hnd, hfin, hS]

theorem OMA.forall₂_pmap {α β : Type} (r : α → β → Prop) (P : α → Prop) (g : ∀ a, P a → β)
    (hr : ∀ a h, r a (g a h)) :
    ∀ (L : List α) (H : ∀ a ∈ L, P a), List.Forall₂ r L (L.pmap g H) := by
  intro L
  induction L with
  | nil => intro H; exact List.Forall₂.nil
  | cons a t ih =>
    intro H
    rw [List.pmap_cons]
    exact List.Forall₂.cons (hr a _) (ih _)

/-- The list of images of the lower level under a perfect matching. -/
def OMA.rowOf (k : ℕ) (f : OMA.S_mo_378051.Perfect k) : List (Finset (Fin (2 * k + 1))) :=
  (OMA.S_mo_378051.levelList (2 * k + 1) k).pmap
    (fun S (hS : S.card = k) => (f.1 ⟨S, hS⟩).1)
    (fun S hS => (OMA.mem_levelList (2 * k + 1) k S).mp hS)

theorem OMA.rowOf_length (k : ℕ) (f : OMA.S_mo_378051.Perfect k) :
    (OMA.rowOf k f).length = (OMA.S_mo_378051.levelList (2 * k + 1) k).length := by
  simp [OMA.rowOf]

theorem OMA.rowOf_getElem (k : ℕ) (f : OMA.S_mo_378051.Perfect k) (i : ℕ)
    (hi : i < (OMA.S_mo_378051.levelList (2 * k + 1) k).length)
    (hi' : i < (OMA.rowOf k f).length) :
    (OMA.rowOf k f)[i] =
      (f.1 ⟨(OMA.S_mo_378051.levelList (2 * k + 1) k)[i],
        (OMA.mem_levelList _ _ _).mp (List.getElem_mem hi)⟩).1 := by
  simp [OMA.rowOf, List.getElem_pmap]

theorem OMA.rowOf_mem (k : ℕ) (f : OMA.S_mo_378051.Perfect k) :
    OMA.rowOf k f ∈ OMA.S_mo_378051.middleAssignments k := by
  unfold OMA.S_mo_378051.middleAssignments
  rw [OMA.mem_assignments]
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.forall₂_pmap (· ⊆ ·) (fun S : Finset (Fin (2 * k + 1)) => S.card = k)
      (fun S hS => (f.1 ⟨S, hS⟩).1) (fun S hS => f.2 ⟨S, hS⟩) _ _
  · unfold OMA.rowOf
    apply List.Nodup.pmap
    · intro a ha b hb hab
      have h1 : f.1 ⟨a, ha⟩ = f.1 ⟨b, hb⟩ := Subtype.ext hab
      have h2 := f.1.injective h1
      exact congrArg Subtype.val h2
    · exact List.nodup_dedup _
  · ext T
    rw [List.mem_toFinset, Finset.mem_powersetCard]
    unfold OMA.rowOf
    rw [List.mem_pmap]
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨Finset.subset_univ _, (f.1 ⟨S, _⟩).2⟩
    · rintro ⟨-, hT⟩
      refine ⟨(f.1.symm ⟨T, hT⟩).1, (OMA.mem_levelList _ _ _).mpr (f.1.symm ⟨T, hT⟩).2, ?_⟩
      have : f.1 ⟨(f.1.symm ⟨T, hT⟩).1, (f.1.symm ⟨T, hT⟩).2⟩ = ⟨T, hT⟩ :=
        f.1.apply_symm_apply ⟨T, hT⟩
      exact congrArg Subtype.val this

theorem OMA.rowOf_injective (k : ℕ) : Function.Injective (OMA.rowOf k) := by
  intro f g hfg
  apply Subtype.ext
  apply Equiv.ext
  intro S
  have hmem : S.1 ∈ OMA.S_mo_378051.levelList (2 * k + 1) k :=
    (OMA.mem_levelList _ _ _).mpr S.2
  obtain ⟨i, hi, hiS⟩ := List.getElem_of_mem hmem
  have hlenf : i < (OMA.rowOf k f).length := by
    rw [OMA.rowOf_length]
    exact hi
  have hleng : i < (OMA.rowOf k g).length := by
    rw [OMA.rowOf_length]
    exact hi
  have e : (OMA.rowOf k f)[i] = (OMA.rowOf k g)[i] := by
    congr 1
  rw [OMA.rowOf_getElem k f i hi hlenf, OMA.rowOf_getElem k g i hi hleng] at e
  apply Subtype.ext
  have hS : (⟨(OMA.S_mo_378051.levelList (2 * k + 1) k)[i],
      (OMA.mem_levelList _ _ _).mp (List.getElem_mem hi)⟩ :
      OMA.S_mo_378051.Level (2 * k + 1) k) = S := Subtype.ext hiS
  rw [hS] at e
  exact e

theorem OMA.rowOf_surjective (k : ℕ) (l : List (Finset (Fin (2 * k + 1))))
    (hl : l ∈ OMA.S_mo_378051.middleAssignments k) : ∃ f, OMA.rowOf k f = l := by
  unfold OMA.S_mo_378051.middleAssignments at hl
  rw [OMA.mem_assignments] at hl
  obtain ⟨hF, hN, hT⟩ := hl
  have hlen : (OMA.S_mo_378051.levelList (2 * k + 1) k).length = l.length := hF.length_eq
  have hLnd : (OMA.S_mo_378051.levelList (2 * k + 1) k).Nodup := List.nodup_dedup _
  have hcardl : ∀ (i : ℕ) (hi : i < l.length), (l[i]).card = k + 1 := by
    intro i hi
    have h1 : l[i] ∈ l.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
    rw [hT, Finset.mem_powersetCard] at h1
    exact h1.2
  have hidx : ∀ S : OMA.S_mo_378051.Level (2 * k + 1) k,
      (OMA.S_mo_378051.levelList (2 * k + 1) k).idxOf S.1 < l.length := by
    intro S
    rw [← hlen]
    exact List.idxOf_lt_length_of_mem ((OMA.mem_levelList _ _ _).mpr S.2)
  let g : OMA.S_mo_378051.Level (2 * k + 1) k → OMA.S_mo_378051.Level (2 * k + 1) (k + 1) :=
    fun S => ⟨l[(OMA.S_mo_378051.levelList (2 * k + 1) k).idxOf S.1]'(hidx S), hcardl _ _⟩
  have hginj : Function.Injective g := by
    intro S S' h
    have h1 : l[(OMA.S_mo_378051.levelList (2 * k + 1) k).idxOf S.1]'(hidx S) =
        l[(OMA.S_mo_378051.levelList (2 * k + 1) k).idxOf S'.1]'(hidx S') :=
      congrArg Subtype.val h
    have h2 := (List.Nodup.getElem_inj_iff hN).mp h1
    apply Subtype.ext
    have hm : S.1 ∈ OMA.S_mo_378051.levelList (2 * k + 1) k := (OMA.mem_levelList _ _ _).mpr S.2
    have hm' : S'.1 ∈ OMA.S_mo_378051.levelList (2 * k + 1) k :=
      (OMA.mem_levelList _ _ _).mpr S'.2
    exact (List.idxOf_inj hm).mp h2
  have hcard : Fintype.card (OMA.S_mo_378051.Level (2 * k + 1) k) =
      Fintype.card (OMA.S_mo_378051.Level (2 * k + 1) (k + 1)) := by
    rw [Fintype.card_finset_len, Fintype.card_finset_len, Fintype.card_fin]
    exact (Nat.choose_symm_half k).symm
  have hgbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard⟩
  have hsub : ∀ S, S.1 ⊆ (Equiv.ofBijective g hgbij S).1 := by
    intro S
    show S.1 ⊆ l[(OMA.S_mo_378051.levelList (2 * k + 1) k).idxOf S.1]'(hidx S)
    have hi : (OMA.S_mo_378051.levelList (2 * k + 1) k).idxOf S.1 <
        (OMA.S_mo_378051.levelList (2 * k + 1) k).length := by
      rw [hlen]
      exact hidx S
    have h1 := (List.forall₂_iff_get.mp hF).2
      ((OMA.S_mo_378051.levelList (2 * k + 1) k).idxOf S.1) hi (hidx S)
    simp only [List.get_eq_getElem] at h1
    rwa [List.getElem_idxOf hi] at h1
  refine ⟨⟨Equiv.ofBijective g hgbij, hsub⟩, ?_⟩
  apply List.ext_getElem
  · rw [OMA.rowOf_length]
    exact hlen
  · intro i h1 h2
    have hi : i < (OMA.S_mo_378051.levelList (2 * k + 1) k).length := by
      rw [hlen]
      exact h2
    rw [OMA.rowOf_getElem k _ i hi h1]
    show l[(OMA.S_mo_378051.levelList (2 * k + 1) k).idxOf
      ((OMA.S_mo_378051.levelList (2 * k + 1) k)[i])]'_ = l[i]
    congr 1
    exact List.Nodup.idxOf_getElem hLnd i hi

theorem OMA.card_perfect (k : ℕ) :
    Nat.card (OMA.S_mo_378051.Perfect k) = (OMA.S_mo_378051.middleAssignments k).card := by
  have hbij : Function.Bijective
      (fun f : OMA.S_mo_378051.Perfect k =>
        (⟨OMA.rowOf k f, OMA.rowOf_mem k f⟩ : {l // l ∈ OMA.S_mo_378051.middleAssignments k})) := by
    constructor
    · intro f g h
      exact OMA.rowOf_injective k (congrArg Subtype.val h)
    · rintro ⟨l, hl⟩
      obtain ⟨f, hf⟩ := OMA.rowOf_surjective k l hl
      exact ⟨f, Subtype.ext hf⟩
  rw [Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_coe]

set_option maxRecDepth 100000 in
theorem OMA.count_zero : (OMA.S_mo_378051.middleAssignments 0).card = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.count_one : (OMA.S_mo_378051.middleAssignments 1).card = 2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.count_two : (OMA.S_mo_378051.middleAssignments 2).card = 60 := by decide +kernel

theorem OMA.S_mo_378051.solution : OMA.S_mo_378051.Statement := by
  unfold OMA.S_mo_378051.Statement
  refine ⟨OMA.card_perfect, ?_, ?_, ?_⟩
  · rw [OMA.card_perfect, OMA.count_zero]
  · rw [OMA.card_perfect, OMA.count_one]
  · rw [OMA.card_perfect, OMA.count_two]

#print axioms OMA.S_mo_378051.solution
