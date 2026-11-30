import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Regular graphs with unimodal subdegrees

Source: https://mathoverflow.net/questions/167669/regular-graphs-with-unimodal-subdegrees-that-are-not-distance-regular
-/

namespace OMA.S_mo_167669

/-- The number of vertices at distance `i` from `x` in a finite graph. -/
noncomputable def layerSize {V : Type*} (G : SimpleGraph V) (x : V) (i : ℕ) : ℕ :=
  Nat.card {y : V // G.dist x y = i}

/-- Each vertex has a distance layer at which its subdegree sequence reaches a peak. -/
def HasUnimodalSubdegrees {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x, ∃ peak ≤ G.diam,
    (∀ i < peak, layerSize G x i ≤ layerSize G x (i + 1)) ∧
    (∀ i, peak ≤ i → i < G.diam → layerSize G x (i + 1) ≤ layerSize G x i)

/-- In a connected finite graph, distance-regularity means that the number of neighbors of
`y` in each distance layer about `x` depends only on that layer and the distance from
`x` to `y`. -/
def IsDistanceRegular {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y x' y', G.dist x y = G.dist x' y' → ∀ i : ℕ,
    Nat.card {z : V // G.Adj y z ∧ G.dist x z = i} =
      Nat.card {z : V // G.Adj y' z ∧ G.dist x' z = i}

/-- Are there families of finite connected regular graphs with unimodal subdegrees
at every vertex that fail distance-regularity? -/
def Statement : Prop :=
    ∀ N : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      N ≤ Nat.card V ∧ G.Connected ∧
      (∃ d : ℕ, ∀ x, layerSize G x 1 = d) ∧
      HasUnimodalSubdegrees G ∧ ¬ IsDistanceRegular G

end OMA.S_mo_167669

namespace OMA.P_mo_167669

open OMA.S_mo_167669

/-- The complement of the cycle on `ZMod n`. -/
def cg (n : ℕ) : SimpleGraph (ZMod n) where
  Adj x y := y - x ≠ 0 ∧ y - x ≠ 1 ∧ y - x ≠ -1
  symm := ⟨fun x y h => ⟨fun e => h.1 (by grind),
    fun e => h.2.2 (by grind), fun e => h.2.1 (by grind)⟩⟩
  loopless := ⟨fun x h => h.1 (sub_self x)⟩

lemma adj_iff (n : ℕ) (x y : ZMod n) :
    (cg n).Adj x y ↔ y - x ≠ 0 ∧ y - x ≠ 1 ∧ y - x ≠ -1 := Iff.rfl

lemma nz (N k : ℕ) (hk : 0 < k) (hk' : k < 7) : ((k : ℕ) : ZMod (N + 7)) ≠ 0 := by
  intro h
  have h' : N + 7 ∣ k := (Fin.natCast_eq_zero (a := k) (n := N + 7)).mp h
  have := Nat.le_of_dvd hk h'
  omega

lemma f1 (N : ℕ) : (1 : ZMod (N + 7)) ≠ 0 := by
  have := nz N 1 (by omega) (by omega)
  exact_mod_cast this

lemma f2 (N : ℕ) : (2 : ZMod (N + 7)) ≠ 0 := by
  have := nz N 2 (by omega) (by omega)
  exact_mod_cast this

lemma adj_of (N m : ℕ) (hm : m ≤ 3) (x y : ZMod (N + 7)) (h : y - x = (m : ZMod (N + 7)) + 2) :
    (cg (N + 7)).Adj x y := by
  refine ⟨fun e => nz N (m + 2) (by omega) (by omega) ?_,
    fun e => nz N (m + 1) (by omega) (by omega) ?_,
    fun e => nz N (m + 3) (by omega) (by omega) ?_⟩
  · push_cast
    grind
  · push_cast
    grind
  · push_cast
    grind

lemma not_adj (N : ℕ) (x y : ZMod (N + 7)) (h : ¬ (cg (N + 7)).Adj x y) :
    y - x = 0 ∨ y - x = 1 ∨ y - x = -1 := by
  rw [adj_iff] at h
  tauto

lemma exists_walk (N : ℕ) (x y : ZMod (N + 7)) :
    ∃ p : (cg (N + 7)).Walk x y, p.length ≤ 2 := by
  by_cases hadj : (cg (N + 7)).Adj x y
  · exact ⟨hadj.toWalk, by simp⟩
  · rcases not_adj N x y hadj with h | h | h
    · have : x = y := by grind
      subst this
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · have h1 : (cg (N + 7)).Adj x (x + 3) := adj_of N 1 (by omega) _ _ (by grind)
      have h2 : (cg (N + 7)).Adj y (x + 3) :=
        adj_of N 0 (by omega) _ _ (by grind)
      exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2.symm SimpleGraph.Walk.nil),
        by simp⟩
    · have h1 : (cg (N + 7)).Adj x (x + 2) := adj_of N 0 (by omega) _ _ (by grind)
      have h2 : (cg (N + 7)).Adj y (x + 2) :=
        adj_of N 1 (by omega) _ _ (by grind)
      exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2.symm SimpleGraph.Walk.nil),
        by simp⟩

lemma conn (N : ℕ) : (cg (N + 7)).Connected :=
  ⟨fun x y => (exists_walk N x y).elim fun p _ => ⟨p⟩⟩

lemma dist_le_two (N : ℕ) (x y : ZMod (N + 7)) : (cg (N + 7)).dist x y ≤ 2 := by
  obtain ⟨p, hp⟩ := exists_walk N x y
  exact (SimpleGraph.dist_le p).trans hp

lemma dist_eq_zero (N : ℕ) (x y : ZMod (N + 7)) : (cg (N + 7)).dist x y = 0 ↔ y = x := by
  rw [(conn N).dist_eq_zero_iff, eq_comm]

lemma dist_eq_two (N : ℕ) (x y : ZMod (N + 7)) :
    (cg (N + 7)).dist x y = 2 ↔ y = x + 1 ∨ y = x - 1 := by
  constructor
  · intro h
    have hadj : ¬ (cg (N + 7)).Adj x y := by
      intro hadj
      rw [← SimpleGraph.dist_eq_one_iff_adj] at hadj
      omega
    rcases not_adj N x y hadj with e | e | e
    · have : y = x := by grind
      rw [← dist_eq_zero] at this
      omega
    · left
      grind
    · right
      grind
  · intro h
    have h2 := dist_le_two N x y
    have h0 : (cg (N + 7)).dist x y ≠ 0 := by
      rw [Ne, dist_eq_zero]
      intro e
      rcases h with h | h
      · exact f1 N (by grind)
      · exact f1 N (by grind)
    have h1 : (cg (N + 7)).dist x y ≠ 1 := by
      rw [Ne, SimpleGraph.dist_eq_one_iff_adj]
      intro hadj
      rcases h with h | h
      · exact hadj.2.1 (by grind)
      · exact hadj.2.2 (by grind)
    omega

lemma layer0 (N : ℕ) (x : ZMod (N + 7)) : layerSize (cg (N + 7)) x 0 = 1 := by
  unfold layerSize
  refine (Nat.subtype_card ({x} : Finset (ZMod (N + 7))) fun z => ?_).trans
    (Finset.card_singleton x)
  rw [Finset.mem_singleton, dist_eq_zero]

lemma layer2 (N : ℕ) (x : ZMod (N + 7)) : layerSize (cg (N + 7)) x 2 = 2 := by
  unfold layerSize
  refine (Nat.subtype_card ({x + 1, x - 1} : Finset (ZMod (N + 7))) fun z => ?_).trans
    (Finset.card_pair_eq_two_iff.mpr fun e => f2 N (by grind))
  rw [Finset.mem_insert, Finset.mem_singleton, dist_eq_two]

lemma layer1 (N : ℕ) (x : ZMod (N + 7)) : layerSize (cg (N + 7)) x 1 = N + 4 := by
  unfold layerSize
  have h3 : ({x, x + 1, x - 1} : Finset (ZMod (N + 7))).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨x, x + 1, x - 1, fun e => f1 N (by grind), fun e => f1 N (by grind),
      fun e => f2 N (by grind), rfl⟩
  have hc : Fintype.card (ZMod (N + 7)) = N + 7 := by
    rw [Fintype.card_eq_nat_card, Nat.card_zmod]
  refine (Nat.subtype_card ({x, x + 1, x - 1} : Finset (ZMod (N + 7)))ᶜ fun z => ?_).trans ?_
  · rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      SimpleGraph.dist_eq_one_iff_adj, adj_iff]
    constructor
    · intro h
      refine ⟨fun e => h (Or.inl ?_), fun e => h (Or.inr (Or.inl ?_)),
        fun e => h (Or.inr (Or.inr ?_))⟩
      · grind
      · grind
      · grind
    · rintro ⟨h0, h1, h2⟩ (e | e | e)
      · exact h0 (by grind)
      · exact h1 (by grind)
      · exact h2 (by grind)
  · have e := Finset.card_compl ({x, x + 1, x - 1} : Finset (ZMod (N + 7)))
    rw [h3, hc] at e
    omega

lemma layer_ge (N : ℕ) (x : ZMod (N + 7)) (j : ℕ) : layerSize (cg (N + 7)) x (j + 3) = 0 := by
  unfold layerSize
  refine (Nat.subtype_card (∅ : Finset (ZMod (N + 7))) fun z => ?_).trans Finset.card_empty
  have h2 := dist_le_two N x z
  constructor
  · intro h
    exact absurd h (Finset.notMem_empty z)
  · intro h
    omega

lemma adj02 (N : ℕ) : (cg (N + 7)).Adj (0 : ZMod (N + 7)) 2 :=
  adj_of N 0 (by omega) _ _ (by grind)

lemma adj03 (N : ℕ) : (cg (N + 7)).Adj (0 : ZMod (N + 7)) 3 :=
  adj_of N 1 (by omega) _ _ (by grind)

lemma one_le_diam (N : ℕ) : 1 ≤ (cg (N + 7)).diam := by
  have h : (cg (N + 7)).dist (0 : ZMod (N + 7)) 2 ≤ (cg (N + 7)).diam :=
    SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp (conn N))
  rwa [SimpleGraph.dist_eq_one_iff_adj.mpr (adj02 N)] at h

lemma unimodal (N : ℕ) : HasUnimodalSubdegrees (cg (N + 7)) := by
  intro x
  refine ⟨1, one_le_diam N, ?_, ?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [layer0, layer1]
    omega
  · intro i hi _
    obtain rfl | ⟨j, rfl⟩ : i = 1 ∨ ∃ j, i = j + 2 := by
      rcases Nat.exists_eq_add_of_le hi with ⟨k, rfl⟩
      rcases k with _ | k
      · left; rfl
      · right; exact ⟨k, by omega⟩
    · rw [layer2, layer1]
      omega
    · rw [layer_ge]
      exact Nat.zero_le _

lemma not_dr (N : ℕ) : ¬ IsDistanceRegular (cg (N + 7)) := by
  intro h
  have key := h 0 2 0 3
    ((SimpleGraph.dist_eq_one_iff_adj.mpr (adj02 N)).trans
      (SimpleGraph.dist_eq_one_iff_adj.mpr (adj03 N)).symm) 2
  have e1 : Nat.card {z : ZMod (N + 7) // (cg (N + 7)).Adj 2 z ∧ (cg (N + 7)).dist 0 z = 2}
      = 1 := by
    refine (Nat.subtype_card ({-1} : Finset (ZMod (N + 7))) fun z => ?_).trans
      (Finset.card_singleton _)
    rw [Finset.mem_singleton, dist_eq_two]
    constructor
    · rintro rfl
      exact ⟨(adj_of N 1 (by omega) _ _ (by grind)).symm, Or.inr (by grind)⟩
    · rintro ⟨hadj, e | e⟩
      · exact absurd (by grind) hadj.2.2
      · grind
  have e2 : Nat.card {z : ZMod (N + 7) // (cg (N + 7)).Adj 3 z ∧ (cg (N + 7)).dist 0 z = 2}
      = 2 := by
    refine (Nat.subtype_card ({1, -1} : Finset (ZMod (N + 7))) fun z => ?_).trans
      (Finset.card_pair_eq_two_iff.mpr fun e => f2 N (by grind))
    rw [Finset.mem_insert, Finset.mem_singleton, dist_eq_two]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨(adj_of N 0 (by omega) _ _ (by grind)).symm, Or.inl (by grind)⟩
      · exact ⟨(adj_of N 2 (by omega) _ _ (by grind)).symm, Or.inr (by grind)⟩
    · rintro ⟨_, e | e⟩
      · left; grind
      · right; grind
  rw [e1, e2] at key
  omega

end OMA.P_mo_167669

theorem OMA.S_mo_167669.solution : OMA.S_mo_167669.Statement := by
  unfold OMA.S_mo_167669.Statement
  intro N
  refine ⟨ZMod (N + 7), inferInstance, OMA.P_mo_167669.cg (N + 7), ?_,
    OMA.P_mo_167669.conn N, ⟨N + 4, OMA.P_mo_167669.layer1 N⟩,
    OMA.P_mo_167669.unimodal N, OMA.P_mo_167669.not_dr N⟩
  rw [Nat.card_zmod]
  omega

#print axioms OMA.S_mo_167669.solution
