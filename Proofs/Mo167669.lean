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

/-!
## Beyond the statement: arbitrarily large diameter

The examples above have diameter 2. The graphs below, a cycle of odd length `n = 2 * m + 1` in
which every vertex is replaced by a pair of adjacent twins, are connected, regular of degree 5,
have subdegrees `1, 5, 4, …, 4` (with `m - 1` fours) at every vertex, diameter at least `m`, and are not
distance-regular.
-/

namespace OMA.P2_mo_167669

open OMA.S_mo_167669

/-- Distance between `a` and `b` on a cycle of length `n` (for `a, b < n`). -/
def cd (n a b : ℕ) : ℕ := min (a - b + (b - a)) (n - (a - b + (b - a)))

/-- The cycle of length `n` with every vertex replaced by a pair of adjacent twins. -/
def tg (n : ℕ) : SimpleGraph (Fin n × Bool) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ cd n x.1 y.1 = 1
  symm := ⟨fun x y h => by
    rcases h with h | h
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · right
      unfold cd at h ⊢
      omega⟩
  loopless := ⟨fun x h => by
    rcases h with h | h
    · exact h.2 rfl
    · unfold cd at h
      omega⟩

lemma tg_adj (n : ℕ) (x y : Fin n × Bool) :
    (tg n).Adj x y ↔ (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ cd n x.1 y.1 = 1 := Iff.rfl

/-- The distance function of `tg n`, see `dist_eq`. -/
def pot (n : ℕ) (x y : Fin n × Bool) : ℕ :=
  if (x.1 : ℕ) = y.1 then (if x.2 = y.2 then 0 else 1) else cd n x.1 y.1

lemma pot_self (n : ℕ) (x : Fin n × Bool) : pot n x x = 0 := by
  simp [pot]

lemma eq_of_pot_eq_zero (n : ℕ) (x y : Fin n × Bool) (h : pot n x y = 0) : x = y := by
  have hx := x.1.isLt
  have hy := y.1.isLt
  unfold pot cd at h
  split_ifs at h with h1 h2
  · exact Prod.ext (Fin.ext h1) h2
  · omega

lemma pot_lip (n : ℕ) (x z y : Fin n × Bool) (h : (tg n).Adj x z) :
    pot n x y ≤ pot n z y + 1 := by
  have hx := x.1.isLt
  have hy := y.1.isLt
  have hz := z.1.isLt
  rw [tg_adj] at h
  unfold pot
  unfold cd at *
  rcases h with ⟨h1, -⟩ | h
  · have h1' : (x.1 : ℕ) = z.1 := congrArg Fin.val h1
    split_ifs <;> omega
  · split_ifs <;> omega

lemma pot_le_length (n : ℕ) {x y : Fin n × Bool} (p : (tg n).Walk x y) :
    pot n x y ≤ p.length := by
  induction p with
  | nil => rw [pot_self]; exact Nat.zero_le _
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    exact (pot_lip n _ _ _ h).trans (Nat.succ_le_succ ih)

lemma cd_step (n a b : ℕ) (ha : a < n) (hb : b < n) (h : 2 ≤ cd n a b) :
    ∃ c, c < n ∧ cd n a c = 1 ∧ cd n c b + 1 = cd n a b := by
  unfold cd at *
  by_cases h1 : a < b
  · by_cases h2 : b - a ≤ n - (b - a)
    · exact ⟨a + 1, by omega, by omega, by omega⟩
    · by_cases h3 : a = 0
      · exact ⟨n - 1, by omega, by omega, by omega⟩
      · exact ⟨a - 1, by omega, by omega, by omega⟩
  · by_cases h2 : a - b ≤ n - (a - b)
    · exact ⟨a - 1, by omega, by omega, by omega⟩
    · by_cases h3 : a + 1 = n
      · exact ⟨0, by omega, by omega, by omega⟩
      · exact ⟨a + 1, by omega, by omega, by omega⟩

lemma exists_step (n : ℕ) (x y : Fin n × Bool) (h : 1 ≤ pot n x y) :
    ∃ z, (tg n).Adj x z ∧ pot n z y + 1 = pot n x y := by
  have hx := x.1.isLt
  have hy := y.1.isLt
  by_cases h1 : (x.1 : ℕ) = y.1
  · have h2 : x.2 ≠ y.2 := by
      intro h2
      unfold pot at h
      rw [if_pos h1, if_pos h2] at h
      omega
    refine ⟨y, Or.inl ⟨Fin.ext h1, h2⟩, ?_⟩
    rw [pot_self]
    unfold pot
    rw [if_pos h1, if_neg h2]
  · by_cases h2 : cd n x.1 y.1 = 1
    · refine ⟨y, Or.inr h2, ?_⟩
      rw [pot_self]
      unfold pot
      rw [if_neg h1, h2]
    · have hp : pot n x y = cd n x.1 y.1 := by
        unfold pot
        rw [if_neg h1]
      rw [hp] at h ⊢
      obtain ⟨c, hc, h3, h4⟩ := cd_step n x.1 y.1 hx hy (by omega)
      refine ⟨(⟨c, hc⟩, x.2), Or.inr h3, ?_⟩
      have h5 : c ≠ (y.1 : ℕ) := by
        intro e
        rw [e] at h4
        unfold cd at h4 h2
        omega
      unfold pot
      rw [if_neg h5]
      exact h4

lemma exists_walk (n : ℕ) : ∀ (k : ℕ) (x y : Fin n × Bool), pot n x y ≤ k →
    ∃ p : (tg n).Walk x y, p.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro x y h
    obtain rfl : x = y := eq_of_pot_eq_zero n x y (by omega)
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ k ih =>
    intro x y h
    by_cases h0 : pot n x y = 0
    · obtain rfl : x = y := eq_of_pot_eq_zero n x y h0
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · obtain ⟨z, hz, hz2⟩ := exists_step n x y (by omega)
      obtain ⟨p, hp⟩ := ih z y (by omega)
      exact ⟨SimpleGraph.Walk.cons hz p, by rw [SimpleGraph.Walk.length_cons]; omega⟩

lemma conn (n : ℕ) (hn : 0 < n) : (tg n).Connected := by
  have : Nonempty (Fin n × Bool) := ⟨(⟨0, hn⟩, false)⟩
  exact ⟨fun x y => (exists_walk n _ x y le_rfl).elim fun p _ => ⟨p⟩⟩

/-- The distance in `tg n`. -/
lemma dist_eq (n : ℕ) (x y : Fin n × Bool) : (tg n).dist x y = pot n x y := by
  obtain ⟨p, hp⟩ := exists_walk n _ x y le_rfl
  apply le_antisymm ((SimpleGraph.dist_le p).trans hp)
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  rw [← hq]
  exact pot_le_length n q

lemma pot_le (n m : ℕ) (hn : n = 2 * m + 1) (hm : 1 ≤ m) (x y : Fin n × Bool) :
    pot n x y ≤ m := by
  have hx := x.1.isLt
  have hy := y.1.isLt
  unfold pot cd
  split_ifs <;> omega

/-- On an odd cycle exactly two points lie at distance `i` from `a`, for `1 ≤ i ≤ m`. -/
lemma two_points (n m a i : ℕ) (hn : n = 2 * m + 1) (ha : a < n) (hi : 1 ≤ i) (him : i ≤ m) :
    ∃ u v : ℕ, u < n ∧ v < n ∧ u ≠ v ∧ ∀ b < n, cd n a b = i ↔ b = u ∨ b = v := by
  refine ⟨if a + i < n then a + i else a + i - n, if i ≤ a then a - i else a + n - i,
    ?_, ?_, ?_, ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · intro b hb
    unfold cd
    split_ifs <;> omega

lemma layer0 (n : ℕ) (x : Fin n × Bool) : layerSize (tg n) x 0 = 1 := by
  unfold layerSize
  refine (Nat.subtype_card ({x} : Finset (Fin n × Bool)) fun y => ?_).trans
    (Finset.card_singleton x)
  rw [Finset.mem_singleton, dist_eq]
  constructor
  · rintro rfl
    exact pot_self n y
  · intro h
    exact (eq_of_pot_eq_zero n x y h).symm

lemma layer_mid (n m : ℕ) (hn : n = 2 * m + 1) (x : Fin n × Bool) (i : ℕ) (hi : 2 ≤ i)
    (him : i ≤ m) : layerSize (tg n) x i = 4 := by
  have hx := x.1.isLt
  obtain ⟨u, v, hu, hv, huv, hc⟩ := two_points n m x.1 i hn hx (by omega) him
  unfold layerSize
  refine (Nat.subtype_card
    (({⟨u, hu⟩, ⟨v, hv⟩} : Finset (Fin n)) ×ˢ (Finset.univ : Finset Bool)) fun y => ?_).trans ?_
  · have hy := y.1.isLt
    have h := hc y.1 hy
    rw [dist_eq, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, and_true, Fin.ext_iff]
    unfold pot
    unfold cd at h ⊢
    split_ifs <;> omega
  · rw [Finset.card_product, Finset.card_pair (by simpa [Fin.ext_iff] using huv),
      Finset.card_univ, Fintype.card_bool]

lemma layer_hi (n m : ℕ) (hn : n = 2 * m + 1) (hm : 1 ≤ m) (x : Fin n × Bool) (i : ℕ)
    (hi : m < i) : layerSize (tg n) x i = 0 := by
  unfold layerSize
  refine (Nat.subtype_card (∅ : Finset (Fin n × Bool)) fun y => ?_).trans Finset.card_empty
  have h := pot_le n m hn hm x y
  rw [dist_eq]
  constructor
  · intro h2
    exact absurd h2 (Finset.notMem_empty y)
  · intro h2
    omega

lemma layer1 (n m : ℕ) (hn : n = 2 * m + 1) (hm : 1 ≤ m) (x : Fin n × Bool) :
    layerSize (tg n) x 1 = 5 := by
  have hx := x.1.isLt
  obtain ⟨u, v, hu, hv, huv, hc⟩ := two_points n m x.1 1 hn hx le_rfl hm
  have hxx := hc x.1 hx
  unfold layerSize
  refine (Nat.subtype_card (insert (x.1, !x.2)
    (({⟨u, hu⟩, ⟨v, hv⟩} : Finset (Fin n)) ×ˢ (Finset.univ : Finset Bool))) fun y => ?_).trans ?_
  · have hy := y.1.isLt
    have h := hc y.1 hy
    have hb : (y.2 = !x.2) ↔ ¬ (x.2 = y.2) := by
      cases x.2 <;> cases y.2 <;> simp
    rw [dist_eq, Finset.mem_insert, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, and_true, Fin.ext_iff, Prod.ext_iff, hb]
    unfold pot
    unfold cd at h hxx ⊢
    by_cases h1 : (x.1 : ℕ) = y.1
    · by_cases h2 : x.2 = y.2
      · simp only [h1, h2, if_true, not_true, and_false, false_or]
        omega
      · simp only [h1, h2, if_true, if_false, not_false_eq_true, and_self, true_or]
    · simp only [h1, if_false]
      omega
  · rw [Finset.card_insert_of_notMem, Finset.card_product,
      Finset.card_pair (by simpa [Fin.ext_iff] using huv), Finset.card_univ, Fintype.card_bool]
    rw [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, and_true, Fin.ext_iff]
    unfold cd at hxx
    omega

lemma m_le_diam (n m : ℕ) (hn : n = 2 * m + 1) : m ≤ (tg n).diam := by
  have : Nonempty (Fin n × Bool) := ⟨(⟨0, by omega⟩, false)⟩
  have h : (tg n).dist (⟨0, by omega⟩, false) (⟨m, by omega⟩, false) ≤ (tg n).diam :=
    SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp (conn n (by omega)))
  rw [dist_eq] at h
  unfold pot cd at h
  simp only at h
  split_ifs at h <;> omega

lemma unimodal (n m : ℕ) (hn : n = 2 * m + 1) (hm : 2 ≤ m) : HasUnimodalSubdegrees (tg n) := by
  intro x
  refine ⟨1, (by omega : 1 ≤ m).trans (m_le_diam n m hn), ?_, ?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [layer0, layer1 n m hn (by omega)]
    omega
  · intro i hi _
    by_cases h1 : i = 1
    · subst h1
      rw [layer_mid n m hn x 2 le_rfl hm, layer1 n m hn (by omega)]
      omega
    · by_cases h2 : i + 1 ≤ m
      · rw [layer_mid n m hn x (i + 1) (by omega) h2, layer_mid n m hn x i (by omega) (by omega)]
      · rw [layer_hi n m hn (by omega) x (i + 1) (by omega)]
        exact Nat.zero_le _

lemma not_dr (n m : ℕ) (hn : n = 2 * m + 1) (hm : 2 ≤ m) : ¬ IsDistanceRegular (tg n) := by
  intro h
  have key := h (⟨0, by omega⟩, false) (⟨0, by omega⟩, true) (⟨0, by omega⟩, false)
    (⟨1, by omega⟩, false) (by
      rw [dist_eq, dist_eq]
      unfold pot cd
      simp only
      split_ifs <;> omega) 2
  have e1 : Nat.card {z : Fin n × Bool // (tg n).Adj (⟨0, by omega⟩, true) z ∧
      (tg n).dist (⟨0, by omega⟩, false) z = 2} = 0 := by
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨z, hz1, hz2⟩ => ?_⟩
    have hz := z.1.isLt
    rw [dist_eq] at hz2
    rw [tg_adj] at hz1
    unfold pot cd at hz2
    unfold cd at hz1
    simp only [Fin.ext_iff] at hz1 hz2
    split_ifs at hz2 <;> omega
  have e2 : 0 < Nat.card {z : Fin n × Bool // (tg n).Adj (⟨1, by omega⟩, false) z ∧
      (tg n).dist (⟨0, by omega⟩, false) z = 2} := by
    have : Nonempty {z : Fin n × Bool // (tg n).Adj (⟨1, by omega⟩, false) z ∧
        (tg n).dist (⟨0, by omega⟩, false) z = 2} := by
      refine ⟨⟨(⟨2, by omega⟩, false), ?_, ?_⟩⟩
      · rw [tg_adj]
        right
        unfold cd
        simp only
        omega
      · rw [dist_eq]
        unfold pot cd
        simp only
        split_ifs <;> omega
    exact Nat.card_pos
  rw [e1] at key
  omega

end OMA.P2_mo_167669

/-- Stronger than the statement: the diameter can be made arbitrarily large as well, so the
unimodality condition is not satisfied only by graphs of diameter 2. -/
theorem OMA.S_mo_167669.unbounded_diameter :
    ∀ N D : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      N ≤ Nat.card V ∧ D ≤ G.diam ∧ G.Connected ∧
      (∃ d : ℕ, ∀ x, OMA.S_mo_167669.layerSize G x 1 = d) ∧
      OMA.S_mo_167669.HasUnimodalSubdegrees G ∧ ¬ OMA.S_mo_167669.IsDistanceRegular G := by
  intro N D
  have hn : 2 * (N + D + 2) + 1 = 2 * (N + D + 2) + 1 := rfl
  refine ⟨Fin (2 * (N + D + 2) + 1) × Bool, inferInstance,
    OMA.P2_mo_167669.tg (2 * (N + D + 2) + 1), ?_, ?_,
    OMA.P2_mo_167669.conn _ (by omega),
    ⟨5, OMA.P2_mo_167669.layer1 _ (N + D + 2) hn (by omega)⟩,
    OMA.P2_mo_167669.unimodal _ (N + D + 2) hn (by omega),
    OMA.P2_mo_167669.not_dr _ (N + D + 2) hn (by omega)⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · exact le_trans (by omega) (OMA.P2_mo_167669.m_le_diam _ (N + D + 2) hn)

#print axioms OMA.S_mo_167669.unbounded_diameter
