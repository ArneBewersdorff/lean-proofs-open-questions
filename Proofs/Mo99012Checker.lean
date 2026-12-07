import Mathlib
import Proofs.Mo99012

/-!
# A checker for search certificates (for `mo-99012`)

`Proofs/Mo99012.lean` shows that a Skolem sequence of quadruplets of order `n ≥ 2` has order `8`,
`9`, `16`, `17`, or at least `24` (`order_small_cases`). This file and the two after it exclude
the four small orders inside Lean:

* this file: a checker for certificates of an exhaustive search, and the proof that it is sound
  (`sk_no_order`);
* `Proofs/Mo99012Certificates.lean`: the certificates for the orders `8`, `9`, `16` and `17`, each
  checked by the Lean kernel (`decide +kernel`; no compiled code is trusted);
* `Proofs/Mo99012Smallest.lean`: the results, `no_order_8`, `no_order_9`, `no_order_16`,
  `no_order_17`, `order_ge_24` and `smallest_order`.

That there is no sequence of these four orders is known from computer searches (OEIS A284757).
What these files add is that Lean checks the search. They are not part of any Left to Solve
submission.

## The search

The search is an exact cover search. A search state is a pair `(fr, un)` of bit masks: bit `i`
of `fr` is set if the position `i` is still free, bit `k` of `un` is set if the number `k` is not
placed yet. At every node the certificate names an item, either a free position or an unplaced
number; the checker itself enumerates all ways to cover this item (a number `k` and a start
position `p` such that `p`, `p + k`, `p + 2k`, `p + 3k` are free) and descends into each of them.
A node whose item cannot be covered closes its branch. So the certificate only chooses the
branching order; it is not trusted for completeness. The soundness theorem `sk_no_order` holds
for every order `n` and every certificate.

The mirror image of a sequence is a sequence (`sk_mirror`), so the search only starts from the
states in which the largest number `n` has a start position `p` with `2 * p < n` (`skRoots`).

The checker is written in continuation passing style with the recursors `Nat.rec`, `Bool.rec`
and `List.rec` and with the operations on `ℕ` that the kernel evaluates natively, so that the
kernel can run it quickly. Numbers and positions are passed around as powers of two. To bound
the memory of a single kernel run, the search tree of the orders `16` and `17` is cut into pieces:
subtrees are checked in separate theorems `skSub…`, and the top of the tree (`skTop…`) looks
their root states up in the list of the states refuted there (`skR…`).
-/

namespace OMA.S_mo_99012

/-- Continuations of the certificate checker; the arguments are the unread part of the
certificate (the current chunk and the remaining chunks). -/
abbrev SK := ℕ → List ℕ → Bool

/-- Read the next 7-bit symbol of the certificate. A chunk equal to `1` is exhausted. -/
noncomputable def skPop (k : ℕ → SK) (cur : ℕ) (rest : List ℕ) : Bool :=
  @Bool.rec (fun _ => Bool)
    (k (Nat.land cur 127) (Nat.shiftRight cur 7) rest)
    (@List.rec ℕ (fun _ => Bool) false
      (fun c r _ => k (Nat.land c 127) (Nat.shiftRight c 7) r) rest)
    (Nat.beq cur 1)

/-- One step of `skLoop`. The greatest common divisor of `G` and `2 ^ 128` is a power of two (the
lowest set bit of `G`, if `G` has a set bit below `2 ^ 128`). -/
noncomputable def skLoopStep (child : ℕ → SK → SK) (ih : ℕ → SK → SK) (G : ℕ) (k : SK)
    (cur : ℕ) (rest : List ℕ) : Bool :=
  @Bool.rec (fun _ => Bool)
    (child (Nat.gcd G 340282366920938463463374607431768211456)
      (ih (Nat.xor G (Nat.gcd G 340282366920938463463374607431768211456)) k) cur rest)
    (k cur rest)
    (Nat.beq G 0)

/-- `skLoop child fuel G k` runs `child (2 ^ h)` for every set bit `h` of `G` (lowest first),
then the continuation `k`. -/
noncomputable def skLoop (child : ℕ → SK → SK) : ℕ → ℕ → SK → SK :=
  @Nat.rec (fun _ => ℕ → SK → SK) (fun _ _ _ _ => false) (fun _ ih => skLoopStep child ih)

/-- For `b = 2 ^ k`: bit mask of the start positions `p` such that `p`, `p + k`, `p + 2k`,
`p + 3k` are free. -/
noncomputable def skG (fr b : ℕ) : ℕ :=
  Nat.land (Nat.land fr (Nat.div fr b)) (Nat.div (Nat.land fr (Nat.div fr b)) (Nat.mul b b))

/-- For `b = 2 ^ k`: bit mask with the bits `0`, `k`, `2k`, `3k`. -/
noncomputable def skP (b : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor 1 b) (Nat.mul b b)) (Nat.mul (Nat.mul b b) b)

/-- For `e = 2 ^ i` and `b = 2 ^ k`: bit mask of the start positions `p` with
`i ∈ {p, p + k, p + 2k, p + 3k}`. -/
noncomputable def skPat (e b : ℕ) : ℕ :=
  Nat.lor (Nat.lor e (Nat.div e b)) (Nat.div (Nat.lor e (Nat.div e b)) (Nat.mul b b))

/-- The search below the state obtained by placing the number `k` (`b = 2 ^ k`) at the start
position `p` (`c = 2 ^ p`). -/
noncomputable def skChild (ih : ℕ → ℕ → SK → SK) (fr un b c : ℕ) : SK → SK :=
  ih (Nat.xor fr (Nat.mul (skP b) c)) (Nat.xor un b)

/-- Branch on the unplaced number `k` (`b = 2 ^ k`): try all its admissible start positions. -/
noncomputable def skNum (ih : ℕ → ℕ → SK → SK) (fr un b : ℕ) (k : SK) (cur : ℕ)
    (rest : List ℕ) : Bool :=
  @Bool.rec (fun _ => Bool)
    (skLoop (skChild ih fr un b) 70 (skG fr b) k cur rest)
    false
    (Nat.beq (Nat.land un b) 0)

/-- The options of the number `k` (`b = 2 ^ k`) that cover the position `i` (`e = 2 ^ i`). -/
noncomputable def skPosK (ih : ℕ → ℕ → SK → SK) (fr un e b : ℕ) (k : SK) (cur : ℕ)
    (rest : List ℕ) : Bool :=
  @Bool.rec (fun _ => Bool)
    (skLoop (skChild ih fr un b) 5 (Nat.land (skG fr b) (skPat e b)) k cur rest)
    (k cur rest)
    (Nat.beq (Nat.land (skG fr b) (skPat e b)) 0)

/-- Branch on the free position `i` (`e = 2 ^ i`): try all unplaced numbers and all their
admissible start positions that cover `i`. -/
noncomputable def skPos (ih : ℕ → ℕ → SK → SK) (fr un e : ℕ) (k : SK) (cur : ℕ)
    (rest : List ℕ) : Bool :=
  @Bool.rec (fun _ => Bool)
    (skLoop (skPosK ih fr un e) 70 un k cur rest)
    false
    (Nat.beq (Nat.land fr e) 0)

/-- Membership of the state `(fr, un)` in a list of states. -/
noncomputable def skMem (fr un : ℕ) : List (ℕ × ℕ) → Bool :=
  @List.rec (ℕ × ℕ) (fun _ => Bool) false
    (fun x _ ih => @Bool.rec (fun _ => Bool) ih
      (@Bool.rec (fun _ => Bool) ih true (Nat.beq x.2 un)) (Nat.beq x.1 fr))

/-- One node of the search: read a symbol `sym` of the certificate. `sym < n4` branches on the
position `sym`, `sym = 127` looks the state up in the list `D` of states that are refuted
elsewhere, and any other symbol branches on the number `sym - n4`. -/
noncomputable def skNode (n4 : ℕ) (D : List (ℕ × ℕ)) (ih : ℕ → ℕ → SK → SK) (fr un : ℕ) (k : SK)
    (cur : ℕ) (rest : List ℕ) : Bool :=
  skPop (fun sym cur rest =>
    @Bool.rec (fun _ => Bool)
      (skPos ih fr un (Nat.shiftLeft 1 sym) k cur rest)
      (@Bool.rec (fun _ => Bool)
        (skNum ih fr un (Nat.shiftLeft 1 (Nat.sub sym n4)) k cur rest)
        (@Bool.rec (fun _ => Bool) false (k cur rest) (skMem fr un D))
        (Nat.beq sym 127))
      (Nat.ble n4 sym)) cur rest

/-- The certificate checker: `skCheck n4 D fuel fr un k cur rest = true` means that the search
below the state `(fr, un)` guided by the certificate closes every branch, and that the
continuation `k` returns `true` on the rest of the certificate. -/
noncomputable def skCheck (n4 : ℕ) (D : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → SK → SK :=
  @Nat.rec (fun _ => ℕ → ℕ → SK → SK) (fun _ _ _ _ _ => false) (fun _ ih => skNode n4 D ih)

/-- Check a list of states one after the other with one certificate. -/
noncomputable def skCheckAll (n4 : ℕ) (D : List (ℕ × ℕ)) (fuel : ℕ) : List (ℕ × ℕ) → SK :=
  @List.rec (ℕ × ℕ) (fun _ => SK) (fun _ _ => true)
    (fun x _ ih => skCheck n4 D fuel x.1 x.2 ih)

/-- The root states: the largest number `n` is placed at a start position `p0` with `2 * p0 < n`
(the other start positions are covered by the mirror symmetry). -/
noncomputable def skRoots (n : ℕ) : List (ℕ × ℕ) :=
  (List.range ((n + 1) / 2)).map fun p0 =>
    (Nat.xor (2 ^ (4 * n) - 1) (Nat.mul (skP (2 ^ n)) (2 ^ p0)),
      Nat.xor ((2 ^ n - 1) <<< 1) (2 ^ n))

/-! ## Soundness of the checker -/

/-- A sequence `s` together with the start positions `p k` of its numbers. -/
def SkSol (n : ℕ) (s : Fin (4 * n) → ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ i : Fin (4 * n), 1 ≤ s i ∧ s i ≤ n) ∧
  ∀ k : ℕ, 1 ≤ k → k ≤ n → p k + 3 * k < 4 * n ∧ ∀ i : Fin (4 * n),
    s i = k ↔ (i.val = p k ∨ i.val = p k + k ∨ i.val = p k + 2 * k ∨ i.val = p k + 3 * k)

/-- The sequence `s` is compatible with the search state `(fr, un)`: a position is free exactly
when its number is not placed yet, and only numbers in `{1, ..., n}` are unplaced. -/
def SkCompat (n : ℕ) (s : Fin (4 * n) → ℕ) (fr un : ℕ) : Prop :=
  (∀ i : Fin (4 * n), fr.testBit i.val = un.testBit (s i)) ∧
  ∀ k : ℕ, un.testBit k = true → 1 ≤ k ∧ k ≤ n

/-- No sequence of order `n` is compatible with the search state `(fr, un)`. -/
def SkNoExt (n : ℕ) (fr un : ℕ) : Prop :=
  ∀ (s : Fin (4 * n) → ℕ) (p : ℕ → ℕ), SkSol n s p → SkCompat n s fr un → False

theorem sk_forall_nil (n : ℕ) : ∀ x ∈ ([] : List (ℕ × ℕ)), SkNoExt n x.1 x.2 := by
  intro x hx
  cases hx

theorem sk_tb {x a b : ℕ} (h : x.testBit a = true) (e : a = b) : x.testBit b = true :=
  e ▸ h

theorem sk_gcd_top (G : ℕ) :
    ∃ m, Nat.gcd G 340282366920938463463374607431768211456 = 2 ^ m := by
  have h : Nat.gcd G 340282366920938463463374607431768211456 ∣ 2 ^ 128 := by
    have e : (340282366920938463463374607431768211456 : ℕ) = 2 ^ 128 := by norm_num
    rw [← e]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  exact ⟨m, hm⟩

theorem sk_testBit_of_land {x k : ℕ} (h : Nat.beq (Nat.land x (2 ^ k)) 0 = false) :
    x.testBit k = true := by
  by_contra hf
  have hf' : x.testBit k = false := by simpa using hf
  have h0 : Nat.land x (2 ^ k) = 0 := by
    show x &&& 2 ^ k = 0
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkj : k = j
    · subst hkj
      simp [hf']
    · simp [hkj]
  rw [h0] at h
  exact absurd h (by decide)

theorem sk_testBit_G {fr k q : ℕ} (h0 : fr.testBit q = true) (h1 : fr.testBit (q + k) = true)
    (h2 : fr.testBit (q + 2 * k) = true) (h3 : fr.testBit (q + 3 * k) = true) :
    (skG fr (2 ^ k)).testBit q = true := by
  unfold skG
  show ((fr &&& fr / 2 ^ k) &&& (fr &&& fr / 2 ^ k) / (2 ^ k * 2 ^ k)).testBit q = true
  rw [← pow_add]
  simp only [Nat.testBit_and, Nat.testBit_div_two_pow, Bool.and_eq_true]
  refine ⟨⟨h0, ?_⟩, ?_, ?_⟩
  · exact sk_tb h1 (by omega)
  · exact sk_tb h2 (by omega)
  · exact sk_tb h3 (by omega)

theorem sk_testBit_P (k j : ℕ) :
    (skP (2 ^ k)).testBit j = decide (j = 0 ∨ j = k ∨ j = 2 * k ∨ j = 3 * k) := by
  unfold skP
  show (2 ^ 0 ||| 2 ^ k ||| 2 ^ k * 2 ^ k ||| 2 ^ k * 2 ^ k * 2 ^ k).testBit j = _
  rw [← pow_add, ← pow_add]
  simp only [Nat.testBit_or, Nat.testBit_two_pow]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem sk_testBit_opt (k q j : ℕ) : (Nat.mul (skP (2 ^ k)) (2 ^ q)).testBit j =
    decide (j = q ∨ j = q + k ∨ j = q + 2 * k ∨ j = q + 3 * k) := by
  show (skP (2 ^ k) * 2 ^ q).testBit j = _
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, sk_testBit_P, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem sk_testBit_pat (i k q : ℕ) : (skPat (2 ^ i) (2 ^ k)).testBit q =
    decide (i = q ∨ i = q + k ∨ i = q + 2 * k ∨ i = q + 3 * k) := by
  unfold skPat
  show ((2 ^ i ||| 2 ^ i / 2 ^ k) ||| (2 ^ i ||| 2 ^ i / 2 ^ k) / (2 ^ k * 2 ^ k)).testBit q = _
  rw [← pow_add]
  simp only [Nat.testBit_or, Nat.testBit_div_two_pow, Nat.testBit_two_pow]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- The step of the search: if `s` is compatible with a state in which the number `k` is not
placed, then the true start position of `k` is admissible and `s` is compatible with the state
obtained by placing `k` there. -/
theorem sk_option {n : ℕ} {s : Fin (4 * n) → ℕ} {p : ℕ → ℕ} (hS : SkSol n s p) {fr un : ℕ}
    (hC : SkCompat n s fr un) {k : ℕ} (hk : un.testBit k = true) :
    (skG fr (2 ^ k)).testBit (p k) = true ∧
      SkCompat n s (Nat.xor fr (Nat.mul (skP (2 ^ k)) (2 ^ p k))) (Nat.xor un (2 ^ k)) := by
  obtain ⟨hk1, hkn⟩ := hC.2 k hk
  obtain ⟨hlt, hiff⟩ := hS.2 k hk1 hkn
  have hfree : ∀ q, q < 4 * n → (q = p k ∨ q = p k + k ∨ q = p k + 2 * k ∨ q = p k + 3 * k) →
      fr.testBit q = true := by
    intro q hq hq'
    have h1 := hC.1 ⟨q, hq⟩
    rw [(hiff ⟨q, hq⟩).mpr hq', hk] at h1
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · exact sk_testBit_G (hfree _ (by omega) (by omega)) (hfree _ (by omega) (by omega))
      (hfree _ (by omega) (by omega)) (hfree _ (by omega) (by omega))
  · intro i
    show (fr ^^^ Nat.mul (skP (2 ^ k)) (2 ^ p k)).testBit i.val = (un ^^^ 2 ^ k).testBit (s i)
    rw [Nat.testBit_xor, Nat.testBit_xor, hC.1 i, sk_testBit_opt, Nat.testBit_two_pow]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    rw [← hiff i]
    exact eq_comm
  · intro j hj
    have hj' : (un ^^^ 2 ^ k).testBit j = true := hj
    rw [Nat.testBit_xor, Nat.testBit_two_pow] at hj'
    by_cases hkj : k = j
    · subst hkj
      exact ⟨hk1, hkn⟩
    · simp only [hkj, decide_false, Bool.xor_false] at hj'
      exact hC.2 j hj'

theorem skPop_sound (k : ℕ → SK) (cur : ℕ) (rest : List ℕ) (h : skPop k cur rest = true) :
    ∃ a c r, k a c r = true := by
  unfold skPop at h
  cases hb : Nat.beq cur 1 with
  | false =>
    rw [hb] at h
    exact ⟨_, _, _, h⟩
  | true =>
    rw [hb] at h
    cases rest with
    | nil => exact absurd h Bool.false_ne_true
    | cons c r => exact ⟨_, _, _, h⟩

theorem skLoop_sound (child : ℕ → SK → SK) (Q : ℕ → Prop)
    (hc : ∀ c k cur rest, child c k cur rest = true → Q c ∧ ∃ c' r, k c' r = true) :
    ∀ (f G : ℕ) (k : SK) (cur : ℕ) (rest : List ℕ), skLoop child f G k cur rest = true →
      (∀ h, G.testBit h = true → Q (2 ^ h)) ∧ ∃ c r, k c r = true := by
  intro f
  induction f with
  | zero =>
    intro G k cur rest h
    exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro G k cur rest h
    have h' : skLoopStep child (skLoop child f) G k cur rest = true := h
    unfold skLoopStep at h'
    cases hG : Nat.beq G 0 with
    | true =>
      rw [hG] at h'
      have h0 : G = 0 := Nat.eq_of_beq_eq_true hG
      subst h0
      exact ⟨fun h hh => by simp at hh, cur, rest, h'⟩
    | false =>
      rw [hG] at h'
      obtain ⟨m, hm⟩ := sk_gcd_top G
      rw [hm] at h'
      obtain ⟨hq, c, r, hk⟩ := hc _ _ _ _ h'
      obtain ⟨hall, hk'⟩ := ih _ _ _ _ hk
      refine ⟨fun h hh => ?_, hk'⟩
      by_cases he : m = h
      · rw [← he]
        exact hq
      · apply hall
        show (G ^^^ 2 ^ m).testBit h = true
        rw [Nat.testBit_xor, Nat.testBit_two_pow, hh]
        simp [he]

theorem skMem_sound (fr un : ℕ) : ∀ D : List (ℕ × ℕ), skMem fr un D = true → (fr, un) ∈ D := by
  intro D
  induction D with
  | nil =>
    intro h
    exact absurd h Bool.false_ne_true
  | cons x D ih =>
    intro h
    have h' : @Bool.rec (fun _ => Bool) (skMem fr un D)
        (@Bool.rec (fun _ => Bool) (skMem fr un D) true (Nat.beq x.2 un)) (Nat.beq x.1 fr) =
        true := h
    cases h1 : Nat.beq x.1 fr with
    | false =>
      rw [h1] at h'
      exact List.mem_cons_of_mem _ (ih h')
    | true =>
      rw [h1] at h'
      cases h2 : Nat.beq x.2 un with
      | false =>
        rw [h2] at h'
        exact List.mem_cons_of_mem _ (ih h')
      | true =>
        have e : x = (fr, un) := Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)
        rw [e]
        exact List.mem_cons_self

/-- The induction hypothesis on the recursive calls of the checker. -/
def SkIH (n : ℕ) (ih : ℕ → ℕ → SK → SK) : Prop :=
  ∀ fr un k cur rest, ih fr un k cur rest = true → SkNoExt n fr un ∧ ∃ c r, k c r = true

theorem skChild_sound {n : ℕ} {ih : ℕ → ℕ → SK → SK} (hih : SkIH n ih) (fr un b : ℕ) :
    ∀ c k cur rest, skChild ih fr un b c k cur rest = true →
      SkNoExt n (Nat.xor fr (Nat.mul (skP b) c)) (Nat.xor un b) ∧ ∃ c' r, k c' r = true :=
  fun _ _ _ _ h => hih _ _ _ _ _ h

theorem skNum_sound {n : ℕ} {ih : ℕ → ℕ → SK → SK} (hih : SkIH n ih) (fr un kk : ℕ) (k : SK)
    (cur : ℕ) (rest : List ℕ) (h : skNum ih fr un (Nat.shiftLeft 1 kk) k cur rest = true) :
    SkNoExt n fr un ∧ ∃ c r, k c r = true := by
  have e : Nat.shiftLeft 1 kk = 2 ^ kk := Nat.one_shiftLeft kk
  rw [e] at h
  unfold skNum at h
  cases hb : Nat.beq (Nat.land un (2 ^ kk)) 0 with
  | true =>
    rw [hb] at h
    exact absurd h Bool.false_ne_true
  | false =>
    rw [hb] at h
    have hbit : un.testBit kk = true := sk_testBit_of_land hb
    obtain ⟨hall, hk⟩ := skLoop_sound _ _ (skChild_sound hih fr un (2 ^ kk)) _ _ _ _ _ h
    refine ⟨fun s p hS hC => ?_, hk⟩
    obtain ⟨hg, hC'⟩ := sk_option hS hC hbit
    exact hall _ hg s p hS hC'

theorem skPosK_sound {n : ℕ} {ih : ℕ → ℕ → SK → SK} (hih : SkIH n ih) (fr un e : ℕ) :
    ∀ b k cur rest, skPosK ih fr un e b k cur rest = true →
      (∀ h, (Nat.land (skG fr b) (skPat e b)).testBit h = true →
        SkNoExt n (Nat.xor fr (Nat.mul (skP b) (2 ^ h))) (Nat.xor un b)) ∧
      ∃ c r, k c r = true := by
  intro b k cur rest h
  unfold skPosK at h
  cases hH : Nat.beq (Nat.land (skG fr b) (skPat e b)) 0 with
  | true =>
    rw [hH] at h
    rw [Nat.eq_of_beq_eq_true hH]
    exact ⟨fun h hh => by simp at hh, cur, rest, h⟩
  | false =>
    rw [hH] at h
    exact skLoop_sound _ _ (skChild_sound hih fr un b) _ _ _ _ _ h

theorem skPos_sound {n : ℕ} {ih : ℕ → ℕ → SK → SK} (hih : SkIH n ih) (fr un i : ℕ)
    (hi : i < 4 * n) (k : SK) (cur : ℕ) (rest : List ℕ)
    (h : skPos ih fr un (Nat.shiftLeft 1 i) k cur rest = true) :
    SkNoExt n fr un ∧ ∃ c r, k c r = true := by
  have e : Nat.shiftLeft 1 i = 2 ^ i := Nat.one_shiftLeft i
  rw [e] at h
  unfold skPos at h
  cases hb : Nat.beq (Nat.land fr (2 ^ i)) 0 with
  | true =>
    rw [hb] at h
    exact absurd h Bool.false_ne_true
  | false =>
    rw [hb] at h
    have hbit : fr.testBit i = true := sk_testBit_of_land hb
    obtain ⟨hall, hk⟩ := skLoop_sound _ _ (skPosK_sound hih fr un (2 ^ i)) _ _ _ _ _ h
    refine ⟨fun s p hS hC => ?_, hk⟩
    have hk0 : un.testBit (s ⟨i, hi⟩) = true := by
      rw [← hC.1 ⟨i, hi⟩]
      exact hbit
    obtain ⟨hg, hC'⟩ := sk_option hS hC hk0
    obtain ⟨hk1, hkn⟩ := hC.2 _ hk0
    obtain ⟨hlt, hiff⟩ := hS.2 _ hk1 hkn
    have hi' : i = p (s ⟨i, hi⟩) ∨ i = p (s ⟨i, hi⟩) + s ⟨i, hi⟩ ∨
        i = p (s ⟨i, hi⟩) + 2 * s ⟨i, hi⟩ ∨ i = p (s ⟨i, hi⟩) + 3 * s ⟨i, hi⟩ :=
      (hiff ⟨i, hi⟩).mp rfl
    refine hall _ hk0 (p (s ⟨i, hi⟩)) ?_ s p hS hC'
    show (skG fr (2 ^ s ⟨i, hi⟩) &&& skPat (2 ^ i) (2 ^ s ⟨i, hi⟩)).testBit (p (s ⟨i, hi⟩)) = true
    rw [Nat.testBit_and, hg, sk_testBit_pat]
    simpa using hi'

theorem skNode_sound {n : ℕ} {D : List (ℕ × ℕ)} (hD : ∀ x ∈ D, SkNoExt n x.1 x.2)
    {ih : ℕ → ℕ → SK → SK} (hih : SkIH n ih) : SkIH n (skNode (4 * n) D ih) := by
  intro fr un k cur rest h
  unfold skNode at h
  obtain ⟨sym, c, r, h⟩ := skPop_sound _ _ _ h
  cases hb : Nat.ble (4 * n) sym with
  | false =>
    rw [hb] at h
    have hlt : sym < 4 * n := by
      by_contra hge
      rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt hge)] at hb
      exact Bool.noConfusion hb
    exact skPos_sound hih fr un sym hlt k c r h
  | true =>
    rw [hb] at h
    cases hd : Nat.beq sym 127 with
    | false =>
      rw [hd] at h
      exact skNum_sound hih fr un _ k c r h
    | true =>
      rw [hd] at h
      cases hm : skMem fr un D with
      | false =>
        rw [hm] at h
        exact absurd h Bool.false_ne_true
      | true =>
        rw [hm] at h
        exact ⟨hD _ (skMem_sound fr un D hm), c, r, h⟩

theorem skCheck_sound {n : ℕ} {D : List (ℕ × ℕ)} (hD : ∀ x ∈ D, SkNoExt n x.1 x.2) :
    ∀ f : ℕ, SkIH n (skCheck (4 * n) D f) := by
  intro f
  induction f with
  | zero =>
    intro fr un k cur rest h
    exact absurd h Bool.false_ne_true
  | succ f ih => exact skNode_sound hD ih

theorem skCheckAll_sound {n : ℕ} {D : List (ℕ × ℕ)} (hD : ∀ x ∈ D, SkNoExt n x.1 x.2)
    (fuel : ℕ) : ∀ (L : List (ℕ × ℕ)) (cur : ℕ) (rest : List ℕ),
      skCheckAll (4 * n) D fuel L cur rest = true → ∀ x ∈ L, SkNoExt n x.1 x.2 := by
  intro L
  induction L with
  | nil =>
    intro cur rest _ x hx
    cases hx
  | cons y L ih =>
    intro cur rest h x hx
    have h' : skCheck (4 * n) D fuel y.1 y.2 (skCheckAll (4 * n) D fuel L) cur rest = true := h
    obtain ⟨hy, c, r, hk⟩ := skCheck_sound hD fuel _ _ _ _ _ h'
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hy
    · exact ih c r hk x hx'

/-- A list of states checked with an empty list of deferred states. -/
theorem skCheckAll_noExt (n : ℕ) (L : List (ℕ × ℕ)) (cur : ℕ) (rest : List ℕ)
    (h : skCheckAll (4 * n) [] (n + 2) L cur rest = true) : ∀ x ∈ L, SkNoExt n x.1 x.2 :=
  skCheckAll_sound (sk_forall_nil n) _ L cur rest h

/-- A list of search states of order `n` with a proof that none of them can be extended. -/
structure SkRefuted (n : ℕ) where
  /-- the states -/
  states : List (ℕ × ℕ)
  /-- no sequence is compatible with one of the states -/
  refuted : ∀ x ∈ states, SkNoExt n x.1 x.2

/-- All states of a list of lists of refuted states. -/
noncomputable def skJoin {n : ℕ} : List (SkRefuted n) → List (ℕ × ℕ) :=
  @List.rec (SkRefuted n) (fun _ => List (ℕ × ℕ)) [] (fun L _ ih => L.states ++ ih)

theorem skJoin_noExt {n : ℕ} : ∀ R : List (SkRefuted n), ∀ x ∈ skJoin R, SkNoExt n x.1 x.2 := by
  intro R
  induction R with
  | nil =>
    intro x hx
    cases hx
  | cons L R ih =>
    intro x hx
    have hx' : x ∈ L.states ++ skJoin R := hx
    rcases List.mem_append.mp hx' with h | h
    · exact L.refuted x h
    · exact ih x h

/-- The reversal of a sequence is a sequence. -/
theorem sk_mirror {n : ℕ} {s : Fin (4 * n) → ℕ} {p : ℕ → ℕ} (hS : SkSol n s p) :
    SkSol n (fun i => s i.rev) (fun k => 4 * n - 1 - (p k + 3 * k)) := by
  refine ⟨fun i => hS.1 _, fun k hk1 hkn => ?_⟩
  obtain ⟨hlt, hiff⟩ := hS.2 k hk1 hkn
  refine ⟨?_, fun i => ?_⟩
  · show 4 * n - 1 - (p k + 3 * k) + 3 * k < 4 * n
    omega
  · have h1 := hiff i.rev
    have h2 := i.isLt
    rw [Fin.val_rev] at h1
    show s i.rev = k ↔ (i.val = 4 * n - 1 - (p k + 3 * k) ∨
      i.val = 4 * n - 1 - (p k + 3 * k) + k ∨ i.val = 4 * n - 1 - (p k + 3 * k) + 2 * k ∨
      i.val = 4 * n - 1 - (p k + 3 * k) + 3 * k)
    rw [h1]
    omega

/-- If the certificate check succeeds for the root states of order `n`, where the deferred
states are refuted elsewhere, then there is no Skolem sequence of quadruplets of order `n`. -/
theorem sk_no_order (n : ℕ) (hn : 1 ≤ n) (R : List (SkRefuted n)) (cur : ℕ) (rest : List ℕ)
    (h : skCheckAll (4 * n) (skJoin R) (n + 2) (skRoots n) cur rest = true)
    (s : Fin (4 * n) → ℕ) : ¬ IsSkolemQuadruplet n s := by
  have hD := skJoin_noExt R
  rintro ⟨hs1, hex⟩
  choose! p hp using hex
  have hS : SkSol n s p := ⟨hs1, hp⟩
  obtain ⟨s', p', hS', hp'⟩ : ∃ s' p', SkSol n s' p' ∧ 2 * p' n < n := by
    by_cases h2 : 2 * p n < n
    · exact ⟨s, p, hS, h2⟩
    · refine ⟨_, _, sk_mirror hS, ?_⟩
      have := (hp n hn le_rfl).1
      show 2 * (4 * n - 1 - (p n + 3 * n)) < n
      omega
  have hroot := skCheckAll_sound hD (n + 2) (skRoots n) cur rest h
  have hC0 : SkCompat n s' (2 ^ (4 * n) - 1) ((2 ^ n - 1) <<< 1) := by
    refine ⟨fun i => ?_, fun k hk => ?_⟩
    · have h1 := hS'.1 i
      rw [Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have := i.isLt
      omega
    · rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      omega
  have hn' : ((2 ^ n - 1) <<< 1).testBit n = true := by
    rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  obtain ⟨_, hC1⟩ := sk_option hS' hC0 hn'
  exact hroot (_, _)
    (List.mem_map.mpr ⟨p' n, List.mem_range.mpr (by omega), rfl⟩) s' p' hS' hC1

end OMA.S_mo_99012

#print axioms OMA.S_mo_99012.sk_no_order
