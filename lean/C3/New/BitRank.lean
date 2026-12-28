import C3.Base

/-!
# Exact ranks over the field with two elements by kernel evaluation

A binary vector is stored as a natural number (a mask), so that a sum is `Nat.xor`, which the kernel
evaluates directly.  `elim` is Gaussian elimination to a list of vectors with decreasing leading
bits, and `leading` tests that the leading bits do decrease.  `rankOf N rows` returns the number of
basis vectors after this test.  `finrank_of_rankOf` proves that the returned number is the dimension
of the span: every step of `elim` preserves the span, and the leading bits certify independence.

`chi_of_rank` combines three such ranks with Lemma 5 to the exact value of `χ_U`.
-/

open IntrinsicCutCost

namespace C3

/-! ### Masks -/

section Mask

variable {κ : Type*}

/-- The binary vector of a mask, where the coordinate `k` is the bit `e k`. -/
def vecOf (e : κ → ℕ) (a : ℕ) : κ → ZMod 2 := fun k => if a.testBit (e k) then 1 else 0

lemma vecOf_zero (e : κ → ℕ) : vecOf e 0 = 0 := by
  funext k; simp [vecOf]

lemma vecOf_xor (e : κ → ℕ) (a b : ℕ) : vecOf e (a ^^^ b) = vecOf e a + vecOf e b := by
  funext k
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [vecOf, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit (e k) <;> cases b.testBit (e k) <;> simp [h11]

lemma vecOf_and (e : κ → ℕ) (a m : ℕ) (k : κ) :
    vecOf e (a &&& m) k = if m.testBit (e k) then vecOf e a k else 0 := by
  simp only [vecOf, Nat.testBit_and]
  cases a.testBit (e k) <;> cases m.testBit (e k) <;> simp

/-- The mask of the indices below `n` on which `f` holds. -/
def maskOf (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cond (f n) (Nat.lor (2 ^ n) (maskOf f n)) (maskOf f n)

lemma testBit_maskOf (f : ℕ → Bool) : ∀ n i, (maskOf f n).testBit i = (decide (i < n) && f i)
  | 0, i => by simp [maskOf]
  | n + 1, i => by
    have ih := testBit_maskOf f n i
    unfold maskOf
    by_cases hi : i = n
    · subst hi
      cases hf : f i
      · simp only [cond_false]
        rw [ih]; simp [hf]
      · simp only [cond_true]
        change (2 ^ i ||| maskOf f i).testBit i = _
        rw [Nat.testBit_or, Nat.testBit_two_pow_self]; simp
    · have h1 : decide (i < n + 1) = decide (i < n) := by
        apply decide_eq_decide.mpr; omega
      rw [h1]
      cases hf : f n
      · simp only [cond_false]; exact ih
      · simp only [cond_true]
        change (2 ^ n ||| maskOf f n).testBit i = _
        rw [Nat.testBit_or, Nat.testBit_two_pow_of_ne (Ne.symm hi), Bool.false_or]
        exact ih

/-- The span of the vectors of a list of masks. -/
def spanL (e : κ → ℕ) (l : List ℕ) : Submodule (ZMod 2) (κ → ZMod 2) :=
  Submodule.span (ZMod 2) (vecOf e '' {a | a ∈ l})

lemma spanL_nil (e : κ → ℕ) : spanL e [] = ⊥ := by simp [spanL]

lemma spanL_cons (e : κ → ℕ) (a : ℕ) (l : List ℕ) :
    spanL e (a :: l) = Submodule.span (ZMod 2) {vecOf e a} ⊔ spanL e l := by
  have h : {b | b ∈ a :: l} = {a} ∪ {b | b ∈ l} := by
    ext b; simp
  rw [spanL, h, Set.image_union, Submodule.span_union, Set.image_singleton]
  rfl

lemma spanL_eq_range (e : κ → ℕ) (l : List ℕ) :
    spanL e l = Submodule.span (ZMod 2) (Set.range fun i : Fin l.length => vecOf e (l.get i)) := by
  unfold spanL
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, List.get_mem l i, rfl⟩

end Mask

/-! ### Elimination -/

/-- Evaluate a number before it is used several times. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.casesOn (motive := fun _ => α) n (f 0) fun k =>
  f (Nat.succ k)

lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

/-- Insert a vector into a list with decreasing leading bits.  The sum of two numbers is smaller than
both exactly when their leading bits agree. -/
def insertX : List ℕ → ℕ → List ℕ
  | [], v => cond (Nat.beq v 0) [] [v]
  | b :: B, v => force (Nat.xor v b) fun w =>
      cond (Nat.ble b w) (cond (Nat.ble v b) (b :: insertX B v) (v :: b :: B))
        (cond (Nat.ble v w) (b :: insertX B v) (b :: insertX B w))

/-- Gaussian elimination. -/
def elim : List ℕ → List ℕ → List ℕ
  | [], B => B
  | r :: rs, B => force r fun r => elim rs (insertX B r)

/-- The leading bits of the list decrease and lie below `p`. -/
def leading : ℕ → List ℕ → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | p + 1, b :: B => cond (Nat.ble (Nat.pow 2 p) b)
      (cond (Nat.ble (Nat.pow 2 (Nat.succ p)) b) false (leading p B)) (leading p (b :: B))

/-- The rank of a list of masks with `N` columns, if the final test succeeds. -/
def rankOf (N : ℕ) (rows : List ℕ) : Option ℕ :=
  cond (leading N (elim rows [])) (some (elim rows []).length) none

section Sound

variable {κ : Type*} (e : κ → ℕ)

lemma sup_xor (a b : ℕ) (S : Submodule (ZMod 2) (κ → ZMod 2)) :
    Submodule.span (ZMod 2) {vecOf e b} ⊔ (S ⊔ Submodule.span (ZMod 2) {vecOf e (a ^^^ b)}) =
      Submodule.span (ZMod 2) {vecOf e b} ⊔ (S ⊔ Submodule.span (ZMod 2) {vecOf e a}) := by
  have hb : vecOf e b ∈ Submodule.span (ZMod 2) {vecOf e b} := Submodule.mem_span_singleton_self _
  apply le_antisymm
  · refine sup_le le_sup_left (sup_le (le_sup_of_le_right le_sup_left) ?_)
    rw [Submodule.span_singleton_le_iff_mem, vecOf_xor]
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_left hb)
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · refine sup_le le_sup_left (sup_le (le_sup_of_le_right le_sup_left) ?_)
    rw [Submodule.span_singleton_le_iff_mem]
    have h : vecOf e a = vecOf e (a ^^^ b) + vecOf e b := by
      rw [← vecOf_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [h]
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_left hb)
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

lemma spanL_insertX : ∀ (B : List ℕ) (v : ℕ),
    spanL e (insertX B v) = spanL e B ⊔ Submodule.span (ZMod 2) {vecOf e v}
  | [], v => by
    unfold insertX
    cases h : Nat.beq v 0
    · rw [cond_false, spanL_cons, sup_comm]
    · rw [cond_true, Nat.eq_of_beq_eq_true h, vecOf_zero, Submodule.span_zero_singleton, sup_bot_eq]
  | b :: B, v => by
    have h1 := spanL_insertX B v
    have h2 := spanL_insertX B (v ^^^ b)
    unfold insertX
    rw [force_eq]
    change spanL e (cond (Nat.ble b (v ^^^ b)) _ (cond (Nat.ble v (v ^^^ b)) _
      (b :: insertX B (v ^^^ b)))) = _
    cases Nat.ble b (v ^^^ b)
    · rw [cond_false]
      cases Nat.ble v (v ^^^ b)
      · rw [cond_false, spanL_cons, h2, sup_xor, spanL_cons, sup_assoc]
      · rw [cond_true, spanL_cons, h1, spanL_cons, sup_assoc]
    · rw [cond_true]
      cases Nat.ble v b
      · rw [cond_false, spanL_cons, sup_comm]
      · rw [cond_true, spanL_cons, h1, spanL_cons, sup_assoc]

lemma spanL_elim : ∀ (R B : List ℕ), spanL e (elim R B) = spanL e B ⊔ spanL e R
  | [], B => by rw [elim, spanL_nil, sup_bot_eq]
  | r :: R, B => by
    unfold elim
    rw [force_eq, spanL_elim R, spanL_insertX, spanL_cons, sup_assoc]

lemma leading_lt : ∀ (p : ℕ) (B : List ℕ), leading p B = true → ∀ b ∈ B, b < 2 ^ p
  | _, [], _, b, hb => by simp at hb
  | 0, _ :: _, h, _, _ => by simp [leading] at h
  | p + 1, a :: B, h, b, hb => by
    unfold leading at h
    cases h1 : Nat.ble (Nat.pow 2 p) a
    · rw [h1, cond_false] at h
      exact (leading_lt p (a :: B) h b hb).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    · rw [h1, cond_true] at h
      cases h2 : Nat.ble (Nat.pow 2 (Nat.succ p)) a
      · rw [h2, cond_false] at h
        rcases List.mem_cons.mp hb with rfl | hb'
        · have h3 : ¬ 2 ^ (p + 1) ≤ b := fun hle => by
            have := Nat.ble_eq.mpr hle
            exact absurd (h2.symm.trans this) (by simp)
          omega
        · exact (leading_lt p B h b hb').trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
      · rw [h2, cond_true] at h
        exact absurd h (by simp)

/-- Vectors with decreasing leading bits are independent. -/
lemma leading_indep : ∀ (p : ℕ) (_ : ∀ q < p, ∃ k, e k = q) (B : List ℕ), leading p B = true →
    LinearIndependent (ZMod 2) fun i : Fin B.length => vecOf e (B.get i)
  | _, _, [], _ => by
    have : IsEmpty (Fin ([] : List ℕ).length) := ⟨fun i => i.elim0⟩
    exact linearIndependent_empty_type
  | 0, _, _ :: _, h => by simp [leading] at h
  | p + 1, he, a :: B, h => by
    unfold leading at h
    cases h1 : Nat.ble (Nat.pow 2 p) a
    · rw [h1, cond_false] at h
      exact leading_indep p (fun q hq => he q (by omega)) (a :: B) h
    · rw [h1, cond_true] at h
      cases h2 : Nat.ble (Nat.pow 2 (Nat.succ p)) a
      · rw [h2, cond_false] at h
        have ih := leading_indep p (fun q hq => he q (by omega)) B h
        have hlt := leading_lt p B h
        have ha1 : 2 ^ p ≤ a := Nat.ble_eq.mp h1
        have ha2 : a < 2 ^ (p + 1) := by
          by_contra hle
          have := Nat.ble_eq.mpr (not_lt.mp hle)
          exact absurd (h2.symm.trans this) (by simp)
        have hbit : a.testBit p = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have h3 : a / 2 ^ p = 1 := by
            apply Nat.div_eq_of_lt_le
            · omega
            · have : 2 ^ (p + 1) = 2 * 2 ^ p := by ring
              omega
          rw [h3]; rfl
        obtain ⟨k, hk⟩ := he p (by omega)
        have hcons : (fun i : Fin (a :: B).length => vecOf e ((a :: B).get i)) =
            Fin.cons (vecOf e a) fun i : Fin B.length => vecOf e (B.get i) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        rw [hcons]
        refine linearIndependent_finCons.mpr ⟨ih, fun hmem => ?_⟩
        have hvan : ∀ x ∈ Submodule.span (ZMod 2)
            (Set.range fun i : Fin B.length => vecOf e (B.get i)), x k = 0 := by
          intro x hx
          induction hx using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨i, rfl⟩ := hx
            have h3 : (B.get i).testBit p = false :=
              Nat.testBit_lt_two_pow (hlt _ (List.get_mem B i))
            change (if (B.get i).testBit (e k) then (1 : ZMod 2) else 0) = 0
            rw [hk, h3]
            rfl
          | zero => rfl
          | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
          | smul c x _ hx => rw [Pi.smul_apply, hx, smul_zero]
        have h4 := hvan _ hmem
        simp [vecOf, hk, hbit] at h4
      · rw [h2, cond_true] at h
        exact absurd h (by simp)

/-- The number returned by `rankOf` is the dimension of the span. -/
theorem finrank_of_rankOf {N : ℕ} (he : ∀ q < N, ∃ k, e k = q) {rows : List ℕ} {r : ℕ}
    (h : rankOf N rows = some r) : Module.finrank (ZMod 2) (spanL e rows) = r := by
  unfold rankOf at h
  cases h1 : leading N (elim rows [])
  · rw [h1, cond_false] at h
    exact absurd h (by simp)
  · rw [h1, cond_true] at h
    have h2 := leading_indep e N he _ h1
    have h3 : spanL e (elim rows []) = spanL e rows := by
      rw [spanL_elim, spanL_nil, bot_sup_eq]
    rw [← h3, spanL_eq_range, finrank_span_eq_card h2, Fintype.card_fin]
    exact Option.some.inj h

end Sound

/-! ### Cut costs -/

section Cut

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The rank of the columns of one side equals the rank of the masked rows. -/
lemma rank_side {m : ℕ} (H : Matrix (Fin m) (D × Fin 2) (ZMod 2)) (P : D → Prop) [DecidablePred P] :
    (H.submatrix id (fun c : {c : D × Fin 2 // P c.1} => c.1)).rank =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        (Set.range fun (i : Fin m) (c : D × Fin 2) => if P c.1 then H i c else 0)) := by
  rw [Matrix.rank_eq_finrank_span_row]
  let f : ({c : D × Fin 2 // P c.1} → ZMod 2) →ₗ[ZMod 2] (D × Fin 2 → ZMod 2) :=
    { toFun := fun v c => if h : P c.1 then v ⟨c, h⟩ else 0
      map_add' := fun v w => by
        funext c
        by_cases h : P c.1 <;> simp [h]
      map_smul' := fun a v => by
        funext c
        by_cases h : P c.1 <;> simp [h] }
  have hf : Function.Injective f := fun v w h => by
    funext c
    have h1 := congrFun h c.1
    change (if h : P c.1.1 then v ⟨c.1, h⟩ else 0) = if h : P c.1.1 then w ⟨c.1, h⟩ else 0 at h1
    rwa [dif_pos c.2, dif_pos c.2] at h1
  have h1 : (Set.range fun (i : Fin m) (c : D × Fin 2) => if P c.1 then H i c else 0) =
      f '' Set.range (H.submatrix id (fun c : {c : D × Fin 2 // P c.1} => c.1)).row := by
    rw [← Set.range_comp]
    congr 1
  rw [h1, Submodule.span_image]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf _))

/-- `χ_U` of a stabilizer space given by masks, from three rank evaluations. -/
theorem chi_of_rank (e : D × Fin 2 → ℕ) {N : ℕ} (he : ∀ q < N, ∃ k, e k = q) {m : ℕ}
    (H : Fin m → BinVec D) (rows : List ℕ) (hm : rows.length = m)
    (hH : ∀ i : Fin m, H i = vecOf e (rows.get (i.cast hm.symm)))
    (U : Finset D) (mU mV : ℕ) (hU : ∀ k, mU.testBit (e k) = decide (k.1 ∈ U))
    (hV : ∀ k, mV.testBit (e k) = decide (k.1 ∉ U)) {a b r : ℕ}
    (ha : rankOf N (rows.map (Nat.land mU)) = some a)
    (hb : rankOf N (rows.map (Nat.land mV)) = some b) (hr : rankOf N rows = some r) :
    chi (Submodule.span (ZMod 2) (Set.range H)) (U : Set D) + r = a + b := by
  subst hm
  have hH' : ∀ i : Fin rows.length, H i = vecOf e (rows.get i) := hH
  have key : ∀ (M : ℕ) (P : D → Prop) [DecidablePred P], (∀ k, M.testBit (e k) = decide (P k.1)) →
      (Set.range fun (i : Fin rows.length) (c : D × Fin 2) => if P c.1 then H i c else 0) =
        vecOf e '' {a | a ∈ rows.map (Nat.land M)} := by
    intro M P _ hM
    have h1 : ∀ x : ℕ, vecOf e (Nat.land M x) = fun c => if P c.1 then vecOf e x c else 0 := by
      intro x
      funext c
      change vecOf e (M &&& x) c = _
      rw [Nat.and_comm, vecOf_and, hM]
      simp
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, List.mem_map,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨rows.get i, List.get_mem rows i, by rw [h1, hH' i]⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem hy
      exact ⟨i, by rw [h1, hH' i]⟩
  have h := lemma_3_2 (Matrix.of H) U
  have e1 : ((Matrix.of H).submatrix id (fun c : {c : D × Fin 2 // c.1 ∈ U} => c.1)).rank = a := by
    rw [rank_side (Matrix.of H) (fun q => q ∈ U)]
    rw [← finrank_of_rankOf e he ha, spanL, ← key mU (fun q => q ∈ U) hU]
    rfl
  have e2 : ((Matrix.of H).submatrix id (fun c : {c : D × Fin 2 // c.1 ∉ U} => c.1)).rank = b := by
    rw [rank_side (Matrix.of H) (fun q => q ∉ U)]
    rw [← finrank_of_rankOf e he hb, spanL, ← key mV (fun q => q ∉ U) hV]
    rfl
  have e3 : (Matrix.of H).rank = r := by
    have h4 : (Matrix.of H).row = fun i : Fin rows.length => vecOf e (rows.get i) := funext hH'
    rw [Matrix.rank_eq_finrank_span_row, ← finrank_of_rankOf e he hr, spanL_eq_range, h4]
  rw [e1, e2, e3] at h
  have h' : (chi (Submodule.span (ZMod 2) (Set.range H)) (U : Set D) : ℤ) = a + b - r := h
  omega

end Cut

end C3
