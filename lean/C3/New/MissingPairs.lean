import C3.New.ProductStart
import C3.New.AnyListTest
import C3.New.ReferenceSystem

/-!
# Corollary 10: error with missing Bell pairs

The parties hold at most `m` Bell pairs and apply no operation across the bipartition.  With `p = 2^{-max(χ - m, 0)}`:

* `rank_pairs`, `kraus_total`: every branch has Schmidt rank at most `2^m`, and the branches form a trace-preserving map.
* `missing_lower`, `missing_fidelity`: the diamond distance to the ideal measurement is at least `1 - p`, and the fidelity on the
  reference input is at most `p`.
* `weak`, `weak_part`: in an exact protocol, shared random bits replace the missing pairs.  On every input, with any reference, the
  output is `p` times the ideal output plus a positive rest.
* `missing_pairs`: Corollary 10, with one protocol for both optimal values.
-/

set_option linter.unusedSectionVars false

namespace C3.TwoParty

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Locc CheckP10
open scoped ComplexOrder Kronecker

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] {own : D → P} {anc : P → ℕ} {R : Type}
  {E : Option (Set (Site D P × Site D P))}

/-! ### The branches form a trace-preserving map -/

/-- The gram matrix of all branches for a state that is not normalized. -/
lemma run_gram {ok : QOp (NQ D P anc) → Prop} (T : GTree (NQ D P anc) ok R) (ψ : (NAnc P anc → Fin 2) → ℂ) :
    ∑ β : T.Traj × (NAnc P anc → Fin 2), (runK T ψ β)ᴴ * runK T ψ β = (∑ a, star (ψ a) * ψ a) • 1 := by
  have hv : (inject (D := D) ψ)ᴴ * inject (D := D) ψ = (∑ a, star (ψ a) * ψ a) • 1 := by
    ext i j
    rw [Matrix.mul_apply, sum_split]
    simp only [Matrix.conjTranspose_apply, inject_at, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]
  have e (b : T.Traj) : ∑ a : NAnc P anc → Fin 2, (runK T ψ (b, a))ᴴ * runK T ψ (b, a) =
      (inject (D := D) ψ)ᴴ * ((T.op b)ᴴ * T.op b) * inject (D := D) ψ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (inject (D := D) ψ)ᴴ, ← Matrix.conjTranspose_mul]
    ext i j
    rw [Matrix.sum_apply, Matrix.mul_apply, sum_split]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, runK_eq]
  rw [Fintype.sum_prod_type]
  simp only [e, ← Matrix.sum_mul, ← Matrix.mul_sum, IntrinsicCost.Upstream.Corollary39.c39_tree_tp, Matrix.mul_one, hv]

/-- The initial mixture is normalized. -/
theorem start_total (π : Proto own E R) : ∑ t, ∑ a, star (π.start t a) * π.start t a = 1 := by
  classical
  let p : NAnc P π.anc → Prop := fun w => ∃ j, (π.bell j).1 = w ∨ (π.bell j).2 = w
  let g : (NAnc P π.anc → Fin 2) → ℂ := fun a =>
    ∏ j, if a (π.bell j).1 = a (π.bell j).2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0
  -- the weight of a configuration for any normalized weights of the other qubits
  have key : ∀ f : π.Rest → Fin 2 → ℂ, (∀ w, ∑ b, f w b = 1) →
      ∑ a, star (g a) * g a * ∏ w : π.Rest, f w (a w.1) =
        ∑ u : {w // p w} → Fin 2, star (g ((Equiv.piEquivPiSubtypeProd p fun _ => Fin 2).symm (u, fun _ => 0))) *
          g ((Equiv.piEquivPiSubtypeProd p fun _ => Fin 2).symm (u, fun _ => 0)) := by
    intro f hf
    rw [← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd p fun _ => Fin 2).symm, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    have h1 : ∀ v : {w // ¬ p w} → Fin 2, g ((Equiv.piEquivPiSubtypeProd p fun _ => Fin 2).symm (u, v)) =
        g ((Equiv.piEquivPiSubtypeProd p fun _ => Fin 2).symm (u, fun _ => 0)) := by
      intro v
      refine prod_congr rfl fun j _ => ?_
      have h2 : ∀ w, p w → ∀ v : {w // ¬ p w} → Fin 2, (Equiv.piEquivPiSubtypeProd p fun _ => Fin 2).symm (u, v) w =
          (Equiv.piEquivPiSubtypeProd p fun _ => Fin 2).symm (u, fun _ => 0) w := by
        intro w hw v
        simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hw]
      rw [h2 _ ⟨j, Or.inl rfl⟩ v, h2 _ ⟨j, Or.inr rfl⟩ v]
    have h3 : ∀ (v : {w // ¬ p w} → Fin 2) (w : π.Rest), (Equiv.piEquivPiSubtypeProd p fun _ => Fin 2).symm (u, v) w.1 = v w := by
      intro v w
      simp only [Equiv.piEquivPiSubtypeProd_symm_apply]
      exact dif_neg w.2
    simp only [h1, h3]
    rw [← Finset.mul_sum]
    have h4 : ∑ v : π.Rest → Fin 2, ∏ w, f w (v w) = 1 := by
      rw [← Fintype.prod_sum]
      exact prod_eq_one fun w _ => hf w
    exact (congrArg _ h4).trans (mul_one _)
  have hs : ∀ (x : ℂ) (F : π.Rest → ℂ), star (x * ∏ w, F w) * (x * ∏ w, F w) = star x * x * ∏ w, star (F w) * F w := by
    intro x F
    rw [star_mul', mul_mul_mul_comm, star_prod, prod_mul_distrib]
  have h1 : ∀ a, ∑ t, star (π.start t a) * π.start t a =
      star (g a) * g a * ∏ w : π.Rest, ((∑ k, ‖π.vec w k (a w.1)‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    have h2 : ∀ t : π.Term, star (π.start t a) * π.start t a =
        star (g a) * g a * ∏ w : π.Rest, ((‖π.vec w (t w) (a w.1)‖ ^ 2 : ℝ) : ℂ) := by
      intro t
      refine (hs (g a) fun w => π.vec w (t w) (a w.1)).trans (congrArg _ (prod_congr rfl fun w _ => ?_))
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rfl
    simp only [h2]
    rw [← Finset.mul_sum]
    congr 1
    simp only [Complex.ofReal_sum]
    exact (Fintype.prod_sum fun (w : π.Rest) (k : Fin (π.terms w)) => ((‖π.vec w k (a w.1)‖ ^ 2 : ℝ) : ℂ)).symm
  rw [Finset.sum_comm]
  simp only [h1]
  rw [key (fun w b => ((∑ k, ‖π.vec w k b‖ ^ 2 : ℝ) : ℂ)) fun w => ?_]
  · rw [← key (fun _ b => if b = 0 then 1 else 0) fun w => ?_]
    · refine Eq.trans (sum_congr rfl fun a _ => ?_) (pairState_norm π.bell π.bell_inj π.bell_cross own)
      rw [pairState_rest]
      refine ((hs (g a) fun w => if a w.1 = 0 then (1 : ℂ) else 0).trans (congrArg _ (prod_congr rfl fun w _ => ?_))).symm
      by_cases h : a w.1 = 0
      · simp only [h, if_true, star_one, mul_one]
      · simp only [h, if_false, mul_zero]
    · simp
  · rw [← Complex.ofReal_sum, Finset.sum_comm, π.vec_norm w, Complex.ofReal_one]

/-- **The branches of every protocol form a trace-preserving map.** -/
theorem kraus_total (π : Proto own E R) : ∑ β, (π.K β)ᴴ * π.K β = 1 := by
  rw [Fintype.sum_prod_type]
  unfold Proto.K
  simp only [run_gram]
  rw [← Finset.sum_smul, start_total, one_smul]

/-! ### The bounds for every protocol -/

section Lower

variable {U : Finset D} {C : PauliList D}

/-- **The Schmidt rank of a branch without operations across the bipartition** is at most two to the number of Bell pairs. -/
theorem rank_pairs (π : Proto (bipOwn U) (some ∅) R) (β : π.Branch) :
    (cutMatrix U (vecOp (π.K β))).rank ≤ 2 ^ π.nBell := by
  classical
  have h1 : π.tree.AllPrims fun p => ¬ p.Crosses (zone (bipOwn U) π.anc {true}) := by
    have h2 : (fun p : QOp (NQ D Bool π.anc) => ¬ p.Crosses (zone (bipOwn U) π.anc {true})) = fun p => ¬ NCrossing (bipOwn U) p :=
      funext fun p => propext (not_congr (crosses_iff p))
    rw [h2]
    exact no_edges π.tree
  have h3 : ∀ {R : Type} (T : GTree (NQ D Bool π.anc) (EdgeOk (bipOwn U) π.anc (some ∅)) R),
      T.AllPrims fun p => p.Crosses (zone (bipOwn U) π.anc {true}) → 2 = 1 → p.IsRankTwo := by
    intro R T
    induction T with
    | stop _ => trivial
    | coin _ _ _ next ih => exact fun i => ih i
    | step L next ih => exact ⟨fun i _ h => absurd h (by decide), fun o => ih o⟩
  have h4 := rank_general {true} (π.start_split {true} β.1)
    (count_run (fun p => edge_ok_net p) {true} 2 (Or.inr rfl) π.tree (h3 _) β.2.1) β.2.2
  rw [count_none π.tree h1, pow_zero, one_mul, dataOf_true] at h4
  refine h4.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  exact (card_le_univ _).trans (by rw [Fintype.card_fin])

/-- The largest probability of the test with `m` Bell pairs. -/
noncomputable def pairLimit (C : PauliList D) (U : Finset D) (m : ℕ) : ℝ := ((2 : ℝ) ^ (chi C.space (U : Set D) - m))⁻¹

/-- The value of the paper, `2^{-max(χ - m, 0)}`. -/
theorem pairLimit_eq (C : PauliList D) (U : Finset D) (m : ℕ) :
    pairLimit C U m = (2 : ℝ) ^ (-(max ((chi C.space (U : Set D) : ℤ) - m) 0)) := by
  unfold pairLimit
  rw [_root_.zpow_neg]
  congr 1
  rw [← _root_.zpow_natCast]
  congr 1
  omega

lemma pairLimit_pos (C : PauliList D) (U : Finset D) (m : ℕ) : 0 < pairLimit C U m := by
  unfold pairLimit
  positivity

lemma pairLimit_le_one (C : PauliList D) (U : Finset D) (m : ℕ) : pairLimit C U m ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-- The probability of the test for every protocol with at most `m` Bell pairs. -/
theorem pass_pairs (hC : C.Commuting) (π : Proto (bipOwn U) (some ∅) (Fin C.r → ZMod 2)) {m : ℕ} (hm : π.nBell ≤ m) :
    passProb C π.K π.report ≤ pairLimit C U m := by
  refine (pass_le_uniform_any C π.K π.report hC (kraus_total π) U (2 ^ m) fun β =>
    (rank_pairs π β).trans (Nat.pow_le_pow_right (by norm_num) hm)).trans ?_
  unfold pairLimit
  push_cast
  rcases le_total (chi C.space (U : Set D)) m with h | h
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, inv_one]
    exact min_le_left _ _
  · refine (min_le_right _ _).trans (le_of_eq ?_)
    have h1 : (2 : ℝ) ^ chi C.space (U : Set D) = 2 ^ (chi C.space (U : Set D) - m) * 2 ^ m := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [h1]
    field_simp

/-- **The smallest possible diamond distance**, for every protocol. -/
theorem missing_lower (hC : C.Commuting) (π : Proto (bipOwn U) (some ∅) (Fin C.r → ZMod 2)) {m : ℕ} (hm : π.nBell ≤ m) :
    1 - pairLimit C U m ≤ diamondDist π.K π.report C.proj id := by
  have h1 := pass_ge_diamond_any C π.K π.report hC (kraus_total π) (le_refl _)
  have h2 := pass_pairs hC π hm
  linarith

/-- **The largest possible fidelity on the reference input**, for every protocol. -/
theorem missing_fidelity (hC : C.Commuting) (π : Proto (bipOwn U) (some ∅) (Fin C.r → ZMod 2)) {m : ℕ} (hm : π.nBell ≤ m) :
    fidelity (refOut C π.K π.report) (idealOut C) ≤ pairLimit C U m :=
  (fidelity_le_pass_any C π.K π.report hC).trans (pass_pairs hC π hm)

end Lower

/-! ### Shared random bits instead of the missing pairs -/

section Flip

variable (f : NAnc P anc → Fin 2)

/-- Add a bit to one qubit. -/
def flipK {X : Type} [DecidableEq X] (v : X) (b : Fin 2) (_ : Fin 1) : Matrix (↥({v} : Finset X) → Fin 2) (↥({v} : Finset X) → Fin 2) ℂ :=
  fun x y => if x ⟨v, mem_singleton_self v⟩ = y ⟨v, mem_singleton_self v⟩ + b then 1 else 0

lemma flipK_tp {X : Type} [DecidableEq X] (v : X) (b : Fin 2) : ∑ o, (flipK v b o)ᴴ * flipK v b o = 1 := by
  rw [Fin.sum_univ_one]
  ext x y
  rw [Matrix.mul_apply, ← Equiv.sum_comp (oneE v).symm, Fin.sum_univ_two, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, flipK]
  change star (if (0 : Fin 2) = _ then (1 : ℂ) else 0) * (if (0 : Fin 2) = _ then (1 : ℂ) else 0) +
    star (if (1 : Fin 2) = _ then (1 : ℂ) else 0) * (if (1 : Fin 2) = _ then (1 : ℂ) else 0) = _
  have h : x = y ↔ x ⟨v, mem_singleton_self v⟩ = y ⟨v, mem_singleton_self v⟩ := (oneE v).injective.eq_iff.symm
  by_cases h1 : x ⟨v, mem_singleton_self v⟩ = y ⟨v, mem_singleton_self v⟩
  · rw [if_pos (h.mpr h1), h1]
    generalize y ⟨v, mem_singleton_self v⟩ = c
    revert c b
    rw [Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two] <;> constructor <;> simp
  · rw [if_neg fun h2 => h1 (h.mp h2)]
    revert h1
    generalize y ⟨v, mem_singleton_self v⟩ = c
    generalize x ⟨v, mem_singleton_self v⟩ = d
    revert c d b
    rw [Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two] <;> constructor <;> rw [Fin.forall_fin_two] <;> constructor <;> simp

/-- Every party adds the bits `f` to its ancilla qubits. -/
noncomputable def flipLayer : GLayer (NQ D P anc) (EdgeOk own anc E) :=
  uLayer (fun w : NAnc P anc => ({Sum.inr w} : Finset (NQ D P anc))) (fun w => flipK (Sum.inr w) (f w)) (fun w => flipK_tp _ _)
    (fun i j h => disjoint_singleton.mpr fun h1 => h (Sum.inr_injective h1))
    (fun w => Or.inl ⟨w.1, fun x hx => by
      have h := mem_singleton.mp (show x ∈ ({Sum.inr w} : Finset (NQ D P anc)) from hx)
      rw [h]
      rfl⟩)

noncomputable instance flipOut : Unique (flipLayer (own := own) (E := E) f).Out :=
  inferInstanceAs (Unique ((i : Fin (Fintype.card (NAnc P anc))) → Fin 1))

noncomputable instance flipIdx : Unique (flipLayer (own := own) (E := E) f).KIdx :=
  inferInstanceAs (Unique ((i : Fin (Fintype.card (NAnc P anc))) → Fin 1))

lemma flipLayer_op (o : (flipLayer (own := own) (E := E) f).Out) (a : (flipLayer (own := own) (E := E) f).KIdx) (x y : D → Fin 2)
    (c v : NAnc P anc → Fin 2) :
    (flipLayer (own := own) (E := E) f).op o a (Sum.elim x c) (Sum.elim y v) = if x = y ∧ v = c + f then 1 else 0 := by
  classical
  have h0 : (flipLayer (own := own) (E := E) f).op o a = _ := uLayer_op _ _ _ _ _ o a
  rw [h0]
  unfold uOp
  have h1 : (∀ w : NQ D P anc, (∀ i : NAnc P anc, w ∉ ({Sum.inr i} : Finset (NQ D P anc))) →
      (Sum.elim x c : NQ D P anc → Fin 2) w = (Sum.elim y v : NQ D P anc → Fin 2) w) ↔ x = y := by
    constructor
    · intro h
      exact funext fun q => h (Sum.inl q) fun i => by simp
    · rintro rfl w hw
      rcases w with q | w
      · rfl
      · exact absurd (mem_singleton_self _) (hw w)
  have h2 : ∀ w : NAnc P anc, flipK (Sum.inr w : NQ D P anc) (f w) (o (Fintype.equivFin (NAnc P anc) w))
      (restrictCfg _ (Sum.elim x c)) (restrictCfg _ (Sum.elim y v)) = if v w = (c + f) w then 1 else 0 := by
    intro w
    change (if c w = v w + f w then (1 : ℂ) else 0) = if v w = c w + f w then 1 else 0
    refine if_congr ?_ rfl rfl
    generalize c w = c'
    generalize v w = v'
    generalize f w = f'
    revert c' v' f'
    decide
  by_cases h3 : x = y
  · rw [if_pos (h1.mpr h3)]
    refine (prod_congr rfl fun w _ => h2 w).trans ?_
    by_cases h4 : v = c + f
    · rw [if_pos ⟨h3, h4⟩]
      exact prod_eq_one fun w _ => if_pos (congrFun h4 w)
    · rw [if_neg fun h => h4 h.2]
      obtain ⟨w, hw⟩ := Function.ne_iff.mp h4
      exact prod_eq_zero (mem_univ w) (if_neg hw)
  · rw [if_neg fun h => h3 (h1.mp h), if_neg fun h => h3 h.1]

/-- The operator of a branch after the bits are added. -/
lemma flip_run (T : GTree (NQ D P anc) (EdgeOk own anc E) R) (ψ : (NAnc P anc → Fin 2) → ℂ)
    (o : (flipLayer (own := own) (E := E) f).Out) (a : (flipLayer (own := own) (E := E) f).KIdx) (γ : T.Traj) (b : NAnc P anc → Fin 2) :
    runK (GTree.step (flipLayer f) fun _ => T) ψ (⟨o, a, γ⟩, b) = runK T (fun v => ψ (v + f)) (γ, b) := by
  classical
  ext x y
  change ∑ v, (T.op γ * (flipLayer f).op o a) (Sum.elim x b) (Sum.elim y v) * ψ v =
    ∑ c, T.op γ (Sum.elim x b) (Sum.elim y c) * ψ (c + f)
  simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [sum_split]
  simp only [flipLayer_op]
  refine sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single y]
  · congr 1
    rw [Finset.sum_eq_single (c + f)]
    · rw [if_pos ⟨rfl, rfl⟩, one_mul]
    · intro v _ hv
      rw [if_neg fun h => hv h.2, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  · intro y' _ hy
    rw [Finset.sum_eq_zero, mul_zero]
    intro v _
    rw [if_neg fun h => hy h.1, zero_mul]
  · exact fun h => absurd (mem_univ _) h

end Flip

section Pairs

variable {n : ℕ}

/-- The pairs have no common qubit. -/
lemma pair_unique {bell : Fin n → NAnc P anc × NAnc P anc}
    (hi : Function.Injective fun x : Fin n × Bool => if x.2 then (bell x.1).1 else (bell x.1).2) {i j : Fin n} {w : NAnc P anc}
    (h1 : (bell i).1 = w ∨ (bell i).2 = w) (h2 : (bell j).1 = w ∨ (bell j).2 = w) : i = j := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact congrArg Prod.fst (@hi (i, true) (j, true) (by simpa using h1.trans h2.symm))
  · exact congrArg Prod.fst (@hi (i, true) (j, false) (by simpa using h1.trans h2.symm))
  · exact congrArg Prod.fst (@hi (i, false) (j, true) (by simpa using h1.trans h2.symm))
  · exact congrArg Prod.fst (@hi (i, false) (j, false) (by simpa using h1.trans h2.symm))

/-- The two sides of the pairs agree, and all other qubits are zero. -/
def Agree (bell : Fin n → NAnc P anc × NAnc P anc) (a : NAnc P anc → Fin 2) : Prop :=
  (∀ j, a (bell j).1 = a (bell j).2) ∧ ∀ w, (¬ ∃ j, (bell j).1 = w ∨ (bell j).2 = w) → a w = 0

lemma pairState_pos {bell : Fin n → NAnc P anc × NAnc P anc} {a : NAnc P anc → Fin 2} (h : Agree bell a) :
    pairState bell a = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  classical
  unfold pairState
  rw [prod_congr rfl fun j _ => if_pos (h.1 j), prod_const, card_univ, Fintype.card_fin, prod_eq_one, mul_one]
  intro w _
  by_cases h1 : ∃ j, (bell j).1 = w ∨ (bell j).2 = w
  · rw [if_pos h1]
  · rw [if_neg h1, if_pos (h.2 w h1)]

lemma pairState_neg {bell : Fin n → NAnc P anc × NAnc P anc} {a : NAnc P anc → Fin 2} (h : ¬ Agree bell a) :
    pairState bell a = 0 := by
  classical
  unfold pairState
  by_cases h1 : ∀ j, a (bell j).1 = a (bell j).2
  · have h2 : ∃ w, (¬ ∃ j, (bell j).1 = w ∨ (bell j).2 = w) ∧ a w ≠ 0 := by
      by_contra h3
      push Not at h3
      exact h ⟨h1, fun w hw => h3 w (by push Not at hw; exact hw)⟩
    obtain ⟨w, h3, h4⟩ := h2
    rw [prod_eq_zero (mem_univ w), mul_zero]
    rw [if_neg h3, if_neg h4]
  · push Not at h1
    obtain ⟨j, hj⟩ := h1
    rw [prod_eq_zero (mem_univ j) (if_neg hj), zero_mul]

end Pairs

section Weak

variable {m c : ℕ} (bell : Fin (m + c) → NAnc P anc × NAnc P anc)
  (hi : Function.Injective fun x : Fin (m + c) × Bool => if x.2 then (bell x.1).1 else (bell x.1).2)
  (hx : ∀ j, (bell j).1.1 ≠ (bell j).2.1)

/-- The first `m` pairs. -/
def kept (j : Fin m) : NAnc P anc × NAnc P anc := bell (Fin.castAdd c j)

include hi in
lemma kept_inj : Function.Injective fun x : Fin m × Bool => if x.2 then (kept bell x.1).1 else (kept bell x.1).2 := by
  rintro ⟨i, b⟩ ⟨j, b'⟩ h
  have h1 := @hi (Fin.castAdd c i, b) (Fin.castAdd c j, b') h
  obtain ⟨h2, h3⟩ := Prod.ext_iff.mp h1
  exact Prod.ext (Fin.castAdd_injective m c h2) h3

open Classical in
/-- The bits `z` on both qubits of every missing pair. -/
noncomputable def bitsAt (z : Fin c → Fin 2) (w : NAnc P anc) : Fin 2 :=
  if h : ∃ j : Fin c, (bell (Fin.natAdd m j)).1 = w ∨ (bell (Fin.natAdd m j)).2 = w then z h.choose else 0

include hi in
lemma bitsAt_pair (z : Fin c → Fin 2) (j : Fin c) (w : NAnc P anc)
    (hw : (bell (Fin.natAdd m j)).1 = w ∨ (bell (Fin.natAdd m j)).2 = w) : bitsAt bell z w = z j := by
  have h : ∃ j : Fin c, (bell (Fin.natAdd m j)).1 = w ∨ (bell (Fin.natAdd m j)).2 = w := ⟨j, hw⟩
  unfold bitsAt
  rw [dif_pos h]
  congr 1
  exact Fin.natAdd_injective c m (pair_unique hi h.choose_spec hw)

lemma bitsAt_off (z : Fin c → Fin 2) (w : NAnc P anc)
    (hw : ¬ ∃ j : Fin c, (bell (Fin.natAdd m j)).1 = w ∨ (bell (Fin.natAdd m j)).2 = w) : bitsAt bell z w = 0 := by
  unfold bitsAt
  rw [dif_neg hw]

include hi in
lemma bitsAt_kept (z : Fin c → Fin 2) (j : Fin m) (w : NAnc P anc) (hw : (kept bell j).1 = w ∨ (kept bell j).2 = w) :
    bitsAt bell z w = 0 := by
  refine bitsAt_off bell z w ?_
  rintro ⟨j', hj'⟩
  have h := congrArg Fin.val (pair_unique hi hw hj')
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h
  omega

lemma fin_two_add_self (a : Fin 2) : a + a = 0 := by
  revert a
  decide

lemma fin_two_eq (a b : Fin 2) (h : a + b = 0) : a = b := by
  revert a b
  decide

include hi in
/-- The bits must agree with the configuration on the missing pairs. -/
lemma agree_iff (v : NAnc P anc → Fin 2) (z : Fin c → Fin 2) :
    Agree (kept bell) (v + bitsAt bell z) ↔ Agree bell v ∧ z = fun j => v (bell (Fin.natAdd m j)).1 := by
  have hk : ∀ j : Fin c, ∀ w, ((bell (Fin.natAdd m j)).1 = w ∨ (bell (Fin.natAdd m j)).2 = w) →
      ¬ ∃ j' : Fin m, (kept bell j').1 = w ∨ (kept bell j').2 = w := by
    rintro j w hw ⟨j', hj'⟩
    have h := congrArg Fin.val (pair_unique hi hj' hw)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h
    omega
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j : Fin c, ∀ w, ((bell (Fin.natAdd m j)).1 = w ∨ (bell (Fin.natAdd m j)).2 = w) → v w = z j := by
      intro j w hw
      have h4 := h2 w (hk j w hw)
      rw [Pi.add_apply, bitsAt_pair bell hi z j w hw] at h4
      exact fin_two_eq _ _ h4
    refine ⟨⟨fun j => ?_, fun w hw => ?_⟩, funext fun j => (h3 j _ (Or.inl rfl)).symm⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · have h4 := h1 j
        rw [Pi.add_apply, Pi.add_apply, bitsAt_kept bell hi z j _ (Or.inl rfl), bitsAt_kept bell hi z j _ (Or.inr rfl), add_zero,
          add_zero] at h4
        exact h4
      · rw [h3 j _ (Or.inl rfl), h3 j _ (Or.inr rfl)]
    · have h4 := h2 w fun ⟨j, hj⟩ => hw ⟨_, hj⟩
      rwa [Pi.add_apply, bitsAt_off bell z w fun ⟨j, hj⟩ => hw ⟨_, hj⟩, add_zero] at h4
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    refine ⟨fun j => ?_, fun w hw => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, bitsAt_kept bell hi _ j _ (Or.inl rfl), bitsAt_kept bell hi _ j _ (Or.inr rfl), add_zero,
        add_zero]
      exact h1 _
    · by_cases h3 : ∃ j : Fin c, (bell (Fin.natAdd m j)).1 = w ∨ (bell (Fin.natAdd m j)).2 = w
      · obtain ⟨j, hj⟩ := h3
        rw [Pi.add_apply, bitsAt_pair bell hi _ j w hj]
        rcases hj with rfl | rfl
        · exact fin_two_add_self _
        · rw [h1]
          exact fin_two_add_self _
      · rw [Pi.add_apply, bitsAt_off bell _ w h3, add_zero]
        refine h2 w ?_
        rintro ⟨j, hj⟩
        revert hj
        refine Fin.addCases (fun j hj => hw ⟨j, hj⟩) (fun j hj => h3 ⟨j, hj⟩) j

include hi in
/-- **The Bell state is a superposition of the states with shared random bits.** -/
lemma sum_weak (v : NAnc P anc → Fin 2) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ c * ∑ z, pairState (kept bell) (v + bitsAt bell z) = pairState bell v := by
  classical
  by_cases h : Agree bell v
  · rw [Finset.sum_eq_single fun j => v (bell (Fin.natAdd m j)).1]
    · rw [pairState_pos ((agree_iff bell hi v _).mpr ⟨h, rfl⟩), pairState_pos h, ← pow_add, Nat.add_comm]
    · intro z _ hz
      exact pairState_neg fun h1 => hz ((agree_iff bell hi v z).mp h1).2
    · exact fun h => absurd (mem_univ _) h
  · rw [pairState_neg h, Finset.sum_eq_zero, mul_zero]
    intro z _
    exact pairState_neg fun h1 => h ((agree_iff bell hi v z).mp h1).1

/-- The operations after the shared random bits replace the missing pairs. -/
noncomputable def weakTree (T : GTree (NQ D P anc) (EdgeOk own anc E) R) : GTree (NQ D P anc) (EdgeOk own anc E) R :=
  GTree.coin (2 ^ c) (fun _ => ((2 : ℝ) ^ c)⁻¹) ⟨fun _ => by positivity, by simp⟩ fun i =>
    GTree.step (flipLayer (bitsAt bell (finFunctionFinEquiv.symm i))) fun _ => T

lemma weakTree_sum {M : Type} [AddCommMonoid M] (T : GTree (NQ D P anc) (EdgeOk own anc E) R)
    (F : (weakTree bell T).Traj × (NAnc P anc → Fin 2) → M) :
    ∑ β, F β = ∑ i : Fin (2 ^ c), ∑ γ : T.Traj × (NAnc P anc → Fin 2), F (⟨i, default, default, γ.1⟩, γ.2) := by
  rw [Fintype.sum_prod_type]
  change ∑ β : (Σ i : Fin (2 ^ c), Σ _ : (flipLayer (own := own) (E := E) (bitsAt bell (finFunctionFinEquiv.symm i))).Out,
    (flipLayer (own := own) (E := E) (bitsAt bell (finFunctionFinEquiv.symm i))).KIdx × T.Traj), ∑ b, F (β, b) = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
  rfl

lemma weakTree_run (T : GTree (NQ D P anc) (EdgeOk own anc E) R) (ψ : (NAnc P anc → Fin 2) → ℂ) (i : Fin (2 ^ c))
    (γ : T.Traj × (NAnc P anc → Fin 2)) :
    runK (weakTree bell T) ψ (⟨i, default, default, γ.1⟩, γ.2) = ((Real.sqrt ((2 : ℝ) ^ c)⁻¹ : ℝ) : ℂ) •
      runK T (fun v => ψ (v + bitsAt bell (finFunctionFinEquiv.symm i))) γ := by
  rw [← flip_run (bitsAt bell (finFunctionFinEquiv.symm i)) T ψ default default γ.1 γ.2]
  ext x y
  change ∑ v, (((Real.sqrt ((2 : ℝ) ^ c)⁻¹ : ℝ) : ℂ) • (GTree.step (flipLayer (bitsAt bell (finFunctionFinEquiv.symm i)))
    fun _ => T).op ⟨default, default, γ.1⟩) (Sum.elim x γ.2) (Sum.elim y v) * ψ v = _
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold runK
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]

end Weak

/-! ### The output with shared random bits -/

/-- **Variance.**  A family of operators acts at least as its average. -/
lemma variance {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (A : Z → Matrix Y X ℂ) {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) (q : ℂ)
    (hq : star q = q) (hN : (Fintype.card Z : ℂ) * q = 1) :
    (∑ z, A z * ρ * (A z)ᴴ - q • ((∑ z, A z) * ρ * (∑ z, A z)ᴴ)).PosSemidef := by
  set S := ∑ z, A z with hS
  have h : ∑ z, A z * ρ * (A z)ᴴ - q • (S * ρ * Sᴴ) = ∑ z, (A z - q • S) * ρ * (A z - q • S)ᴴ := by
    have h1 : ∀ z, (A z - q • S) * ρ * (A z - q • S)ᴴ =
        A z * ρ * (A z)ᴴ - q • (A z * ρ * Sᴴ) - q • (S * ρ * (A z)ᴴ) + (q * q) • (S * ρ * Sᴴ) := by
      intro z
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hq, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      abel
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← Matrix.sum_mul,
      ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.conjTranspose_sum, ← hS, Finset.sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, ← mul_assoc, hN, one_mul]
    abel
  rw [h]
  exact Matrix.posSemidef_sum _ fun z _ => hρ.mul_mul_conjTranspose_same _

/-- An exact measurement has the output of the ideal measurement for every input with a reference. -/
lemma measOut_exact {ι R' : Type} [Fintype ι] [Fintype R'] [DecidableEq R'] {C : PauliList D} (hC : C.Commuting)
    (K : ι → Matrix (D → Fin 2) (D → Fin 2) ℂ) (rep : ι → Fin C.r → ZMod 2)
    (hex : ∀ (s : Fin C.r → ZMod 2) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ),
      ∑ β ∈ univ.filter (fun β => rep β = s), K β * ρ * (K β)ᴴ = C.proj s * ρ * C.proj s)
    (ρ : Matrix ((D → Fin 2) × R') ((D → Fin 2) × R') ℂ) : measOut K rep ρ = measOut C.proj id ρ := by
  ext x y
  unfold measOut
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h, ← Finset.sum_filter, ← Finset.sum_filter, ← Matrix.sum_apply, ← Matrix.sum_apply]
    refine congrFun (congrFun (kraus_with_reference (R := R') _ _ K C.proj (fun ρ => ?_) ρ) x.2) y.2
    rw [hex x.1 ρ]
    have h1 : (univ.filter fun s : Fin C.r → ZMod 2 => id s = x.1) = {x.1} := by
      ext s
      simp
    rw [h1, Finset.sum_singleton, t35_proj_herm C hC]
  · rw [if_neg h, if_neg h]

lemma tag_smul {X S R' : Type} [DecidableEq S] [DecidableEq R'] (s : S) (a : ℂ) (K : Matrix X X ℂ) :
    tag R' s (a • K) = a • tag R' s K := by
  ext x y
  simp only [tag, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  split
  · ring
  · rw [mul_zero]

lemma tag_sum {X S R' Z : Type} [DecidableEq S] [DecidableEq R'] [Fintype Z] (s : S) (K : Z → Matrix X X ℂ) :
    tag R' s (∑ z, K z) = ∑ z, tag R' s (K z) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [tag, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  split
  · rfl
  · rw [Finset.sum_const_zero]

lemma runK_smul_sum {Z : Type} [Fintype Z] {ok : QOp (NQ D P anc) → Prop} (T : GTree (NQ D P anc) ok R) (a : ℂ)
    (ψ : Z → (NAnc P anc → Fin 2) → ℂ) (β : T.Traj × (NAnc P anc → Fin 2)) :
    runK T (fun v => a * ∑ z, ψ z v) β = a • ∑ z, runK T (ψ z) β := by
  ext x y
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  unfold runK
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  ring

section Output

variable {m c : ℕ} (bell : Fin (m + c) → NAnc P anc × NAnc P anc)
  (hi : Function.Injective fun x : Fin (m + c) × Bool => if x.2 then (bell x.1).1 else (bell x.1).2)
  (hx : ∀ j, (bell j).1.1 ≠ (bell j).2.1)

/-- **The protocol with `m` of the `m + c` pairs.**  Shared random bits replace the other pairs. -/
noncomputable def weak (T : GTree (NQ D P anc) (EdgeOk own anc E) R) : Proto own E R :=
  make (kept bell) (kept_inj bell hi) (fun j => hx (Fin.castAdd c j)) (weakTree bell T)

/-- **The output with `m` pairs contains the ideal output with weight `2^{-c}`**, for every input with a reference. -/
theorem weak_part {C : PauliList D} (hC : C.Commuting) (T : GTree (NQ D P anc) (EdgeOk own anc E) (Fin C.r → ZMod 2))
    (hT : Extracts C T (pairState bell)) {R' : Type} [Fintype R'] [DecidableEq R']
    {ρ : Matrix ((D → Fin 2) × R') ((D → Fin 2) × R') ℂ} (hρ : ρ.PosSemidef) :
    (measOut (weak bell hi hx T).K (weak bell hi hx T).report ρ - ((((2 : ℝ) ^ c)⁻¹ : ℝ) : ℂ) • measOut C.proj id ρ).PosSemidef := by
  classical
  set q : ℂ := ((((2 : ℝ) ^ c)⁻¹ : ℝ) : ℂ) with hq
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ c with hs
  have hss : s * star s = q := by
    rw [mul_comm, hs, half_pow, hq]
    push_cast
    rfl
  have hqs : star q = q := by
    rw [hq, Complex.star_def, Complex.conj_ofReal]
  have hq0 : (0 : ℂ) ≤ q := by
    rw [hq]
    exact Complex.zero_le_real.mpr (by positivity)
  have hrr : ((Real.sqrt ((2 : ℝ) ^ c)⁻¹ : ℝ) : ℂ) * star ((Real.sqrt ((2 : ℝ) ^ c)⁻¹ : ℝ) : ℂ) = q := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  let A : T.Traj × (NAnc P anc → Fin 2) → Fin (2 ^ c) → Matrix ((Fin C.r → ZMod 2) × ((D → Fin 2) × R')) ((D → Fin 2) × R') ℂ :=
    fun γ i => tag R' (T.report γ.1) (runK T (fun v => pairState (kept bell) (v + bitsAt bell (finFunctionFinEquiv.symm i))) γ)
  have h1 : measOut (weak bell hi hx T).K (weak bell hi hx T).report ρ = q • ∑ γ, ∑ i, A γ i * ρ * (A γ i)ᴴ := by
    rw [measOut_eq]
    have : Unique (weak bell hi hx T).Term := inferInstanceAs (Unique ((w : (weak bell hi hx T).Rest) → Fin 1))
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    refine (weakTree_sum bell T _).trans ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine sum_congr rfl fun γ _ => ?_
    rw [Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h2 : (weak bell hi hx T).K (default, ⟨i, default, default, γ.1⟩, γ.2) = ((Real.sqrt ((2 : ℝ) ^ c)⁻¹ : ℝ) : ℂ) •
        runK T (fun v => pairState (kept bell) (v + bitsAt bell (finFunctionFinEquiv.symm i))) γ := by
      unfold Proto.K
      have h3 : (weak bell hi hx T).start default = pairState (kept bell) := make_start _ _ _ _ _
      dsimp only
      rw [h3]
      exact weakTree_run bell T _ i γ
    have h4 : (weak bell hi hx T).report (default, ⟨i, default, default, γ.1⟩, γ.2) = T.report γ.1 := rfl
    have h7 : ∀ (K' : Matrix (D → Fin 2) (D → Fin 2) ℂ) (r' : Fin C.r → ZMod 2), K' = ((Real.sqrt ((2 : ℝ) ^ c)⁻¹ : ℝ) : ℂ) •
        runK T (fun v => pairState (kept bell) (v + bitsAt bell (finFunctionFinEquiv.symm i))) γ → r' = T.report γ.1 →
        tag R' r' K' * ρ * (tag R' r' K')ᴴ = q • (A γ i * ρ * (A γ i)ᴴ) := by
      rintro K' r' rfl rfl
      rw [tag_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hrr]
    exact h7 _ _ h2 h4
  have h5 : measOut C.proj id ρ = ∑ γ, q • ((∑ i, A γ i) * ρ * (∑ i, A γ i)ᴴ) := by
    rw [← measOut_exact hC (runK T (pairState bell)) (fun γ => T.report γ.1) hT ρ, measOut_eq]
    refine sum_congr rfl fun γ _ => ?_
    have h6 : runK T (pairState bell) γ =
        s • ∑ i : Fin (2 ^ c), runK T (fun v => pairState (kept bell) (v + bitsAt bell (finFunctionFinEquiv.symm i))) γ := by
      rw [← runK_smul_sum]
      congr 1
      funext v
      rw [← sum_weak bell hi v]
      congr 1
      exact (Equiv.sum_comp finFunctionFinEquiv.symm fun z => pairState (kept bell) (v + bitsAt bell z)).symm
    rw [h6, tag_smul, tag_sum, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hss]
  rw [h1, h5, ← smul_sub, ← Finset.sum_sub_distrib]
  refine Matrix.PosSemidef.smul (Matrix.posSemidef_sum _ fun γ _ => variance (A γ) hρ q hqs ?_) hq0
  rw [Fintype.card_fin, hq]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)

end Output

/-- **Corollary 10.**  Consider all protocols that start with at most `m` shared Bell pairs, apply no operation between the two parties,
report a syndrome, and return the data qubits to their positions.  Their other ancilla qubits start in any states of their own.  With
`p = 2^{-max(χ - m, 0)}`, the smallest diamond distance to the ideal measurement of the checks is `1 - p`, the largest fidelity on the
reference input is `p`, and one protocol attains both values. -/
theorem missing_pairs (C : PauliList D) (hC : C.Commuting) (U : Finset D) (m : ℕ) :
    (∀ π : Proto (bipOwn U) (some ∅) (Fin C.r → ZMod 2), π.nBell ≤ m →
      1 - pairLimit C U m ≤ diamondDist π.K π.report C.proj id ∧
        fidelity (refOut C π.K π.report) (idealOut C) ≤ pairLimit C U m) ∧
    ∃ π : Proto (bipOwn U) (some ∅) (Fin C.r → ZMod 2), π.nBell = m ∧
      diamondDist π.K π.report C.proj id = 1 - pairLimit C U m ∧
        fidelity (refOut C π.K π.report) (idealOut C) = pairLimit C U m := by
  refine ⟨fun π hm => ⟨missing_lower hC π hm, missing_fidelity hC π hm⟩, ?_⟩
  obtain ⟨⟨anc, n, bell, hi, hx, terms, vec, hvec, tree⟩, h1, h2⟩ :=
    bell_enough (U := U) hC (m := m + (chi C.space (U : Set D) - m)) (by omega)
  have h1' : n = m + (chi C.space (U : Set D) - m) := h1
  subst h1'
  have h3 := prepared_exact hC _ h2
  set π := weak bell hi hx (prepared ⟨anc, _, bell, hi, hx, terms, vec, hvec, tree⟩) with hπ
  have h4 : diamondDist π.K π.report C.proj id ≤ 1 - pairLimit C U m := by
    refine diamond_of_part (kraus_total π) ?_ (pairLimit_le_one C U m) fun d ρ hρ => weak_part bell hi hx hC _ h3 hρ
    simp only [t35_proj_herm C hC, IntrinsicCost.Upstream.Corollary39.r36_proj_idem C hC]
    exact IntrinsicCost.Upstream.Corollary39.r36_proj_sum C
  have h5 : pairLimit C U m ≤ fidelity (refOut C π.K π.report) (idealOut C) := by
    refine fidelity_ge_part C π.K π.report hC (pairLimit_pos C U m).le ?_
    have h6 := weak_part bell hi hx hC _ h3 (refState_density (D := D)).1
    rw [measOut_ref, measOut_ref, refOut_ideal] at h6
    exact h6
  exact ⟨π, rfl, le_antisymm h4 (missing_lower hC π (le_refl _)), le_antisymm (missing_fidelity hC π (le_refl _)) h5⟩

/-- The two values as a minimum and a maximum over the channels of these protocols. -/
theorem missing_pairs_optimal (C : PauliList D) (hC : C.Commuting) (U : Finset D) (m : ℕ) :
    IsLeast {ε | ∃ π : Proto (bipOwn U) (some ∅) (Fin C.r → ZMod 2), π.nBell ≤ m ∧ ε = diamondDist π.K π.report C.proj id}
      (1 - (2 : ℝ) ^ (-(max ((chi C.space (U : Set D) : ℤ) - m) 0))) ∧
    IsGreatest {F | ∃ π : Proto (bipOwn U) (some ∅) (Fin C.r → ZMod 2), π.nBell ≤ m ∧ F = fidelity (refOut C π.K π.report) (idealOut C)}
      ((2 : ℝ) ^ (-(max ((chi C.space (U : Set D) : ℤ) - m) 0))) := by
  rw [← pairLimit_eq]
  obtain ⟨h1, π, h2, h3, h4⟩ := missing_pairs C hC U m
  refine ⟨⟨⟨π, h2.le, h3.symm⟩, ?_⟩, ⟨π, h2.le, h4.symm⟩, ?_⟩
  · rintro ε ⟨π', h5, rfl⟩
    exact (h1 π' h5).1
  · rintro F ⟨π', h5, rfl⟩
    exact (h1 π' h5).2

end C3.TwoParty
