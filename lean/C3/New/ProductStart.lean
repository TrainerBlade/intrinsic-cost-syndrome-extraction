import C3.New.InteractionTheorem
import C3.New.TreeNetwork

/-!
# Product states of the ancilla qubits are free

* `prepLayer`: every party prepares each of its ancilla qubits outside the Bell pairs in the prescribed state.
* `product_start`: a protocol whose ancilla qubits start in any product state is replaced by a protocol that starts in `|0⟩`, with the
  same reports, the same operations between parties and the same operators on the data qubits.
* `tree_iff_product`: Lemma 12 for protocols whose other ancilla qubits start in any product state.
-/

set_option linter.unusedSectionVars false

namespace C3.TwoParty

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Locc CheckP10

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] {own : D → P} {R : Type}

section Prep

variable {X : Type} [DecidableEq X] (v : X)

/-- Measure a qubit, find `z`, and prepare the vector `φ`. -/
def prepK (φ : Fin 2 → ℂ) (z : Fin 2) : Matrix (↥({v} : Finset X) → Fin 2) (↥({v} : Finset X) → Fin 2) ℂ :=
  fun x y => φ (x ⟨v, mem_singleton_self v⟩) * if y ⟨v, mem_singleton_self v⟩ = z then 1 else 0

/-- The configurations of one qubit. -/
def oneE : (↥({v} : Finset X) → Fin 2) ≃ Fin 2 where
  toFun x := x ⟨v, mem_singleton_self v⟩
  invFun b := fun _ => b
  left_inv x := by
    funext ⟨w, hw⟩
    have h := mem_singleton.mp hw
    subst h
    rfl
  right_inv _ := rfl

lemma prepK_tp {n : ℕ} (φ : Fin n → Fin 2 → ℂ) (h : ∑ k, ∑ b, ‖φ k b‖ ^ 2 = 1) :
    ∑ o : Fin (n * 2), (prepK v (φ (finProdFinEquiv.symm o).1) (finProdFinEquiv.symm o).2)ᴴ *
      prepK v (φ (finProdFinEquiv.symm o).1) (finProdFinEquiv.symm o).2 = 1 := by
  rw [Equiv.sum_comp finProdFinEquiv.symm fun o : Fin n × Fin 2 => (prepK v (φ o.1) o.2)ᴴ * prepK v (φ o.1) o.2, Fintype.sum_prod_type]
  ext x y
  rw [Matrix.sum_apply]
  have h1 : ∀ k : Fin n, (∑ z, (prepK v (φ k) z)ᴴ * prepK v (φ k) z) x y =
      ((∑ b, ‖φ k b‖ ^ 2 : ℝ) : ℂ) * if x = y then 1 else 0 := by
    intro k
    rw [Matrix.sum_apply]
    have h2 : ∀ z, ((prepK v (φ k) z)ᴴ * prepK v (φ k) z) x y = ((∑ b, ‖φ k b‖ ^ 2 : ℝ) : ℂ) *
        ((if x ⟨v, mem_singleton_self v⟩ = z then 1 else 0) * if y ⟨v, mem_singleton_self v⟩ = z then 1 else 0) := by
      intro z
      rw [Matrix.mul_apply, ← Equiv.sum_comp (oneE v).symm]
      push_cast
      rw [Finset.sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [Matrix.conjTranspose_apply]
      unfold prepK
      change star (φ k b * _) * (φ k b * _) = _
      rw [star_mul', apply_ite (star : ℂ → ℂ), star_one, star_zero, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_conj_mul_self]
      change (starRingEnd ℂ) (φ k b) * _ * (φ k b * _) = _
      ring
    simp only [h2]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single (y ⟨v, mem_singleton_self v⟩)]
    · rw [if_pos (rfl : y ⟨v, mem_singleton_self v⟩ = y ⟨v, mem_singleton_self v⟩), mul_one]
      exact if_congr ⟨fun h => (oneE v).injective h, fun h => by rw [h]⟩ rfl rfl
    · intro z _ hz
      rw [if_neg (Ne.symm hz), mul_zero]
    · exact fun h => absurd (mem_univ _) h
  simp only [h1]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, h, Complex.ofReal_one, one_mul, Matrix.one_apply]

end Prep

section Start

variable {E : Option (Set (Site D P × Site D P))} (π : Proto own E R)

/-- The qubit with number `i` outside the pairs. -/
noncomputable def restAt (i : Fin (Fintype.card π.Rest)) : π.Rest := (Fintype.equivFin π.Rest).symm i

/-- Every ancilla qubit outside the pairs is prepared in its state. -/
noncomputable def prepLayer : GLayer (NQ D P π.anc) (EdgeOk own π.anc E) where
  m := Fintype.card π.Rest
  prim i := mkPrim {Sum.inr (restAt π i).1}
    (fun o => prepK (Sum.inr (restAt π i).1) (π.vec (restAt π i) (finProdFinEquiv.symm o).1) (finProdFinEquiv.symm o).2)
    (prepK_tp _ (π.vec (restAt π i)) (π.vec_norm _))
  prim_ok i := Or.inl ⟨(restAt π i).1.1, fun x hx => by
    have h := mem_singleton.mp (show x ∈ ({Sum.inr (restAt π i).1} : Finset (NQ D P π.anc)) from hx)
    rw [h]
    rfl⟩
  disj i j hij := by
    refine disjoint_singleton.mpr fun h => hij ?_
    exact (Fintype.equivFin π.Rest).symm.injective (Subtype.ext (Sum.inr_injective h))

lemma prepLayer_local (i : Fin (prepLayer π).m) : ¬ NCrossing own ((prepLayer π).prim i) := by
  rintro ⟨x, hx, y, hy, hxy⟩
  have h1 := mem_singleton.mp (show x ∈ ({Sum.inr (restAt π i).1} : Finset (NQ D P π.anc)) from hx)
  have h2 := mem_singleton.mp (show y ∈ ({Sum.inr (restAt π i).1} : Finset (NQ D P π.anc)) from hy)
  exact hxy (by rw [h1, h2])

/-- The terms that are prepared. -/
noncomputable def termOf (o : (prepLayer π).Out) : π.Term :=
  Equiv.piCongrLeft (fun w : π.Rest => Fin (π.terms w)) (Fintype.equivFin π.Rest).symm fun i =>
    (finProdFinEquiv.symm (show Fin (π.terms (restAt π i) * 2) from o i)).1

/-- The values that are found before the preparation. -/
noncomputable def foundOf (o : (prepLayer π).Out) (i : Fin (Fintype.card π.Rest)) : Fin 2 :=
  (finProdFinEquiv.symm (show Fin (π.terms (restAt π i) * 2) from o i)).2

lemma termOf_at (o : (prepLayer π).Out) (i : Fin (Fintype.card π.Rest)) :
    termOf π o (restAt π i) = (finProdFinEquiv.symm (show Fin (π.terms (restAt π i) * 2) from o i)).1 :=
  Equiv.piCongrLeft_apply_apply (fun w : π.Rest => Fin (π.terms w)) (Fintype.equivFin π.Rest).symm _ i

lemma prepLayer_op (o : (prepLayer π).Out) (a : (prepLayer π).KIdx) (x y : NQ D P π.anc → Fin 2) :
    (prepLayer π).op o a x y = open Classical in
      if ∀ w, (∀ i, w ≠ Sum.inr (restAt π i).1) → x w = y w then
        ∏ i, (π.vec (restAt π i) (termOf π o (restAt π i)) (x (Sum.inr (restAt π i).1)) *
          if y (Sum.inr (restAt π i).1) = foundOf π o i then 1 else 0) else 0 := by
  classical
  have h := prod_embedOp_apply (Fintype.card π.Rest) (fun i => ({Sum.inr (restAt π i).1} : Finset (NQ D P π.anc)))
    (fun i => prepK (Sum.inr (restAt π i).1) (π.vec (restAt π i) (finProdFinEquiv.symm (show Fin (π.terms (restAt π i) * 2) from o i)).1)
      (finProdFinEquiv.symm (show Fin (π.terms (restAt π i) * 2) from o i)).2) (prepLayer π).disj x y
  refine Eq.trans h ?_
  have h1 : (∀ w, (∀ i, w ∉ ({Sum.inr (restAt π i).1} : Finset (NQ D P π.anc))) → x w = y w) ↔
      ∀ w, (∀ i, w ≠ Sum.inr (restAt π i).1) → x w = y w := by simp only [mem_singleton, ne_eq]
  by_cases h2 : ∀ w, (∀ i, w ≠ Sum.inr (restAt π i).1) → x w = y w
  · rw [if_pos (h1.mpr h2), if_pos h2]
    refine prod_congr rfl fun i _ => ?_
    rw [termOf_at]
    rfl
  · rw [if_neg fun h3 => h2 (h1.mp h3), if_neg h2]

lemma pairState_rest (a : NAnc P π.anc → Fin 2) :
    pairState π.bell a = (∏ j, if a (π.bell j).1 = a (π.bell j).2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
      ∏ w : π.Rest, if a w.1 = 0 then (1 : ℂ) else 0 := by
  rw [← make_start π.bell π.bell_inj π.bell_cross π.tree (fun _ => (0 : Fin 1))]
  rfl

lemma prod_rest (f : π.Rest → ℂ) : ∏ i, f (restAt π i) = ∏ w, f w := Equiv.prod_comp (Fintype.equivFin π.Rest).symm f

lemma rest_surj (w : π.Rest) : ∃ i, restAt π i = w := (Fintype.equivFin π.Rest).symm.surjective w

/-- **The preparation acts on the initial state** as the choice of the terms, if all qubits outside the pairs are found in `0`. -/
lemma prep_start (o : (prepLayer π).Out) (a : (prepLayer π).KIdx) (y' y : D → Fin 2) (c : NAnc P π.anc → Fin 2) :
    ∑ v, (prepLayer π).op o a (Sum.elim y' c) (Sum.elim y v) * pairState π.bell v =
      if y' = y ∧ (∀ i, foundOf π o i = 0) then π.start (termOf π o) c else 0 := by
  classical
  let v₀ : NAnc P π.anc → Fin 2 := fun w =>
    if h : ¬ ∃ j, (π.bell j).1 = w ∨ (π.bell j).2 = w then foundOf π o (Fintype.equivFin π.Rest ⟨w, h⟩) else c w
  have hv1 : ∀ i, v₀ (restAt π i).1 = foundOf π o i := by
    intro i
    have h := (restAt π i).2
    simp only [v₀]
    rw [dif_pos h]
    congr 1
    exact (Fintype.equivFin π.Rest).apply_symm_apply i
  have hv2 : ∀ w, (∃ j, (π.bell j).1 = w ∨ (π.bell j).2 = w) → v₀ w = c w := by
    intro w hw
    simp only [v₀]
    rw [dif_neg (not_not.mpr hw)]
  rw [Finset.sum_eq_single v₀]
  · rw [prepLayer_op, pairState_rest]
    by_cases h1 : y' = y
    · subst h1
      rw [if_pos]
      · have h2 : ∀ i, (if (Sum.elim y' v₀ : NQ D P π.anc → Fin 2) (Sum.inr (restAt π i).1) = foundOf π o i then (1 : ℂ) else 0) = 1 :=
          fun i => if_pos (hv1 i)
        simp only [h2, mul_one]
        have h3 : ∏ i, π.vec (restAt π i) (termOf π o (restAt π i)) ((Sum.elim y' c : NQ D P π.anc → Fin 2) (Sum.inr (restAt π i).1)) =
            ∏ w : π.Rest, π.vec w (termOf π o w) (c w.1) := prod_rest π fun w => π.vec w (termOf π o w) (c w.1)
        have h4 : ∏ w : π.Rest, (if v₀ w.1 = 0 then (1 : ℂ) else 0) = if ∀ i, foundOf π o i = 0 then 1 else 0 := by
          rw [← prod_rest π fun w => if v₀ w.1 = 0 then (1 : ℂ) else 0]
          simp only [hv1]
          by_cases h5 : ∀ i, foundOf π o i = 0
          · rw [if_pos h5]
            exact prod_eq_one fun i _ => if_pos (h5 i)
          · rw [if_neg h5]
            push Not at h5
            obtain ⟨i, hi⟩ := h5
            exact prod_eq_zero (mem_univ i) (if_neg hi)
        have h5 : ∀ j, (if v₀ (π.bell j).1 = v₀ (π.bell j).2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) =
            if c (π.bell j).1 = c (π.bell j).2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
          intro j
          rw [hv2 _ ⟨j, Or.inl rfl⟩, hv2 _ ⟨j, Or.inr rfl⟩]
        rw [h3, h4]
        simp only [h5]
        unfold Proto.start
        by_cases h6 : ∀ i, foundOf π o i = 0
        · rw [if_pos h6, if_pos ⟨trivial, h6⟩, mul_one, mul_comm]
        · rw [if_neg h6, if_neg fun h => h6 h.2, mul_zero, mul_zero]
      · intro w hw
        rcases w with q | w
        · rfl
        · refine (hv2 w ?_).symm
          by_contra h
          obtain ⟨i, hi⟩ := rest_surj π ⟨w, h⟩
          exact hw i (by rw [hi])
    · rw [if_neg, zero_mul, if_neg fun h => h1 h.1]
      intro h
      exact h1 (funext fun q => h (Sum.inl q) fun i => Sum.inl_ne_inr)
  · intro v _ hv
    rw [prepLayer_op]
    by_cases h : ∀ w, (∀ i, w ≠ Sum.inr (restAt π i).1) → (Sum.elim y' c : NQ D P π.anc → Fin 2) w = (Sum.elim y v : NQ D P π.anc → Fin 2) w
    · rw [if_pos h]
      have h1 : ∃ i, v (restAt π i).1 ≠ foundOf π o i := by
        by_contra h2
        push Not at h2
        refine hv (funext fun w => ?_)
        by_cases h3 : ∃ j, (π.bell j).1 = w ∨ (π.bell j).2 = w
        · rw [hv2 w h3]
          refine (h (Sum.inr w) fun i hi => ?_).symm
          exact (restAt π i).2 (Sum.inr_injective hi ▸ h3)
        · obtain ⟨i, hi⟩ := rest_surj π ⟨w, h3⟩
          have h4 : (restAt π i).1 = w := by rw [hi]
          rw [← h4, h2, hv1]
      obtain ⟨i, hi⟩ := h1
      rw [Finset.prod_eq_zero (mem_univ i), zero_mul]
      rw [if_neg (show ¬ (Sum.elim y v : NQ D P π.anc → Fin 2) (Sum.inr (restAt π i).1) = foundOf π o i from hi), mul_zero]
    · rw [if_neg h, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- The protocol that first prepares the product state. -/
noncomputable def prepared : GTree (NQ D P π.anc) (EdgeOk own π.anc E) R := GTree.step (prepLayer π) fun _ => π.tree

/-- **Product states are free.**  Starting from `|0⟩` on all ancilla qubits outside the Bell pairs, every branch is zero or acts as a
branch of the protocol with the product state, with the same report, operations and layers between the parties. -/
theorem prepared_run (β : (prepared π).Traj × (NAnc P π.anc → Fin 2)) :
    ∃ β' : π.Branch, (prepared π).report β.1 = π.report β' ∧
      (runK (prepared π) (pairState π.bell) β = 0 ∨ runK (prepared π) (pairState π.bell) β = π.K β') ∧
      (prepared π).countWith (NCrossing own) β.1 = π.crossCount β' ∧
      (prepared π).layersWith (NCrossing own) β.1 = π.crossLayers β' := by
  classical
  obtain ⟨⟨o, a, γ⟩, b⟩ := β
  refine ⟨(termOf π o, γ, b), rfl, ?_, ?_, ?_⟩
  · have h1 : ∀ x y, runK (prepared π) (pairState π.bell) (⟨o, a, γ⟩, b) x y =
        if ∀ i, foundOf π o i = 0 then π.K (termOf π o, γ, b) x y else 0 := by
      intro x y
      change ∑ v, (π.tree.op γ * (prepLayer π).op o a) (Sum.elim x b) (Sum.elim y v) * pairState π.bell v = _
      simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      rw [sum_split]
      simp only [prep_start]
      by_cases h2 : ∀ i, foundOf π o i = 0
      · rw [if_pos h2]
        change _ = ∑ c, π.tree.op γ (Sum.elim x b) (Sum.elim y c) * π.start (termOf π o) c
        refine sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single y]
        · rw [if_pos ⟨rfl, h2⟩]
        · intro y' _ hy'
          rw [if_neg fun h => hy' h.1, mul_zero]
        · exact fun h => absurd (mem_univ _) h
      · rw [if_neg h2]
        refine sum_eq_zero fun c _ => sum_eq_zero fun y' _ => ?_
        rw [if_neg fun h => h2 h.2, mul_zero]
    by_cases h2 : ∀ i, foundOf π o i = 0
    · right
      ext x y
      rw [h1, if_pos h2]
    · left
      ext x y
      rw [h1, if_neg h2, Matrix.zero_apply]
  · change (univ.filter fun i => NCrossing own ((prepLayer π).prim i)).card + π.tree.countWith (NCrossing own) γ = _
    rw [filter_false_of_mem fun i _ => prepLayer_local π i, card_empty, Nat.zero_add]
    rfl
  · change (if ∃ i, NCrossing own ((prepLayer π).prim i) then 1 else 0) + π.tree.layersWith (NCrossing own) γ = _
    rw [if_neg fun ⟨i, hi⟩ => prepLayer_local π i hi, Nat.zero_add]
    rfl

/-- The initial state with Bell pairs is normalized. -/
lemma pairState_norm {n : ℕ} {anc : P → ℕ} (bell : Fin n → NAnc P anc × NAnc P anc)
    (hi : Function.Injective fun x : Fin n × Bool => if x.2 then (bell x.1).1 else (bell x.1).2)
    (hx : ∀ j, (bell j).1.1 ≠ (bell j).2.1) (own : D → P) : ∑ a, star (pairState bell a) * pairState bell a = 1 :=
  init_norm (⟨anc, n, bell, hi, hx, GTree.stop ()⟩ : NetProtocol own none Unit)

/-- Exactness does not depend on the preparation either. -/
theorem prepared_exact {C : PauliList D} (hC : C.Commuting) (π : Proto own E (Fin C.r → ZMod 2)) (hex : π.IsExact C) :
    Extracts C (prepared π) (pairState π.bell) := by
  refine extracts_of_scalar hC _ _ (pairState_norm π.bell π.bell_inj π.bell_cross own) fun β => ?_
  obtain ⟨β', h1, h2, -, -⟩ := prepared_run π β
  obtain ⟨c, hc⟩ := scalar_of_mix hC π.tree π.start hex β'
  rcases h2 with h2 | h2
  · exact ⟨0, by rw [h2, zero_smul]⟩
  · refine ⟨c, h2.trans (hc.trans ?_)⟩
    rw [h1]
    rfl

end Start

/-! ### The two forms of the model -/

section Forms

variable {anc : P → ℕ} {ok ok' : QOp (NQ D P anc) → Prop}

/-- Another description of the allowed operations. -/
theorem extracts_cast {C : PauliList D} (hC : C.Commuting) (h : ∀ p, ok p → ok' (Reg.mapOp (Function.Embedding.refl _) p))
    (T : GTree (NQ D P anc) ok (Fin C.r → ZMod 2)) (ψ : (NAnc P anc → Fin 2) → ℂ) (hψ : ∑ a, star (ψ a) * ψ a = 1)
    (hex : Extracts C T ψ) : Extracts C (Reg.mapTree (Function.Embedding.refl _) h T) ψ := by
  refine extracts_of_scalar hC _ _ hψ ?_
  rintro ⟨β, b⟩
  obtain ⟨β', rfl⟩ := (Reg.mapTraj (Function.Embedding.refl _) h T).surjective β
  obtain ⟨c, hc⟩ := scalar_of_extracts hC _ _ hex (β', b)
  refine ⟨c, ?_⟩
  dsimp only
  rw [Reg.mapTree_report, ← hc]
  ext x y
  unfold runK
  refine sum_congr rfl fun v _ => ?_
  congr 1
  dsimp only
  rw [Reg.mapTree_op, Reg.widen_apply]
  · rfl
  · exact fun w hw => absurd ⟨w, rfl⟩ hw

lemma refl_local {p : QOp (NQ D P anc)} (h : ∃ v, ∀ x ∈ p.sites, nOwner own x = v) :
    ∃ v, ∀ x ∈ (Reg.mapOp (Function.Embedding.refl _) p).sites, nOwner own x = v := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v, fun x hx => ?_⟩
  obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
  exact hv x' hx'

lemma edge_of_net (p : QOp (NQ D P anc)) (h : NetOk own anc (some ∅) p) :
    EdgeOk own anc (some ∅) (Reg.mapOp (Function.Embedding.refl _) p) := by
  rcases h with h | ⟨-, -, x, y, h, -⟩
  · exact Or.inl (refl_local h)
  · exact absurd h (Set.notMem_empty _)

lemma net_of_edge (p : QOp (NQ D P anc)) (h : EdgeOk own anc (some ∅) p) :
    NetOk own anc (some ∅) (Reg.mapOp (Function.Embedding.refl _) p) := by
  rcases h with h | ⟨-, -, h⟩
  · exact Or.inl (refl_local h)
  · obtain ⟨x, y, h1, -⟩ := h _ rfl
    exact absurd h1 (Set.notMem_empty _)

/-- A protocol in the form of `NetProtocol` without operations between parties. -/
noncomputable def ofNet (π : NetProtocol own (some ∅) R) : Proto own (some ∅) R :=
  make π.bell π.bell_inj π.bell_cross (Reg.mapTree (Function.Embedding.refl _) edge_of_net π.tree)

theorem ofNet_exact {C : PauliList D} (hC : C.Commuting) (π : NetProtocol own (some ∅) (Fin C.r → ZMod 2)) (hex : π.IsExact C) :
    (ofNet π).IsExact C :=
  make_exact π.bell π.bell_inj π.bell_cross _ (extracts_cast hC edge_of_net π.tree π.initAmp (init_norm π) hex)

/-- The protocol that first prepares the product states, in the form of `NetProtocol`. -/
noncomputable def toNet (π : Proto own (some ∅) R) : NetProtocol own (some ∅) R where
  anc := π.anc
  nBell := π.nBell
  bell := π.bell
  bell_inj := π.bell_inj
  bell_cross := π.bell_cross
  tree := Reg.mapTree (Function.Embedding.refl _) net_of_edge (prepared π)

theorem toNet_exact {C : PauliList D} (hC : C.Commuting) (π : Proto own (some ∅) (Fin C.r → ZMod 2)) (hex : π.IsExact C) :
    (toNet π).IsExact C :=
  extracts_cast hC net_of_edge (prepared π) (pairState π.bell) (pairState_norm π.bell π.bell_inj π.bell_cross own) (prepared_exact hC π hex)

end Forms

/-- **Lemma 12 with product states.**  The parties are the vertices of a tree, share Bell pairs on its edges, and apply no operation
between parties.  All other ancilla qubits start in any states of their own.  An exact protocol with `b e` pairs on every edge `e`
exists if and only if `b e` is at least the cost of the bipartition of the data qubits that `e` defines. -/
theorem tree_iff_product {C : PauliList D} (hC : C.Commuting) (own : D → P) {T : SimpleGraph P} (hT : T.IsTree) (b : Sym2 P → ℕ) :
    (∃ π : Proto own (some ∅) (Fin C.r → ZMod 2), π.IsExact C ∧ (∀ j, T.Adj (π.bell j).1.1 (π.bell j).2.1) ∧
        ∀ e ∈ T.edgeSet, open Classical in (univ.filter fun j => s((π.bell j).1.1, (π.bell j).2.1) = e).card = b e) ↔
      ∀ e ∈ T.edgeSet, chi C.space (sideData T own e) ≤ b e := by
  constructor
  · rintro ⟨π, h1, h2, h3⟩ e he
    rw [← h3 e he]
    exact Tree.edge_need hC hT (toNet π) (toNet_exact hC π h1) h2 e he
  · intro hb
    obtain ⟨π, h1, -, h2, h3⟩ := (Tree.tree_iff hC own hT b).mpr hb
    exact ⟨ofNet π, ofNet_exact hC π h1, h2, h3⟩

end C3.TwoParty
