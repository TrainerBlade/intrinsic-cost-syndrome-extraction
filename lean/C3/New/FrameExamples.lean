import C3.New.FrameTransfer

/-!
# Pauli frames and Schmidt ranks; the limits of the tests

*Schmidt rank.*  An operator on the data qubits is a vector on two copies of them, the outputs and the inputs
(`legVec`).  `frame_rank` says that a Pauli operator on the outputs, or any other product of invertible
single-qubit operators, does not change the Schmidt rank for any bipartition of the outputs and the inputs, even
one that separates the outputs from the inputs.  `frame_spectrum` is the same for the Schmidt coefficients.

*Limits.*  Each statement gives a circuit.
* `one_sector`: a test on one joint eigenspace does not suffice.  The circuit without operations returns the
  syndrome of this eigenspace and leaves every state in it unchanged.
* `one_basis`: a test on one basis of every joint eigenspace does not suffice.  For checks that are products of `Z`
  the separate readout of all qubits preserves every computational basis state and returns the syndrome with the
  correct distribution for every input.  It erases the coherence between the basis states of one eigenspace, so it
  is not exact.
* `hidden_correction`: a correction that depends on a Kraus operator that no outcome records does not suffice.
* `entangling_correction`: with an entangling correction the bound of Theorem 13 fails.  A single SWAP gate across
  the bipartition and measurements inside the two sides measure four generators with intrinsic cost four.
-/

set_option linter.unusedSectionVars false

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Schmidt rank for every bipartition of outputs and inputs -/

section Legs

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The coefficients of a vector on the qubits `X` for the bipartition into `W` and its complement. -/
noncomputable def coeff (W : Finset X) (φ : (X → Fin 2) → ℂ) : Matrix (↥W → Fin 2) ({x // x ∉ W} → Fin 2) ℂ :=
  fun a b => φ (glueCfg W a b)

/-- Configurations of the two sides are configurations of all qubits. -/
noncomputable def glueEquiv (W : Finset X) : (↥W → Fin 2) × ({x // x ∉ W} → Fin 2) ≃ (X → Fin 2) where
  toFun p := glueCfg W p.1 p.2
  invFun x := (fun w => x w.1, fun w => x w.1)
  left_inv p := by
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · exact dif_pos w.2
    · exact dif_neg w.2
  right_inv x := by
    funext v
    by_cases h : v ∈ W
    · exact dif_pos h
    · exact dif_neg h

lemma glue_in (W : Finset X) (a : ↥W → Fin 2) (b : {x // x ∉ W} → Fin 2) (w : ↥W) : glueCfg W a b w.1 = a w :=
  dif_pos w.2

lemma glue_out (W : Finset X) (a : ↥W → Fin 2) (b : {x // x ∉ W} → Fin 2) (w : {x // x ∉ W}) :
    glueCfg W a b w.1 = b w := dif_neg w.2

/-- A product operator acts separately on the two sides. -/
lemma coeff_locOp (W : Finset X) (u : X → Matrix (Fin 2) (Fin 2) ℂ) (φ : (X → Fin 2) → ℂ) :
    coeff W (locOp u *ᵥ φ) = locOp (fun w : ↥W => u w.1) * coeff W φ * (locOp fun w : {x // x ∉ W} => u w.1)ᵀ := by
  ext a b
  change ∑ z, locOp u (glueCfg W a b) z * φ z = _
  rw [← Equiv.sum_comp (glueEquiv W), Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  have e : locOp u (glueCfg W a b) (glueCfg W a' b') =
      locOp (fun w : ↥W => u w.1) a a' * locOp (fun w : {x // x ∉ W} => u w.1) b b' := by
    unfold locOp
    rw [← Finset.prod_mul_prod_compl W, ← Finset.prod_coe_sort W,
      Finset.prod_subtype (p := fun x => x ∉ W) Wᶜ fun x => by simp]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => ?_) (Finset.prod_congr rfl fun w _ => ?_)
    · rw [glue_in W a b w, glue_in W a' b' w]
    · rw [glue_out W a b w, glue_out W a' b' w]
  change locOp u (glueCfg W a b) (glueCfg W a' b') * φ (glueCfg W a' b') =
    locOp (fun w : ↥W => u w.1) a a' * φ (glueCfg W a' b') * locOp (fun w : {x // x ∉ W} => u w.1) b b'
  rw [e]
  ring

/-- **Invertible single-qubit operators do not change the Schmidt rank.** -/
theorem coeff_rank (W : Finset X) (u u' : X → Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ v, u' v * u v = 1)
    (φ : (X → Fin 2) → ℂ) : (coeff W (locOp u *ᵥ φ)).rank = (coeff W φ).rank := by
  refine le_antisymm ?_ ?_
  · rw [coeff_locOp]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have e : φ = locOp u' *ᵥ (locOp u *ᵥ φ) := by
      rw [Matrix.mulVec_mulVec, locOp_mul]
      simp only [h]
      rw [locOp_one, Matrix.one_mulVec]
    conv_lhs => rw [e, coeff_locOp]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- **Single-qubit unitaries do not change the Schmidt coefficients**: the eigenvalues of `M M†` agree with
multiplicities, where `M` is the matrix of the coefficients. -/
theorem coeff_spectrum (W : Finset X) (u : X → Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ v, (u v)ᴴ * u v = 1)
    (φ : (X → Fin 2) → ℂ) :
    (coeff W (locOp u *ᵥ φ) * (coeff W (locOp u *ᵥ φ))ᴴ).charpoly = (coeff W φ * (coeff W φ)ᴴ).charpoly := by
  set A := locOp fun w : ↥W => u w.1 with hA
  set B := (locOp fun w : {x // x ∉ W} => u w.1)ᵀ with hB
  have hA1 : Aᴴ * A = 1 := by
    rw [hA, locOp_conjTranspose, locOp_mul]
    simp only [h]
    exact locOp_one
  have hA2 : A * Aᴴ = 1 := mul_eq_one_comm.mp hA1
  have hB1 : B * Bᴴ = 1 := by
    have h1 : (locOp fun w : {x // x ∉ W} => u w.1)ᴴ * (locOp fun w : {x // x ∉ W} => u w.1) = 1 := by
      rw [locOp_conjTranspose, locOp_mul]
      simp only [h]
      exact locOp_one
    have h2 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h2
    exact h2
  have e : coeff W (locOp u *ᵥ φ) * (coeff W (locOp u *ᵥ φ))ᴴ = A * (coeff W φ * (coeff W φ)ᴴ) * Aᴴ := by
    rw [coeff_locOp, ← hA, ← hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc A * coeff W φ * B * (Bᴴ * ((coeff W φ)ᴴ * Aᴴ)) = A * coeff W φ * (B * Bᴴ) * ((coeff W φ)ᴴ * Aᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hA1, Matrix.mul_one]

variable {D : Type} [Fintype D] [DecidableEq D]

/-- An operator on the data qubits as a vector on the outputs (left) and the inputs (right). -/
def legVec (A : Matrix (D → Fin 2) (D → Fin 2) ℂ) : (D ⊕ D → Fin 2) → ℂ :=
  fun z => A (fun q => z (Sum.inl q)) (fun q => z (Sum.inr q))

lemma legVec_mul (u : D → Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    legVec (locOp u * A) = locOp (Sum.elim u fun _ => 1) *ᵥ legVec A := by
  funext z
  change (locOp u * A) _ _ = ∑ z', locOp (Sum.elim u fun _ => 1) z z' * legVec A z'
  rw [Matrix.mul_apply, ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow D D (Fin 2)).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single fun q => z (Sum.inr q)]
  · have e : locOp (Sum.elim u fun _ => 1) z ((Equiv.sumArrowEquivProdArrow D D (Fin 2)).symm (x, fun q => z (Sum.inr q))) =
        locOp u (fun q => z (Sum.inl q)) x := by
      unfold locOp
      rw [Fintype.prod_sum_type]
      have h1 : ∏ q : D, (Sum.elim u (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.inr q)) (z (Sum.inr q))
          ((Equiv.sumArrowEquivProdArrow D D (Fin 2)).symm (x, fun q => z (Sum.inr q)) (Sum.inr q)) = 1 :=
        Finset.prod_eq_one fun q _ => Matrix.one_apply_eq _
      rw [h1, mul_one]
      rfl
    rw [e]
    rfl
  · intro y _ hy
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hy
    have e : locOp (Sum.elim u fun _ => 1) z ((Equiv.sumArrowEquivProdArrow D D (Fin 2)).symm (x, y)) = 0 := by
      unfold locOp
      exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr q)) (Matrix.one_apply_ne (Ne.symm hq))
    rw [e, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Removing a Pauli frame preserves the Schmidt rank for every bipartition of the outputs and the inputs.** -/
theorem frame_rank (v : BinVec D) (A : Matrix (D → Fin 2) (D → Fin 2) ℂ) (W : Finset (D ⊕ D)) :
    (coeff W (legVec ((pauliOp v)ᴴ * A))).rank = (coeff W (legVec A)).rank := by
  rw [pauliOp_herm, pauliOp_eq_locOp, legVec_mul]
  refine coeff_rank W _ (Sum.elim (fun q => pauli1 (v (q, 0)) (v (q, 1))) fun _ => 1) ?_ _
  rintro (q | q)
  · exact pauli1_sq _ _
  · exact Matrix.one_mul _

/-- It also preserves the Schmidt coefficients. -/
theorem frame_spectrum (v : BinVec D) (A : Matrix (D → Fin 2) (D → Fin 2) ℂ) (W : Finset (D ⊕ D)) :
    (coeff W (legVec ((pauliOp v)ᴴ * A)) * (coeff W (legVec ((pauliOp v)ᴴ * A)))ᴴ).charpoly =
      (coeff W (legVec A) * (coeff W (legVec A))ᴴ).charpoly := by
  rw [pauliOp_herm, pauliOp_eq_locOp, legVec_mul]
  refine coeff_spectrum W _ ?_ _
  rintro (q | q)
  · change (pauli1 _ _)ᴴ * pauli1 _ _ = 1
    rw [pauli1_herm, pauli1_sq]
  · change (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1
    rw [Matrix.conjTranspose_one, Matrix.one_mul]

end Legs

/-! ### Circuits that act on the data qubits only -/

section DataOnly

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V} {R : Type}

/-- A circuit whose operators act on the data qubits only: the ancilla qubits stay in `|0⟩`. -/
lemma zeroStart_data (T : GTree V (HwLocal G) R) (M : T.Traj → Matrix (D → Fin 2) (D → Fin 2) ℂ)
    (hM : ∀ β x y b, T.op β (fullCfg pos x b) (fullCfg pos y 0) = if b = 0 then M β x y else 0)
    (β : (zeroStart pos T).FTraj) : (zeroStart pos T).K β = if β.2.2 = 0 then M β.2.1 else 0 := by
  ext x y
  rw [zeroStart_K]
  refine (mul_detM_apply _ _ _ _).trans ((hM β.2.1 x y β.2.2).trans ?_)
  by_cases h : β.2.2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, Matrix.zero_apply]

lemma zeroStart_output [DecidableEq R] (T : GTree V (HwLocal G) R) (M : T.Traj → Matrix (D → Fin 2) (D → Fin 2) ℂ)
    (hM : ∀ β x y b, T.op β (fullCfg pos x b) (fullCfg pos y 0) = if b = 0 then M β x y else 0) (s : R)
    (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    outputState (zeroStart pos T) s ρ = ∑ β, if T.report β = s then M β * ρ * (M β)ᴴ else 0 := by
  classical
  rw [outputState_eq, Finset.sum_filter]
  have : Unique ((w : Anc pos) → Fin ((zeroStart pos T).ancK w)) :=
    ⟨⟨fun _ => (0 : Fin 1)⟩, fun k => funext fun w => Subsingleton.elim (α := Fin 1) _ _⟩
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single 0]
  · change (if T.report β = s then (zeroStart pos T).K (default, β, 0) * ρ * ((zeroStart pos T).K (default, β, 0))ᴴ
      else 0) = _
    rw [zeroStart_data T M hM, if_pos rfl]
  · intro b _ hb
    rw [zeroStart_data T M hM, if_neg hb, Matrix.zero_mul, Matrix.zero_mul, ite_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! #### One eigenspace -/

/-- The circuit without operations that returns the label `t`. -/
noncomputable def idle (G : SimpleGraph V) (pos : D ↪ V) (t : R) : HwCircuit G pos R := zeroStart pos (GTree.stop t)

lemma idle_op (t : R) (β : (GTree.stop t : GTree V (HwLocal G) R).Traj) (x y : D → Fin 2) (b : Anc pos → Fin 2) :
    (GTree.stop t : GTree V (HwLocal G) R).op β (fullCfg pos x b) (fullCfg pos y 0) =
      if b = 0 then (1 : Matrix (D → Fin 2) (D → Fin 2) ℂ) x y else 0 := by
  classical
  change (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) (fullCfg pos x b) (fullCfg pos y 0) = _
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases h : b = 0
  · by_cases h2 : x = y
    · rw [if_pos h, if_pos h2, if_pos (by rw [h, h2])]
    · rw [if_pos h, if_neg h2, if_neg fun h3 => h2 ((fullCfg_inj pos).mp h3).1]
  · rw [if_neg h, if_neg fun h3 => h ((fullCfg_inj pos).mp h3).2]

lemma idle_output [DecidableEq R] (t s : R) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    outputState (idle G pos t) s ρ = if t = s then ρ else 0 := by
  refine (zeroStart_output (GTree.stop t) (fun _ => 1) (fun β x y b => idle_op t β x y b) s ρ).trans ?_
  refine (Fintype.sum_unique (ι := Unit) _).trans ?_
  change (if t = s then 1 * ρ * (1 : Matrix (D → Fin 2) (D → Fin 2) ℂ)ᴴ else 0) = _
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **Testing a single joint eigenspace does not suffice.**  The circuit without operations returns the syndrome of
this eigenspace with certainty and changes no state, but it is not exact as soon as there is a second syndrome. -/
theorem one_sector (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (hC : C.Commuting) (t : Fin C.r → ZMod 2) :
    (∀ ρ, outputState (idle G pos t) t ρ = ρ ∧ ∀ s, s ≠ t → outputState (idle G pos t) s ρ = 0) ∧
    (idle G pos t).depth = 0 ∧ (C.Indep → 0 < C.r → ¬ (idle G pos t).IsExact C) := by
  refine ⟨fun ρ => ⟨(idle_output t t ρ).trans (if_pos rfl), fun s hs => (idle_output t s ρ).trans (if_neg (Ne.symm hs))⟩,
    ?_, fun hI hr h => ?_⟩
  · unfold HwCircuit.depth
    exact Nat.le_zero.mp (Finset.sup_le fun β _ => le_rfl)
  · have h1 : ∃ s : Fin C.r → ZMod 2, s ≠ t := by
      refine ⟨Function.update t ⟨0, hr⟩ (t ⟨0, hr⟩ + 1), fun h2 => ?_⟩
      have h3 := congrFun h2 ⟨0, hr⟩
      rw [Function.update_self] at h3
      exact one_ne_zero (add_eq_left.mp h3)
    obtain ⟨s, hs⟩ := h1
    have h2 := h s 1
    rw [← outputState_eq, (idle_output t s _).trans (if_neg (Ne.symm hs)), Matrix.mul_one, proj_mul_proj C hC,
      if_pos rfl] at h2
    exact IntrinsicCost.Upstream.Corollary39.a2_proj_ne C hC hI s h2.symm

/-! #### One basis -/

/-- The circuit that reads out every data qubit in the `Z` basis and returns a function of the outcomes. -/
noncomputable def zReadout (G : SimpleGraph V) (pos : D ↪ V) (f : (D → Fin 2) → R) : HwCircuit G pos R :=
  zeroStart pos (GTree.step (siteLayer G pos (fun _ : D => projZ) fun _ => projZ_tp) fun o =>
    GTree.stop (f fun q => (show Fin (Fintype.card D) → Fin 2 from o) (Fintype.equivFin D q)))

lemma locOp_projZ (o x y : D → Fin 2) : locOp (fun q => projZ (o q)) x y = if x = y ∧ x = o then 1 else 0 := by
  unfold locOp projZ
  by_cases h : x = y ∧ x = o
  · rw [if_pos h]
    exact Finset.prod_eq_one fun q _ => if_pos ⟨congrFun h.1 q, congrFun h.2 q⟩
  · rw [if_neg h]
    by_cases h1 : x = y
    · have h2 : x ≠ o := fun h3 => h ⟨h1, h3⟩
      obtain ⟨q, hq⟩ := Function.ne_iff.mp h2
      exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg fun h3 => hq h3.2)
    · obtain ⟨q, hq⟩ := Function.ne_iff.mp h1
      exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg fun h3 => hq h3.1)

/-- **The readout keeps the diagonal of the state and erases the rest.** -/
theorem zReadout_output [DecidableEq R] (f : (D → Fin 2) → R) (s : R) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ)
    (x y : D → Fin 2) : outputState (zReadout G pos f) s ρ x y = if x = y ∧ f x = s then ρ x x else 0 := by
  classical
  set L := siteLayer G pos (fun _ : D => projZ) fun _ => projZ_tp with hL
  set e := Fintype.equivFin D with he
  let T : GTree V (HwLocal G) R := GTree.step L fun o =>
    GTree.stop (f fun q => (show Fin (Fintype.card D) → Fin 2 from o) (e q))
  let M : T.Traj → Matrix (D → Fin 2) (D → Fin 2) ℂ := fun β =>
    locOp fun q => projZ ((show Fin (Fintype.card D) → Fin 2 from β.1) (e q))
  have hM : ∀ β x y b, T.op β (fullCfg pos x b) (fullCfg pos y 0) = if b = 0 then M β x y else 0 := by
    rintro ⟨o, a, u⟩ x y b
    change ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * L.op o a) _ _ = _
    rw [Matrix.one_mul]
    exact siteLayer_op _ _ o a x y b 0
  refine (congrFun (congrFun (zeroStart_output T M hM s ρ) x) y).trans ?_
  rw [Matrix.sum_apply]
  have hE : ∀ o : D → Fin 2, ∀ z w, (locOp (fun q => projZ (o q)) * ρ * (locOp fun q => projZ (o q))ᴴ) z w =
      if z = w ∧ z = o then ρ z z else 0 := by
    intro o z w
    have e1 : (locOp (fun q => projZ (o q)) * ρ) z w = if z = o then ρ z w else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single z]
      · rw [locOp_projZ]
        by_cases h1 : z = o
        · rw [if_pos h1, if_pos ⟨rfl, h1⟩, one_mul]
        · rw [if_neg h1, if_neg fun h3 => h1 h3.2, zero_mul]
      · intro z' _ hz
        rw [locOp_projZ, if_neg fun h3 => hz h3.1.symm, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [Matrix.mul_apply, Finset.sum_eq_single w]
    · rw [Matrix.conjTranspose_apply, locOp_projZ, e1]
      by_cases h1 : z = o
      · by_cases h2 : w = o
        · rw [if_pos h1, if_pos ⟨rfl, h2⟩, if_pos ⟨h1.trans h2.symm, h1⟩, star_one, mul_one, h1, h2]
        · rw [if_neg (fun h3 : w = w ∧ w = o => h2 h3.2), if_neg (fun h3 : z = w ∧ z = o => h2 (h3.1 ▸ h3.2)),
            star_zero, mul_zero]
      · rw [if_neg h1, if_neg (fun h3 : z = w ∧ z = o => h1 h3.2), zero_mul]
    · intro w' _ hw
      rw [Matrix.conjTranspose_apply, locOp_projZ, if_neg fun h3 => hw h3.1.symm, star_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h1 : ∀ β : T.Traj, (if T.report β = s then M β * ρ * (M β)ᴴ else 0) x y =
      (fun o : D → Fin 2 => if f o = s then (if x = y ∧ x = o then ρ x x else 0) else 0)
        fun q => (show Fin (Fintype.card D) → Fin 2 from β.1) (e q) := by
    rintro ⟨o, a, u⟩
    by_cases h : f (fun q => (show Fin (Fintype.card D) → Fin 2 from o) (e q)) = s
    · have e1 : (if T.report ⟨o, a, u⟩ = s then M ⟨o, a, u⟩ * ρ * (M ⟨o, a, u⟩)ᴴ else 0) =
          M ⟨o, a, u⟩ * ρ * (M ⟨o, a, u⟩)ᴴ := if_pos h
      rw [e1]
      exact (hE _ x y).trans (if_pos h).symm
    · have e1 : (if T.report ⟨o, a, u⟩ = s then M ⟨o, a, u⟩ * ρ * (M ⟨o, a, u⟩)ᴴ else 0) = 0 := if_neg h
      rw [e1]
      exact (if_neg h).symm
  rw [Finset.sum_congr rfl fun β _ => h1 β]
  have hU : Unique (L.KIdx × Unit) := ⟨⟨(fun _ => (0 : Fin 1), ())⟩, fun p =>
    Prod.ext (funext fun i => Subsingleton.elim (α := Fin 1) _ _) rfl⟩
  have h2 : ∀ F : (Fin (Fintype.card D) → Fin 2) → ℂ, ∑ β : T.Traj, F β.1 = ∑ o, F o := by
    intro F
    change ∑ β : (Σ _o : Fin (Fintype.card D) → Fin 2, L.KIdx × Unit), F β.1 = _
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun o _ => Fintype.sum_unique _
  refine (h2 fun o => (fun o : D → Fin 2 => if f o = s then (if x = y ∧ x = o then ρ x x else 0) else 0)
    fun q => o (e q)).trans ?_
  refine (Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl (Fin 2)))
    (fun o : D → Fin 2 => if f o = s then (if x = y ∧ x = o then ρ x x else 0) else 0)).trans ?_
  rw [Finset.sum_eq_single x]
  · by_cases h3 : f x = s
    · by_cases h4 : x = y
      · rw [if_pos h3, if_pos ⟨h4, rfl⟩, if_pos ⟨h4, h3⟩]
      · rw [if_pos h3, if_neg fun h5 => h4 h5.1, if_neg fun h5 => h4 h5.1]
    · rw [if_neg h3, if_neg fun h5 => h3 h5.2]
  · intro o _ ho
    rw [if_neg (fun h5 : x = y ∧ x = o => ho h5.2.symm), ite_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

end DataOnly

/-! ### Checks that are products of `Z` operators -/

section ZType

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ} (H : Fin r → D → ZMod 2) (σ : Fin r → ZMod 2)

/-- The list of signed checks `(-1)^{σ j} Z^{H j}`. -/
abbrev zList : PauliList D := cssCode (fun _ : Fin r => true) H σ

/-- The syndrome of a computational basis state. -/
def zSyn (x : D → Fin 2) : Fin r → ZMod 2 := fun j => ∑ q, H j q * bt (x q) + σ j

lemma zList_commuting : (zList H σ).Commuting := by
  intro i j
  refine (symp_css _ H σ i j).trans ?_
  rw [if_pos rfl]

/-- The projections are diagonal: `Π_s` keeps the bit strings with the syndrome `s`. -/
lemma zList_proj (s : Fin r → ZMod 2) (x y : D → Fin 2) :
    (zList H σ).proj s x y = if x = y ∧ zSyn H σ x = s then 1 else 0 := by
  have h1 : ∀ j : Fin r, (1 / 2 : ℂ) • (1 + (if s j = 1 then (-1 : ℂ) else 1) • (zList H σ).check j) =
      Matrix.diagonal fun x => if zSyn H σ x j = s j then 1 else 0 := by
    intro j
    have h2 : (zList H σ).check j = zs (σ j) • pauliOp (tvec true (H j)) := rfl
    ext x y
    rw [h2, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, pauli_z_entry, dt_mb,
      Matrix.one_apply, Matrix.diagonal_apply]
    by_cases h3 : x = y
    · subst h3
      rw [if_pos rfl, if_pos rfl, if_pos rfl]
      unfold zSyn
      generalize ∑ q, H j q * bt (x q) = b
      generalize s j = b1
      generalize σ j = b2
      have e : (1 : ZMod 2) + 1 = 0 := by decide
      rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases b1 with rfl | rfl <;>
        rcases zmod2_cases b2 with rfl | rfl <;> simp [zs, e] <;> norm_num
    · rw [if_neg h3, if_neg h3, if_neg (Ne.symm h3)]
      simp
  have h2 : (zList H σ).proj s = Matrix.diagonal fun x => ∏ j, if zSyn H σ x j = s j then (1 : ℂ) else 0 := by
    unfold PauliList.proj
    change (List.ofFn fun j : Fin r => (1 / 2 : ℂ) • (1 + (if s j = 1 then (-1 : ℂ) else 1) •
      (zList H σ).check j)).prod = _
    rw [funext h1]
    have h3 := map_list_prod (Matrix.diagonalRingHom (D → Fin 2) ℂ)
      (List.ofFn fun j : Fin r => fun x => if zSyn H σ x j = s j then (1 : ℂ) else 0)
    rw [List.map_ofFn] at h3
    refine h3.symm.trans ?_
    rw [List.prod_ofFn]
    change Matrix.diagonal _ = _
    congr 1
    funext x
    rw [Finset.prod_apply]
  rw [h2, Matrix.diagonal_apply]
  by_cases h3 : x = y
  · rw [if_pos h3]
    by_cases h4 : zSyn H σ x = s
    · rw [if_pos ⟨h3, h4⟩]
      exact Finset.prod_eq_one fun j _ => if_pos (congrFun h4 j)
    · rw [if_neg fun h5 => h4 h5.2]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp h4
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  · rw [if_neg h3, if_neg fun h5 => h3 h5.1]

lemma zList_sandwich (s : Fin r → ZMod 2) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) (x y : D → Fin 2) :
    ((zList H σ).proj s * ρ * (zList H σ).proj s) x y = if zSyn H σ x = s ∧ zSyn H σ y = s then ρ x y else 0 := by
  have h1 : (zList H σ).proj s = Matrix.diagonal fun x => if zSyn H σ x = s then (1 : ℂ) else 0 := by
    ext x y
    rw [zList_proj, Matrix.diagonal_apply]
    by_cases h : x = y
    · by_cases h2 : zSyn H σ x = s
      · rw [if_pos ⟨h, h2⟩, if_pos h, if_pos h2]
      · rw [if_neg fun h3 => h2 h3.2, if_pos h, if_neg h2]
    · rw [if_neg fun h3 => h h3.1, if_neg h]
  rw [h1, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : zSyn H σ x = s <;> by_cases h2 : zSyn H σ y = s <;> simp [h, h2]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pos : D ↪ V}

/-- **Testing one basis of every eigenspace does not suffice.**  Let all checks be products of `Z` operators and
read out every data qubit in the `Z` basis.  Every computational basis state lies in a joint eigenspace, these
states span all eigenspaces, the circuit returns the syndrome of each of them with certainty and leaves it
unchanged.  It returns the right distribution of syndromes on every input.  But its output is only the diagonal
of the ideal output, so it is not exact as soon as two bit strings have the same syndrome.  It uses no two-qubit
operation. -/
theorem one_basis (G : SimpleGraph V) (pos : D ↪ V) :
    (∀ x : D → Fin 2, (zList H σ).proj (zSyn H σ x) *ᵥ Pi.single x 1 = Pi.single x 1 ∧
      ∀ s, outputState (zReadout G pos (zSyn H σ)) s (Matrix.single x x 1) =
        if zSyn H σ x = s then Matrix.single x x 1 else 0) ∧
    (∀ s ρ, (outputState (zReadout G pos (zSyn H σ)) s ρ).trace = ((zList H σ).proj s * ρ * (zList H σ).proj s).trace) ∧
    (∀ s ρ x y, outputState (zReadout G pos (zSyn H σ)) s ρ x y =
      if x = y then ((zList H σ).proj s * ρ * (zList H σ).proj s) x y else 0) ∧
    ((∃ x y, x ≠ y ∧ zSyn H σ x = zSyn H σ y) → ¬ (zReadout G pos (zSyn H σ)).IsExact (zList H σ)) ∧
    (zReadout G pos (zSyn H σ)).AllPrims (fun p => p.sites.card = 1) := by
  have h3 : ∀ s ρ x y, outputState (zReadout G pos (zSyn H σ)) s ρ x y =
      if x = y then ((zList H σ).proj s * ρ * (zList H σ).proj s) x y else 0 := by
    intro s ρ x y
    rw [zReadout_output, zList_sandwich]
    by_cases h : x = y
    · subst h
      by_cases h2 : zSyn H σ x = s
      · rw [if_pos ⟨rfl, h2⟩, if_pos rfl, if_pos ⟨h2, h2⟩]
      · rw [if_neg fun h4 => h2 h4.2, if_pos rfl, if_neg fun h4 => h2 h4.1]
    · rw [if_neg fun h4 => h h4.1, if_neg h]
  refine ⟨fun x => ⟨?_, fun s => ?_⟩, fun s ρ => ?_, h3, ?_, ⟨fun i => Finset.card_singleton _, fun _ => trivial⟩⟩
  · funext z
    refine (congrFun (Matrix.mulVec_single_one _ x) z).trans ((zList_proj H σ (zSyn H σ x) z x).trans ?_)
    by_cases h : z = x
    · rw [if_pos ⟨h, by rw [h]⟩, h, Pi.single_eq_same]
    · rw [if_neg fun h2 => h h2.1, Pi.single_eq_of_ne h]
  · ext z w
    rw [zReadout_output]
    by_cases h : zSyn H σ x = s
    · rw [if_pos h, Matrix.single_apply, Matrix.single_apply]
      by_cases hz : x = z
      · subst hz
        by_cases hw : x = w
        · rw [if_pos ⟨hw, h⟩, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, hw⟩]
        · rw [if_neg fun h2 => hw h2.1, if_neg fun h2 => hw h2.2]
      · rw [if_neg (fun h2 : x = z ∧ x = z => hz h2.1), if_neg (fun h2 : x = z ∧ x = w => hz h2.1), ite_self]
    · rw [if_neg h, Matrix.zero_apply]
      by_cases hz : x = z
      · subst hz
        exact if_neg fun h2 => h h2.2
      · rw [Matrix.single_apply, if_neg (fun h2 : x = z ∧ x = z => hz h2.1), ite_self]
  · unfold Matrix.trace
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, h3, if_pos rfl, Matrix.diag_apply]
  · rintro ⟨x, y, hxy, hs⟩ hex
    have h4 := (congrFun (congrFun ((outputState_eq (zReadout G pos (zSyn H σ)) (zSyn H σ x) (Matrix.single x y 1)).trans
      (hex (zSyn H σ x) (Matrix.single x y 1))) x) y).trans (zList_sandwich H σ (zSyn H σ x) (Matrix.single x y 1) x y)
    rw [h3, if_neg hxy, if_pos ⟨rfl, hs.symm⟩, Matrix.single_apply_same] at h4
    exact zero_ne_one h4

end ZType

/-! ### A correction that no outcome records -/

section Hidden

/-- The operation with one outcome and the two Kraus operators `I/√2` and `Z/√2` on the qubit `v`. -/
noncomputable def dephase {X : Type} [DecidableEq X] (v : X) : QOp X where
  sites := {v}
  nOut := 1
  nKr := 2
  kraus := fun _ a => lift1 v (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • pauli1 0 (bt a))
  tp := by
    have h1 : ∀ a : Fin 2, (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • pauli1 0 (bt a))ᴴ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • pauli1 0 (bt a)) =
        (1 / 2 : ℂ) • 1 := by
      intro a
      rw [Matrix.conjTranspose_smul, pauli1_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli1_sq]
      congr 1
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [Fintype.sum_unique]
    simp only [lift1_conjTranspose, lift1_mul, h1]
    rw [← lift1_sum, Fin.sum_univ_two, ← add_smul]
    norm_num
    exact lift1_one v

/-- The list without checks: the ideal measurement does nothing. -/
def noChecks (D : Type) [Fintype D] : PauliList D := ⟨0, Fin.elim0, Fin.elim0⟩

lemma noChecks_proj {D : Type} [Fintype D] [DecidableEq D] (s : Fin 0 → ZMod 2) : (noChecks D).proj s = 1 := by
  unfold PauliList.proj
  exact List.prod_nil

/-- The circuit with this operation on a single data qubit, without ancilla qubits. -/
noncomputable def noisy : HwCircuit (⊥ : SimpleGraph (Fin 1)) (Function.Embedding.refl (Fin 1)) (Fin 0 → ZMod 2) :=
  zeroStart _ (oneTree (dephase 0) (Or.inl (Finset.card_singleton _)) fun _ => Fin.elim0)

lemma full_refl {V : Type} [Fintype V] [DecidableEq V] (x : V → Fin 2) (b : Anc (Function.Embedding.refl V) → Fin 2) :
    fullCfg (Function.Embedding.refl V) x b = x :=
  funext fun q => cfg_data (Function.Embedding.refl V) x b q

lemma anc_refl {V : Type} (b : Anc (Function.Embedding.refl V) → Fin 2) : b = 0 := funext fun w => absurd rfl (w.2 w.1)

/-- The operators `I/√2` and `Z/√2`. -/
noncomputable def noisyM (a : Fin 2) : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • pauliOp (tvec true fun _ : Fin 1 => bt a)

lemma noisyM_apply (a : Fin 2) (x y : Fin 1 → Fin 2) :
    noisyM a x y = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * pauli1 0 (bt a) (x 0) (y 0) := by
  refine congrArg (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ·) ?_
  exact Fin.prod_univ_one _

/-- The projection onto `|+⟩`. -/
noncomputable def plusState : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ := fun _ _ => 1 / 2

open ComplexOrder in
lemma plusState_density : IsDensity plusState := by
  constructor
  · have h1 : plusState = Matrix.vecMulVec (fun _ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) (star fun _ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
      ext x y
      rw [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      change (1 / 2 : ℂ) = _
      norm_num
    rw [h1]
    exact Matrix.posSemidef_vecMulVec_self_star _
  · change ∑ x : Fin 1 → Fin 2, (1 / 2 : ℂ) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fin.prod_univ_one, Fintype.card_fin, nsmul_eq_mul]
    norm_num

lemma noisy_op (β : noisy.tree.Traj) (x y : Fin 1 → Fin 2) (b : Anc (Function.Embedding.refl (Fin 1)) → Fin 2) :
    noisy.tree.op β (fullCfg (Function.Embedding.refl (Fin 1)) x b) (fullCfg (Function.Embedding.refl (Fin 1)) y 0) =
      if b = 0 then noisyM ((show Fin 1 → Fin 2 from β.2.1) 0) x y else 0 := by
  classical
  obtain ⟨o, a, u⟩ := β
  rw [if_pos (anc_refl b), full_refl, full_refl]
  change ((1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) * (oneLayer (dephase 0) _).op o a) x y = _
  rw [Matrix.one_mul]
  refine (congrFun (congrFun (oneLayer_op _ _ o a) x) y).trans ?_
  refine (if_pos fun w hw => absurd (Finset.mem_singleton.mpr (Subsingleton.elim w 0)) hw).trans ?_
  exact (noisyM_apply _ x y).symm

/-- This circuit erases the coherence of the qubit. -/
theorem noisy_output (s : Fin 0 → ZMod 2) (ρ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) (x y : Fin 1 → Fin 2) :
    outputState noisy s ρ x y = if x = y then ρ x y else 0 := by
  classical
  have h1 := zeroStart_output (pos := Function.Embedding.refl (Fin 1)) noisy.tree
    (fun β => noisyM ((show Fin 1 → Fin 2 from β.2.1) 0)) noisy_op s ρ
  refine (congrFun (congrFun h1 x) y).trans ?_
  have h2 : ∀ β : noisy.tree.Traj, (if noisy.tree.report β = s then
      noisyM ((show Fin 1 → Fin 2 from β.2.1) 0) * ρ * (noisyM ((show Fin 1 → Fin 2 from β.2.1) 0))ᴴ else 0) =
        (fun a : Fin 1 → Fin 2 => noisyM (a 0) * ρ * (noisyM (a 0))ᴴ) β.2.1 := fun β =>
    if_pos (Subsingleton.elim _ _)
  rw [Finset.sum_congr rfl fun β _ => h2 β]
  change (∑ β : (Σ _o : Fin 1 → Fin 1, (Fin 1 → Fin 2) × Unit),
    (fun a : Fin 1 → Fin 2 => noisyM (a 0) * ρ * (noisyM (a 0))ᴴ) β.2.1) x y = _
  rw [Fintype.sum_sigma, Fintype.sum_unique, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  have h3 : ∀ a : Fin 2, (noisyM a * ρ * (noisyM a)ᴴ) x y = 1 / 2 * (zs (bt a * bt (x 0)) * ρ x y * zs (bt a * bt (y 0))) := by
    intro a
    have e1 : ∀ z : Fin 1 → Fin 2, dt (mb fun _ : Fin 1 => bt a) z = bt a * bt (z 0) := fun z => by
      rw [dt_mb, Fin.sum_univ_one]
    unfold noisyM
    rw [Matrix.conjTranspose_smul, pauliOp_herm, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.smul_apply, mul_pauli_z, pauli_z_mul, e1, e1, smul_eq_mul]
    congr 1
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  change (noisyM 0 * ρ * (noisyM 0)ᴴ + noisyM 1 * ρ * (noisyM 1)ᴴ) x y = _
  rw [Matrix.add_apply, h3, h3]
  have h4 : x = y ↔ x 0 = y 0 := ⟨fun h => by rw [h], fun h => funext fun q => by rw [Subsingleton.elim q 0]; exact h⟩
  rcases fin2_cases (x 0) with hx | hx <;> rcases fin2_cases (y 0) with hy | hy
  · rw [if_pos (h4.mpr (hx.trans hy.symm)), hx, hy]
    simp [zs, bt]
    ring
  · rw [if_neg (fun h => by rw [h4, hx, hy] at h; exact absurd h (by decide)), hx, hy]
    simp [zs, bt]
  · rw [if_neg (fun h => by rw [h4, hx, hy] at h; exact absurd h (by decide)), hx, hy]
    simp [zs, bt]
  · rw [if_pos (h4.mpr (hx.trans hy.symm)), hx, hy]
    simp [zs, bt]
    ring

/-- **A correction chosen by an unrecorded Kraus operator does not suffice.**  Every branch of this circuit applies a
Pauli operator times a multiple of the ideal projection, and the weights add up to one.  But the Pauli operator
depends on the hidden index.  There is a single observed record, and no unitary correction that depends on it
alone makes the circuit exact. -/
theorem hidden_correction :
    (∃ (v : noisy.FTraj → BinVec (Fin 1)) (z : noisy.FTraj → ℂ),
      (∀ β, (pauliOp (v β))ᴴ * noisy.K β = z β • (noChecks (Fin 1)).proj (noisy.report β)) ∧ ∑ β, ‖z β‖ ^ 2 = 1) ∧
    (∀ r r' : Obs noisy.tree, r = r') ∧
    ∀ (s : Fin 0 → ZMod 2) (U : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ), Uᴴ * U = 1 →
      ∃ ρ, IsDensity ρ ∧ Uᴴ * outputState noisy s ρ * U ≠ (noChecks (Fin 1)).proj s * ρ * (noChecks (Fin 1)).proj s := by
  classical
  refine ⟨⟨fun β => tvec true fun _ : Fin 1 => bt ((show Fin 1 → Fin 2 from β.2.1.2.1) 0),
    fun _ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, fun β => ?_, ?_⟩, ?_, ?_⟩
  · have h1 := zeroStart_data (pos := Function.Embedding.refl (Fin 1)) noisy.tree _ noisy_op β
    rw [if_pos (anc_refl _)] at h1
    refine (congrArg (_ * ·) h1).trans ?_
    unfold noisyM
    rw [Matrix.mul_smul, pauliOp_herm, pauliOp_isUnit]
    exact congrArg (_ • ·) (noChecks_proj _).symm
  · rw [Finset.sum_const, nsmul_eq_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt (by norm_num)]
    have h1 : (Finset.univ : Finset noisy.FTraj).card = 2 := by
      rw [Finset.card_univ]
      change Fintype.card (((w : Anc (Function.Embedding.refl (Fin 1))) → Fin 1) ×
        (Σ _o : Fin 1 → Fin 1, (Fin 1 → Fin 2) × Unit) × (Anc (Function.Embedding.refl (Fin 1)) → Fin 2)) = 2
      have : IsEmpty (Anc (Function.Embedding.refl (Fin 1))) := ⟨fun w => w.2 w.1 rfl⟩
      simp [Fintype.card_sigma]
    rw [h1]
    norm_num
  · rintro ⟨o, u⟩ ⟨o', u'⟩
    have h1 : o = o' := funext fun i => Subsingleton.elim (α := Fin 1) _ _
    subst h1
    rfl
  · intro s U hU
    refine ⟨plusState, plusState_density, fun h => ?_⟩
    have h1 : outputState noisy s plusState = (1 / 2 : ℂ) • 1 := by
      ext x y
      rw [noisy_output, Matrix.smul_apply, Matrix.one_apply]
      change (if x = y then (1 / 2 : ℂ) else 0) = _
      split_ifs <;> simp
    rw [h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU, noChecks_proj, Matrix.one_mul, Matrix.mul_one] at h
    have h2 := congrFun (congrFun h fun _ => 0) fun _ => 1
    rw [Matrix.smul_apply, Matrix.one_apply_ne (fun h3 => absurd (congrFun h3 0) (by decide)), smul_zero] at h2
    change (0 : ℂ) = 1 / 2 at h2
    norm_num at h2

end Hidden

/-! ### An entangling correction -/

section Entangling

/-- The path with the four sites `0`, `1`, `2`, `3`. -/
def path4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => a.1 + 1 = b.1

instance : DecidableRel path4.Adj := fun a b => by unfold path4; infer_instance

/-- The configuration after the sites `1` and `2` are exchanged. -/
def swapCfg (x : Fin 4 → Fin 2) : Fin 4 → Fin 2 := fun q => x (Equiv.swap 1 2 q)

lemma swapCfg_swapCfg (x : Fin 4 → Fin 2) : swapCfg (swapCfg x) = x := by
  funext q
  unfold swapCfg
  rw [Equiv.swap_apply_self]

/-- The SWAP operator on two qubits as a permutation of the basis states. -/
lemma swapOn_eq_detM {X : Type} [Fintype X] [DecidableEq X] {S : Finset X} (hS : S.card = 2) {u v : ↥S} (huv : u ≠ v) :
    swapOn u v = detM fun x : ↥S → Fin 2 => fun q => x (Equiv.swap u v q) := by
  ext x y
  unfold swapOn detM
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    funext q
    change x q = y (Equiv.swap u v q)
    rcases pair_cover hS huv q with rfl | rfl
    · rw [Equiv.swap_apply_left, h1]
    · rw [Equiv.swap_apply_right, h2]
  · intro h
    refine ⟨(congrFun h u).trans ?_, (congrFun h v).trans ?_⟩
    · change y (Equiv.swap u v u) = y v
      rw [Equiv.swap_apply_left]
    · change y (Equiv.swap u v v) = y u
      rw [Equiv.swap_apply_right]

lemma mid_one : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide

lemma mid_two : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide

/-- The SWAP gate on the middle edge. -/
noncomputable def swapGate : QOp (Fin 4) where
  sites := {1, 2}
  nOut := 1
  nKr := 1
  kraus := fun _ _ => swapOn ⟨1, mid_one⟩ ⟨2, mid_two⟩
  tp := by
    rw [Fin.sum_univ_one, Fin.sum_univ_one, swapOn_eq_detM (by decide) (by decide)]
    refine detM_unitary fun x y h => funext fun q => ?_
    have h1 := congrFun h (Equiv.swap (⟨1, mid_one⟩ : ↥({1, 2} : Finset (Fin 4))) ⟨2, mid_two⟩ q)
    change x (Equiv.swap _ _ (Equiv.swap _ _ q)) = y (Equiv.swap _ _ (Equiv.swap _ _ q)) at h1
    rwa [Equiv.swap_apply_self] at h1

/-- The SWAP gate exchanges the two middle qubits. -/
lemma act_swap {Y : Type*} (A : Matrix (Fin 4 → Fin 2) Y ℂ) (x : Fin 4 → Fin 2) (y : Y) :
    (embedOp ({1, 2} : Finset (Fin 4)) (swapOn ⟨1, mid_one⟩ ⟨2, mid_two⟩) * A) x y = A (swapCfg x) y := by
  rw [embedOp_mul_apply, Finset.sum_eq_single (restrictCfg ({1, 2} : Finset (Fin 4)) (swapCfg x))]
  · have h1 : swapOn (⟨1, mid_one⟩ : ↥({1, 2} : Finset (Fin 4))) ⟨2, mid_two⟩ (restrictCfg {1, 2} x)
        (restrictCfg {1, 2} (swapCfg x)) = 1 := if_pos ⟨rfl, rfl⟩
    rw [h1, one_mul]
    congr 1
    funext q
    fin_cases q <;> rfl
  · intro u _ hu
    refine (congrArg (· * _) (if_neg fun h => hu ?_)).trans (zero_mul _)
    funext q
    obtain ⟨q, hq⟩ := q
    have h2 : q = 1 ∨ q = 2 := by simpa using hq
    rcases h2 with rfl | rfl
    · exact h.2.symm
    · exact h.1.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The four checks `Z₁Z₃`, `Z₀Z₂`, `X₁X₃`, `X₀X₂`. -/
def crossKind : Fin 4 → Bool := ![true, true, false, false]

/-- The supports of the four checks. -/
def crossRow : Fin 4 → Fin 4 → ZMod 2 := ![![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0]]

/-- Two pairs of qubits, `0`, `2` and `1`, `3`, with the checks of a Bell pair on each. -/
abbrev crossCode : PauliList (Fin 4) := cssCode crossKind crossRow 0

lemma crossCode_commuting : crossCode.Commuting := by
  intro i j
  refine (symp_css _ _ _ i j).trans ?_
  revert i j
  decide

/-- The factors of the projector act entrywise. -/
lemma crossCode_proj (s : Fin 4 → ZMod 2) (x y : Fin 4 → Fin 2) : crossCode.proj s x y =
    if dt (mb (crossRow 0)) x = s 0 then if dt (mb (crossRow 1)) x = s 1 then
      1 / 2 * (1 / 2 * ((if x = y then 1 else 0) + zs (s 3) * (if fl (mb (crossRow 3)) x = y then 1 else 0)) + zs (s 2) *
        (1 / 2 * ((if fl (mb (crossRow 2)) x = y then 1 else 0) +
          zs (s 3) * (if fl (mb (crossRow 3)) (fl (mb (crossRow 2)) x) = y then 1 else 0)))) else 0 else 0 := by
  set F : Fin 4 → Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ := fun j =>
    (1 / 2 : ℂ) • (1 + zs (s j) • pauliOp (tvec (crossKind j) (crossRow j))) with hF
  have hz : ∀ (j : Fin 4) (A : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) (x y : Fin 4 → Fin 2), crossKind j = true →
      (F j * A) x y = if dt (mb (crossRow j)) x = s j then A x y else 0 := by
    intro j A x y hj
    rw [hF]
    beta_reduce
    rw [hj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_apply, Matrix.add_apply,
      Matrix.smul_apply, pauli_z_mul]
    generalize s j = a
    generalize dt (mb (crossRow j)) x = b
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [zs] <;> ring
  have hx : ∀ (j : Fin 4) (A : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) (x y : Fin 4 → Fin 2), crossKind j = false →
      (F j * A) x y = 1 / 2 * (A x y + zs (s j) * A (fl (mb (crossRow j)) x) y) := by
    intro j A x y hj
    rw [hF]
    beta_reduce
    rw [hj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_apply, Matrix.add_apply,
      Matrix.smul_apply, pauli_x_mul, smul_eq_mul, smul_eq_mul]
  have h1 : crossCode.proj s = F 0 * (F 1 * (F 2 * (F 3 * 1))) := by
    have h2 : crossCode.proj s = (List.ofFn F).prod := by
      unfold PauliList.proj
      refine congrArg (fun f : Fin 4 → Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ => (List.ofFn f).prod) (funext fun j => ?_)
      refine congrArg (fun M : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ => (1 / 2 : ℂ) • (1 + zs (s j) • M)) ?_
      unfold PauliList.check
      change (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • pauliOp (tvec (crossKind j) (crossRow j)) = _
      rw [if_neg (by decide), one_smul]
    rw [h2]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
    rfl
  rw [h1, hz 0 _ x y rfl, hz 1 _ x y rfl, hx 2 _ x y rfl, hx 3 _ x y rfl, hx 3 _ _ y rfl]
  simp only [Matrix.one_apply]

/-- The operator of the circuit: a SWAP gate, the measurements of `X₀X₁` and `X₂X₃` and the measurements of
`Z₀Z₁` and `Z₂Z₃`, with the outcomes `o`. -/
noncomputable def sidesM (o : Fin 4 → ZMod 2) : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ :=
  embedOp ({2, 3} : Finset (Fin 4)) ((1 / 2 : ℂ) • (1 + zs (o 0) • pauliOp (allP false {2, 3}))) *
    (embedOp ({0, 1} : Finset (Fin 4)) ((1 / 2 : ℂ) • (1 + zs (o 1) • pauliOp (allP false {0, 1}))) *
      (embedOp ({2, 3} : Finset (Fin 4)) ((1 / 2 : ℂ) • (1 + zs (o 2) • pauliOp (allP true {2, 3}))) *
        (embedOp ({0, 1} : Finset (Fin 4)) ((1 / 2 : ℂ) • (1 + zs (o 3) • pauliOp (allP true {0, 1}))) *
          (embedOp ({1, 2} : Finset (Fin 4)) (swapOn ⟨1, mid_one⟩ ⟨2, mid_two⟩) * 1))))

/-- After a second exchange of the two middle qubits this is the ideal projection. -/
lemma sidesM_apply (o : Fin 4 → ZMod 2) (x y : Fin 4 → Fin 2) : sidesM o (swapCfg x) y = crossCode.proj o x y := by
  unfold sidesM
  rw [act_measZ, act_measZ, act_measX, act_measX, act_measX, act_swap, act_swap, act_swap, act_swap, crossCode_proj]
  have z0 : dt (ind ({2, 3} : Finset (Fin 4))) (swapCfg x) = dt (mb (crossRow 0)) x := by
    revert x; decide
  have z1 : dt (ind ({0, 1} : Finset (Fin 4))) (swapCfg x) = dt (mb (crossRow 1)) x := by
    revert x; decide
  have x2 : ∀ x : Fin 4 → Fin 2, fl (ind ({2, 3} : Finset (Fin 4))) (swapCfg x) = swapCfg (fl (mb (crossRow 2)) x) := by
    decide
  have x3 : ∀ x : Fin 4 → Fin 2, fl (ind ({0, 1} : Finset (Fin 4))) (swapCfg x) = swapCfg (fl (mb (crossRow 3)) x) := by
    decide
  rw [z0, z1, x2, x3, x3, swapCfg_swapCfg, swapCfg_swapCfg, swapCfg_swapCfg, swapCfg_swapCfg]
  simp only [Matrix.one_apply]

/-- The exchange of the two middle qubits as an operator on the data qubits. -/
noncomputable def swapMid : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ := detM swapCfg

lemma swapMid_unitary : swapMid * swapMidᴴ = 1 := by
  have h1 : swapMidᴴ * swapMid = 1 := detM_unitary fun x y h => by
    rw [← swapCfg_swapCfg x, h, swapCfg_swapCfg]
  exact mul_eq_one_comm.mp h1

lemma swapMid_sidesM (o : Fin 4 → ZMod 2) : sidesM o = swapMid * crossCode.proj o := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapCfg x)]
  · have h1 : swapMid x (swapCfg x) = 1 := if_pos (swapCfg_swapCfg x).symm
    rw [h1, one_mul, ← sidesM_apply, swapCfg_swapCfg]
  · intro z _ hz
    have h1 : swapMid x z = 0 := if_neg fun h => hz (by rw [h, swapCfg_swapCfg])
    rw [h1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Operator identities with an arbitrary unitary correction give the tests. -/
lemma sector_of_kraus {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
    {pos : D ↪ V} (C : PauliList D) (hC : C.Commuting) (c : HwCircuit G pos (Fin C.r → ZMod 2))
    (P : (Fin C.r → ZMod 2) → Matrix (D → Fin 2) (D → Fin 2) ℂ) (hP : ∀ s, P s * (P s)ᴴ = 1)
    (h : ∀ β, ∃ z : ℂ, c.K β = z • (P (c.report β) * C.proj (c.report β))) :
    SectorTests C.proj (fun (s : Fin C.r → ZMod 2) (β : {β : c.FTraj // c.report β = s}) => c.K β.1) id P := by
  classical
  choose z hz using h
  have hP' : ∀ s, (P s)ᴴ * P s = 1 := fun s => mul_eq_one_comm.mp (hP s)
  have hsum : ∑ β : c.FTraj, (z β * star (z β)) • C.proj (c.report β) = 1 := by
    rw [← Upstream.Corollary39.c39_KK c]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hz β, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, proj_herm C hC, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (P _) _, hP', Matrix.one_mul, proj_mul_proj C hC, if_pos rfl,
      mul_comm]
  have hweight : ∀ s, (∑ β ∈ Finset.univ.filter (fun β => c.report β = s), z β * star (z β)) • C.proj s = C.proj s := by
    intro s
    have h1 := congrArg (fun M => M * C.proj s) hsum
    simp only [Matrix.one_mul, Finset.sum_mul, Matrix.smul_mul, proj_mul_proj C hC] at h1
    conv_rhs => rw [← h1]
    rw [Finset.sum_smul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs with h
    · rw [h]
    · rw [smul_zero]
  refine (sector_iff (resolution_proj C hC) hP).mpr fun t M => ?_
  have h1 : Finset.univ.filter (fun s : Fin C.r → ZMod 2 => id s = t) = {t} := by
    ext s
    simp
  rw [h1, Finset.sum_singleton, ← outputState_krausMap, outputState_eq]
  have h2 : ∀ β ∈ Finset.univ.filter (fun β : c.FTraj => c.report β = t),
      c.K β * M * (c.K β)ᴴ = P t * ((z β * star (z β)) • C.proj t * M * C.proj t) * (P t)ᴴ := by
    intro β hβ
    have h3 : c.report β = t := (Finset.mem_filter.mp hβ).2
    rw [hz β, h3, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, proj_herm C hC, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_smul,
    hweight]
  calc (P t)ᴴ * (P t * (C.proj t * M * C.proj t) * (P t)ᴴ) * P t
      = ((P t)ᴴ * P t) * (C.proj t * M * C.proj t) * ((P t)ᴴ * P t) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hP', Matrix.one_mul, Matrix.mul_one]

lemma path4_adj {a b : Fin 4} (h : a.1 + 1 = b.1) : path4.Adj a b :=
  (SimpleGraph.fromRel_adj _ a b).mpr ⟨fun h' => by rw [h'] at h; omega, Or.inl h⟩

/-- The bit of the outcome of a layer with a single measurement. -/
def bitOf (o : Fin 1 → Fin 2) : ZMod 2 := ((o 0 : ℕ) : ZMod 2)

lemma local_swap : HwLocal path4 swapGate := Or.inr ⟨1, 2, path4_adj rfl, rfl⟩

lemma local_left (x : Bool) : HwLocal path4 (measP x ({0, 1} : Finset (Fin 4))) := Or.inr ⟨0, 1, path4_adj rfl, rfl⟩

lemma local_right (x : Bool) : HwLocal path4 (measP x ({2, 3} : Finset (Fin 4))) := Or.inr ⟨2, 3, path4_adj rfl, rfl⟩

/-- The circuit: a SWAP gate on the middle edge, then two-qubit measurements inside the two halves of the path.  It
returns the four outcomes. -/
noncomputable def swapTree : GTree (Fin 4) (HwLocal path4) (Fin 4 → ZMod 2) :=
  GTree.step (oneLayer swapGate local_swap) fun _ =>
    GTree.step (oneLayer (measP true ({0, 1} : Finset (Fin 4))) (local_left true)) fun o3 =>
      GTree.step (oneLayer (measP true ({2, 3} : Finset (Fin 4))) (local_right true)) fun o2 =>
        GTree.step (oneLayer (measP false ({0, 1} : Finset (Fin 4))) (local_left false)) fun o1 =>
          GTree.step (oneLayer (measP false ({2, 3} : Finset (Fin 4))) (local_right false)) fun o0 =>
            GTree.stop ![bitOf o0, bitOf o1, bitOf o2, bitOf o3]

lemma swapTree_op (β : swapTree.Traj) : swapTree.op β = sidesM (swapTree.report β) := by
  obtain ⟨o4, a4, o3, a3, o2, a2, o1, a1, o0, a0, u⟩ := β
  have e0 := oneLayer_op (measP false ({2, 3} : Finset (Fin 4))) (local_right false) o0 a0
  have e1 := oneLayer_op (measP false ({0, 1} : Finset (Fin 4))) (local_left false) o1 a1
  have e2 := oneLayer_op (measP true ({2, 3} : Finset (Fin 4))) (local_right true) o2 a2
  have e3 := oneLayer_op (measP true ({0, 1} : Finset (Fin 4))) (local_left true) o3 a3
  have e4 := oneLayer_op swapGate local_swap o4 a4
  change ((((1 * (oneLayer _ (local_right false)).op o0 a0) * (oneLayer _ (local_left false)).op o1 a1) *
    (oneLayer _ (local_right true)).op o2 a2) * (oneLayer _ (local_left true)).op o3 a3) *
      (oneLayer _ local_swap).op o4 a4 = _
  rw [e0, e1, e2, e3, e4]
  unfold sidesM
  rw [Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rfl

lemma swapTree_K (β : (zeroStart (Function.Embedding.refl (Fin 4)) swapTree).FTraj) :
    (zeroStart (Function.Embedding.refl (Fin 4)) swapTree).K β =
      swapMid * crossCode.proj ((zeroStart (Function.Embedding.refl (Fin 4)) swapTree).report β) := by
  rw [zeroStart_data swapTree (fun β => sidesM (swapTree.report β)) (fun β x y b => by
    rw [full_refl, full_refl, swapTree_op, if_pos (anc_refl b)]) β, if_pos (anc_refl _)]
  exact swapMid_sidesM _

/-- The left half of the path. -/
def leftHalf : Finset (Fin 4) := {0, 1}

open Classical in
/-- The count of a tree whose first layer has a single operation. -/
lemma countWith_one {V R : Type} [DecidableEq V] {G : SimpleGraph V} (P : QOp V → Prop) (p : QOp V) (hp : HwLocal G p)
    (next : (oneLayer p hp).Out → GTree V (HwLocal G) R) (o : (oneLayer p hp).Out) (a : (oneLayer p hp).KIdx)
    (β : (next o).Traj) : (GTree.step (oneLayer p hp) next).countWith P ⟨o, a, β⟩ =
      (if P p then 1 else 0) + (next o).countWith P β := by
  change (Finset.univ.filter fun i : Fin 1 => P p).card + (next o).countWith P β = _
  congr 1
  split_ifs with h
  · rw [Finset.filter_true_of_mem fun _ _ => h]
    rfl
  · rw [Finset.filter_false_of_mem fun _ _ => h]
    rfl

lemma swapTree_count (β : swapTree.Traj) : swapTree.countWith (fun p => p.Crosses leftHalf) β = 1 := by
  classical
  obtain ⟨o4, a4, o3, a3, o2, a2, o1, a1, o0, a0, u⟩ := β
  have c1 : swapGate.Crosses leftHalf := ⟨1, mid_one, 2, mid_two, by decide, by decide⟩
  have c2 : ∀ x, ¬ (measP x ({0, 1} : Finset (Fin 4))).Crosses leftHalf := by
    rintro x ⟨u, -, v, hv, -, h⟩
    exact h hv
  have c3 : ∀ x, ¬ (measP x ({2, 3} : Finset (Fin 4))).Crosses leftHalf := by
    rintro x ⟨u, hu, v, -, h, -⟩
    change u ∈ ({2, 3} : Finset (Fin 4)) at hu
    revert u
    decide
  refine (countWith_one _ _ _ _ _ _ _).trans ?_
  rw [if_pos c1]
  refine (congrArg (1 + ·) (countWith_one (fun p : QOp (Fin 4) => p.Crosses leftHalf) _ (local_left true) _ o3 a3 _)).trans ?_
  rw [if_neg (c2 _), zero_add]
  refine (congrArg (1 + ·) (countWith_one (fun p : QOp (Fin 4) => p.Crosses leftHalf) _ (local_right true) _ o2 a2 _)).trans ?_
  rw [if_neg (c3 _), zero_add]
  refine (congrArg (1 + ·) (countWith_one (fun p : QOp (Fin 4) => p.Crosses leftHalf) _ (local_left false) _ o1 a1 _)).trans ?_
  rw [if_neg (c2 _), zero_add]
  refine (congrArg (1 + ·) (countWith_one (fun p : QOp (Fin 4) => p.Crosses leftHalf) _ (local_right false) _ o0 a0 _)).trans ?_
  rw [if_neg (c3 _), zero_add]
  rfl

lemma crossCode_chi : crossCode.Indep ∧ chi crossCode.space (dataIn (Function.Embedding.refl (Fin 4)) leftHalf : Set (Fin 4)) = 4 := by
  classical
  have h0 : ∀ j, crossCode.bin j ≠ 0 := by
    intro j h
    have h1 : ∀ j : Fin 4, ∃ q : Fin 4 × Fin 2, tvec (crossKind j) (crossRow j) q ≠ 0 := by
      unfold tvec
      decide
    obtain ⟨q, hq⟩ := h1 j
    exact hq (congrFun h q)
  have hrow : ∀ (a : Fin 4 → ZMod 2) (q b), ∑ j : Fin crossCode.r, a j * crossCode.bin j (q, b) =
      a 0 * tvec (crossKind 0) (crossRow 0) (q, b) + a 1 * tvec (crossKind 1) (crossRow 1) (q, b) +
        a 2 * tvec (crossKind 2) (crossRow 2) (q, b) + a 3 * tvec (crossKind 3) (crossRow 3) (q, b) :=
    fun a q b => Fin.sum_univ_four _
  have key : ∀ (U : Set (Fin 4)) (q r : Fin 4), q ∈ U → r ∈ U → (q = 0 ∧ r = 1 ∨ q = 2 ∧ r = 3) →
      IndepOn crossCode U ∧ ∀ j, ActsOn crossCode U j := by
    intro U q r hq hr hqr
    constructor
    · intro a ha j _
      have e1 := (hrow a q 0).symm.trans (ha q hq 0)
      have e2 := (hrow a q 1).symm.trans (ha q hq 1)
      have e3 := (hrow a r 0).symm.trans (ha r hr 0)
      have e4 := (hrow a r 1).symm.trans (ha r hr 1)
      change Fin 4 → ZMod 2 at a
      change Fin 4 at j
      rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [tvec, crossKind, crossRow] at e1 e2 e3 e4 <;> fin_cases j <;> assumption
    · intro j
      have h2 : ∀ j : Fin 4, ∃ b : Fin 2, tvec (crossKind j) (crossRow j) (q, b) ≠ 0 ∨
          tvec (crossKind j) (crossRow j) (r, b) ≠ 0 := by
        rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold tvec <;> decide
      obtain ⟨b, h | h⟩ := h2 j
      · exact ⟨q, hq, b, h⟩
      · exact ⟨r, hr, b, h⟩
  have m1 : ∀ q : Fin 4, q ∈ (dataIn (Function.Embedding.refl (Fin 4)) leftHalf : Set (Fin 4)) ↔ q ∈ leftHalf := fun q => by
    unfold dataIn
    simp
  obtain ⟨i1, a1⟩ := key (dataIn (Function.Embedding.refl (Fin 4)) leftHalf : Set (Fin 4)) 0 1 ((m1 0).mpr (by decide))
    ((m1 1).mpr (by decide)) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨i2, a2⟩ := key (dataIn (Function.Embedding.refl (Fin 4)) leftHalf : Set (Fin 4))ᶜ 2 3
    (fun h => absurd ((m1 2).mp h) (by decide)) (fun h => absurd ((m1 3).mp h) (by decide)) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hI, hchi⟩ := chi_eq_card crossCode _ i1 i2 h0
  refine ⟨hI, hchi.trans ?_⟩
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun j => ⟨a1 j, a2 j⟩)]
  exact Nat.card_fin 4

/-- **An entangling correction invalidates the bound of Theorem 13.**  On a path of four data qubits the circuit
applies one SWAP gate to the middle edge and then measures only inside the two halves.  With the SWAP operator as a
correction, which is the same for all outcomes, both tests of Lemma 27 hold and every branch is this correction
times the ideal projection.  The left half has intrinsic cost four, but only a single two-qubit operation acts on
both halves in every branch, so `χ_L ≤ 2 g_L` fails. -/
theorem entangling_correction :
    crossCode.Commuting ∧ crossCode.Indep ∧ swapMid * swapMidᴴ = 1 ∧
    (∀ β, (zeroStart (Function.Embedding.refl (Fin 4)) swapTree).K β =
      swapMid * crossCode.proj ((zeroStart (Function.Embedding.refl (Fin 4)) swapTree).report β)) ∧
    SectorTests crossCode.proj (fun (s : Fin 4 → ZMod 2)
      (β : {β : (zeroStart (Function.Embedding.refl (Fin 4)) swapTree).FTraj //
        (zeroStart (Function.Embedding.refl (Fin 4)) swapTree).report β = s}) =>
        (zeroStart (Function.Embedding.refl (Fin 4)) swapTree).K β.1) id (fun _ => swapMid) ∧
    chi crossCode.space (dataIn (Function.Embedding.refl (Fin 4)) leftHalf : Set (Fin 4)) = 4 ∧
    ∀ β, (zeroStart (Function.Embedding.refl (Fin 4)) swapTree).cross leftHalf β = 1 ∧
      ¬ chi crossCode.space (dataIn (Function.Embedding.refl (Fin 4)) leftHalf : Set (Fin 4)) ≤
        2 * (zeroStart (Function.Embedding.refl (Fin 4)) swapTree).cross leftHalf β := by
  have hc : ∀ β, (zeroStart (Function.Embedding.refl (Fin 4)) swapTree).cross leftHalf β = 1 := fun β =>
    swapTree_count β.2.1
  refine ⟨crossCode_commuting, crossCode_chi.1, swapMid_unitary, swapTree_K,
    sector_of_kraus crossCode crossCode_commuting _ (fun _ => swapMid) (fun _ => swapMid_unitary) fun β =>
      ⟨1, by rw [one_smul]; exact swapTree_K β⟩, crossCode_chi.2, fun β => ⟨hc β, ?_⟩⟩
  rw [crossCode_chi.2, hc β]
  decide

end Entangling

end C3
