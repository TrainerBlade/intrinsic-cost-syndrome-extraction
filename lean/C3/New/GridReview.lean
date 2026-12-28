import C3.New.Theorem38
import C3.New.GridDepth
import IntrinsicCost.Main.CountedPreparation

/-!
# Charging ancilla preparation in the grid constructions

A first parallel reset uses a single outcome per site. The two Kraus labels
are hidden, so this layer needs neither readout nor feedforward. We charge it
in the actual hardware depth. For the fixed schedules of Theorem 38 we allow
this specific preparation before the unitary layers and the final readout.
-/

set_option linter.unusedSectionVars false

namespace C3.Fixed

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {G : SimpleGraph V} {pos : D ↪ V} {R : Type}

/-- One parallel layer of outcome-free preparations of all ancillas. -/
noncomputable def silentPrep (G : SimpleGraph V) (pos : D ↪ V) : GLayer V (HwLocal G) where
  m := Fintype.card (Anc pos)
  prim := fun i => prepOp false ((Fintype.equivFin (Anc pos)).symm i).1
  prim_ok := fun _ => Or.inl (Finset.card_singleton _)
  disj := fun _ _ h => Finset.disjoint_singleton.mpr fun h' =>
    h ((Fintype.equivFin (Anc pos)).symm.injective (Subtype.ext h'))

lemma silentPrep_emb (o : (silentPrep G pos).Out) (a : (silentPrep G pos).KIdx) :
    ∃ z : ℂ, (silentPrep G pos).op o a * emb pos = z • emb pos := by
  classical
  have hK : outK (stateOf false) = resetK := by
    funext b x y
    simp only [outK, stateOf, cond_false, QOp.ket0, resetK]
    split_ifs <;> simp_all
  let r : (resetLayer G pos).Out := fun i => a i
  let k : (resetLayer G pos).KIdx := fun _ => (0 : Fin 1)
  have heq : (silentPrep G pos).op o a = (resetLayer G pos).op r k := by
    unfold GLayer.op
    simp only [silentPrep, prepOp, hK]
    rfl
  obtain ⟨b, hb⟩ : ∃ b : Anc pos → Fin 2, (resetLayer G pos).op r k =
      uOp (fun w : Anc pos => ({w.1} : Finset V))
        (fun w (i : Fin 2) => lift1 w.1 (resetK i)) b :=
    ⟨_, uLayer_op _ _ _ _ _ r k⟩
  rw [heq, hb, reset_emb pos b]
  exact ⟨_, rfl⟩

lemma silentPrep_first (next : (silentPrep G pos).Out → GTree V (HwLocal G) R) :
    PreparedFirst (GTree.step (silentPrep G pos) next) (Finset.univ.map pos) := by
  classical
  refine ⟨fun i hi => ?_, fun o => preparedFirst_univ (next o) _ ?_⟩
  · have h : ((silentPrep G pos).prim i).sites.card = 1 := Finset.card_singleton _
    unfold QOp.IsTwoQubit at hi
    omega
  · rw [Finset.eq_univ_iff_forall]
    intro v
    rw [Finset.mem_union]
    by_cases hv : ∃ q, pos q = v
    · obtain ⟨q, rfl⟩ := hv
      exact Or.inl (Finset.mem_map_of_mem pos (Finset.mem_univ q))
    · push Not at hv
      right
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Fintype.equivFin (Anc pos) ⟨v, hv⟩, ?_, prepOp_isPreparation false _⟩
      change ({((Fintype.equivFin (Anc pos)).symm (Fintype.equivFin (Anc pos) ⟨v, hv⟩)).1} : Finset V) = {v}
      rw [Equiv.symm_apply_apply]

lemma zeroInput_K (c : HwCircuit G pos R) (hz : ∀ w k, c.ancVec w k = QOp.ket0)
    (β : c.FTraj) (x y : D → Fin 2) :
    c.K β x y = (c.tree.op β.2.1 * emb pos) (fullCfg pos x β.2.2) y := by
  refine Eq.trans ?_ (zeroStart_K (pos := pos) c.tree (fun _ => (0 : Fin 1), β.2.1, β.2.2) x y)
  unfold HwCircuit.K
  simp only [hz]
  rfl

/-- Keep the same seed and report. The extra layer is independent of the seed. -/
noncomputable def FixedCircuit.charge (c : FixedCircuit G pos R) : FixedCircuit G pos R where
  start := c.start
  n := c.n
  p := c.p
  hp := c.hp
  sched := fun i => silentPrep G pos :: c.sched i
  rep := fun i r => c.rep i r.2

lemma FixedCircuit.charge_counts (c : FixedCircuit G pos R) : CountsPreparation c.charge.toHw :=
  fun i => silentPrep_first (fun _ => tree (c.sched i) (c.rep i))

lemma FixedCircuit.charge_trajectory (c : FixedCircuit G pos R) (h : c.ZeroStart)
    (γ : c.charge.toHw.FTraj) :
    ∃ (β : c.toHw.FTraj) (z : ℂ), c.charge.toHw.K γ = z • c.toHw.K β ∧
      c.charge.toHw.report γ = c.toHw.report β ∧
      c.charge.toHw.tree.layers γ.2.1 ≤ 1 + c.toHw.tree.layers β.2.1 := by
  obtain ⟨k, ⟨i, o, a, β⟩, b⟩ := γ
  obtain ⟨z, hz⟩ := silentPrep_emb (G := G) (pos := pos) o a
  refine ⟨(k, ⟨i, β⟩, b), z, ?_, rfl, ?_⟩
  · ext x y
    rw [Matrix.smul_apply, zeroInput_K c.charge.toHw h, zeroInput_K c.toHw h]
    let T := tree (c.sched i) (c.rep i)
    let q : ℂ := (Real.sqrt (c.p i) : ℝ)
    change ((q • (T.op β * (silentPrep G pos).op o a)) * emb pos) (fullCfg pos x b) y =
      z • (((q • T.op β) * emb pos) (fullCfg pos x b) y)
    rw [Matrix.smul_mul, Matrix.mul_assoc, hz, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_comm]
  · change (if 0 < (silentPrep G pos).m then 1 else 0) + (tree (c.sched i) (c.rep i)).layers β ≤
      1 + (tree (c.sched i) (c.rep i)).layers β
    split_ifs <;> omega

theorem FixedCircuit.charge_exact (C : PauliList D) (hC : C.Commuting)
    (c : FixedCircuit G pos (Fin C.r → ZMod 2)) (h : c.ZeroStart)
    (hex : c.toHw.IsExact C) : c.charge.toHw.IsExact C := by
  refine exact_of_prop C hC _ fun γ => ?_
  obtain ⟨β, z, hk, hr, -⟩ := c.charge_trajectory h γ
  obtain ⟨u, hu⟩ := Upstream.Theorem35.t35_K_prop C hC c.toHw hex β
  exact ⟨z * u, by rw [hk, hr, hu, smul_smul]⟩

theorem FixedCircuit.charge_depth (c : FixedCircuit G pos R) (h : c.ZeroStart) :
    c.charge.toHw.depth ≤ 1 + c.toHw.depth := by
  classical
  unfold HwCircuit.depth
  refine Finset.sup_le fun γ hγ => ?_
  obtain ⟨β, z, hk, _, hle⟩ := c.charge_trajectory h γ
  have hne : c.toHw.K β ≠ 0 := fun he => (Finset.mem_filter.mp hγ).2 (by rw [hk, he, smul_zero])
  exact hle.trans (Nat.add_le_add_left (Finset.le_sup
    (f := fun β : c.toHw.FTraj => c.toHw.tree.layers β.2.1) (b := β)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) 1)

/-- The only nonunitary layer allowed before final readout is an explicit
first preparation. Each primitive there has exactly one public outcome. -/
def FixedCircuit.PreparedReadout (c : FixedCircuit G pos R) : Prop :=
  ∀ i, ∃ (ls : List (GLayer V (HwLocal G))) (M : GLayer V (HwLocal G)),
    c.sched i = silentPrep G pos :: (ls ++ [M]) ∧ (∀ L ∈ ls, UnitaryLayer L) ∧
    ∀ j, (M.prim j).IsPauliMeas ∧ (M.prim j).sites.card = 1

lemma FixedCircuit.charge_readout (c : FixedCircuit G pos R) (h : c.FinalReadout) :
    c.charge.PreparedReadout := by
  intro i
  obtain ⟨ls, M, heq, hu, hm⟩ := h i
  exact ⟨ls, M, congrArg (List.cons (silentPrep G pos)) heq, hu, hm⟩

/-- Fixed-depth candidates counting the cost of preparations. -/
def fixedDepthsPrep (C : PauliList D) (m : ℕ) : Set ℕ :=
  {t | ∃ (pos : D ↪ Fin m × Fin m) (c : FixedCircuit (gridGraph m m) pos (Fin C.r → ZMod 2)),
    c.toHw.IsExact C ∧ CountsPreparation c.toHw ∧ c.toHw.depth = t}

/-- The subclass consisting of one preparation, unitary gates and one final readout. -/
def readoutDepthsPrep (C : PauliList D) (m : ℕ) : Set ℕ :=
  {t | ∃ (pos : D ↪ Fin m × Fin m) (c : FixedCircuit (gridGraph m m) pos (Fin C.r → ZMod 2)),
    c.toHw.IsExact C ∧ CountsPreparation c.toHw ∧ c.PreparedReadout ∧ c.toHw.depth = t}

lemma readoutDepthsPrep_subset (C : PauliList D) (m : ℕ) : readoutDepthsPrep C m ⊆ fixedDepthsPrep C m :=
  fun _ ⟨pos, c, h, hp, _, h'⟩ => ⟨pos, c, h, hp, h'⟩

/-- Theorem 38 under the preparation convention of Section II B. Both minima
are between positive multiples of √n, uniformly over all m² ≥ 2n. -/
theorem theorem_38_counted (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (w δ : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
      C.Commuting → C.Valid → R * Fintype.card D ≤ C.k → (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance →
      HasBoundedGenerators C w δ → n₀ ≤ Fintype.card D → ∀ m : ℕ, 2 * Fintype.card D ≤ m ^ 2 →
        (readoutDepthsPrep C m).Nonempty ∧ c₁ * Real.sqrt (Fintype.card D) ≤ (sInf (fixedDepthsPrep C m) : ℕ) ∧
        sInf (fixedDepthsPrep C m) ≤ sInf (readoutDepthsPrep C m) ∧
        ((sInf (readoutDepthsPrep C m) : ℕ) : ℝ) ≤ c₂ * Real.sqrt (Fintype.card D) := by
  refine ⟨fixedConst a, readoutConst w δ + 1, fixedConst_pos ha,
    add_pos (readoutConst_pos w δ) one_pos, lengthThreshold a, ?_⟩
  intro D _ _ C hC hV hk hd hB hn m hm
  have hn1 : 1 ≤ Fintype.card D := (le_max_left _ _).trans hn
  obtain ⟨pos, c, h1, h2, hz, h3⟩ := final_readout_upper C hC hV hB hn1 hm
  have hmem : c.charge.toHw.depth ∈ readoutDepthsPrep C m :=
    ⟨pos, c.charge, c.charge_exact C hC hz h1, c.charge_counts, c.charge_readout h2, rfl⟩
  refine ⟨⟨_, hmem⟩, ?_, ?_, le_trans (b := (c.charge.toHw.depth : ℝ)) (by exact_mod_cast Nat.sInf_le hmem) ?_⟩
  · obtain ⟨pos', c', h4, -, h5⟩ := Nat.sInf_mem ⟨_, readoutDepthsPrep_subset C m hmem⟩
    have h6 := family_lower hR ha C hC hV hk hd hn pos' c' h4
    rw [← h5]
    exact h6.trans (by exact_mod_cast T2_le_depth c'.toHw)
  · exact Nat.sInf_le (readoutDepthsPrep_subset C m (Nat.sInf_mem ⟨_, hmem⟩))
  · have h4 : (c.charge.toHw.depth : ℝ) ≤ 1 + c.toHw.depth := by exact_mod_cast c.charge_depth hz
    have h5 : 1 ≤ Real.sqrt (Fintype.card D) := Real.one_le_sqrt.mpr (by exact_mod_cast hn1)
    rw [add_mul, one_mul, add_comm]
    exact h4.trans (add_le_add h5 h3)

-- Adapted from C3.New.Theorem38, now counting both kinds of preparation.
/-- **The advantage of classical feedforward.**  On grids with `N = m² ≥ (κ n)²` sites, some placement has an adaptive exact circuit of
constant depth, while every exact circuit without classical feedforward has depth at least `c₁ √n` for every placement; on these grids
(with `N ≥ 2n`) this order is attained. -/
theorem feedforward_advantage_counted (R a κ : ℝ) (hR : 0 < R) (ha : 0 < a) (hκ : 0 < κ) (w δ : ℕ) :
    ∃ c₀ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
      C.Commuting → C.Valid → R * Fintype.card D ≤ C.k → (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance → HasBoundedGenerators C w δ →
      n₀ ≤ Fintype.card D → ∀ m : ℕ, 2 * Fintype.card D ≤ m ^ 2 → κ * Fintype.card D ≤ m →
        (exactDepthsPrep C m).Nonempty ∧ (DminPrep C m : ℝ) ≤ c₀ ∧ c₁ * Real.sqrt (Fintype.card D) ≤ (sInf (fixedDepthsPrep C m) : ℕ) ∧
        ((sInf (fixedDepthsPrep C m) : ℕ) : ℝ) ≤ c₂ * Real.sqrt (Fintype.card D) := by
  obtain ⟨c₁, c₂, h1, h2, n₀, h⟩ := theorem_38_counted R a hR ha w δ
  refine ⟨(gridConst w δ 1 + 1) * max 1 κ⁻¹, c₁, c₂, h1, h2, max 1 n₀, ?_⟩
  intro D _ _ C hC hV hk hd hB hn m hm hκm
  have hn1 : 1 ≤ Fintype.card D := (le_max_left _ _).trans hn
  obtain ⟨-, h3, h4, h5⟩ := h D C hC hV hk hd hB ((le_max_right _ _).trans hn) m hm
  obtain ⟨pos, c, h6, hprep, -, -, h7⟩ := upper_bound_counted C hC hB hn1 (ℓ := m) (by omega)
  have hmem : c.depth ∈ exactDepthsPrep C m := ⟨pos, c, h6, hprep, rfl⟩
  refine ⟨⟨_, hmem⟩, ?_, h3, le_trans (by exact_mod_cast h4) h5⟩
  refine (le_trans (by exact_mod_cast Nat.sInf_le hmem) h7).trans ?_
  refine mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) (add_pos (gridConst_pos w δ 1) one_pos).le
  have h8 : (0 : ℝ) < Fintype.card D := by exact_mod_cast hn1
  rw [sqrt_side, div_le_iff₀ (lt_of_lt_of_le (by positivity) hκm)]
  calc (Fintype.card D : ℝ) = κ⁻¹ * (κ * Fintype.card D) := by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
    _ ≤ κ⁻¹ * m := mul_le_mul_of_nonneg_left hκm (by positivity)

end C3.Fixed

namespace C3.Slots

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic Upstream.Corollary39
open C3.Fixed (Start FixedCircuit silentPrep silentPrep_first)

section Class

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : Type} [Fintype D] [DecidableEq D] {pos : D ↪ V} {C : PauliList D}
  {J : Finset (Fin C.r)}

/- The next two proofs adapt class_block and all_checks in C3.New.CheckBlocks.
The two local rotations and one measurement require three extra layers per
color. Keeping this sharper intermediate bound leaves room for preparation. -/
theorem class_block_three {w M : ℕ} (hw : C.WeightLE w) (hM : Matchings G pos M) (hne : ∀ j ∈ J, (bsupp (C.bin j)).Nonempty)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (bsupp (C.bin i)) (bsupp (C.bin j))) :
    Block G pos (fun s : Fin C.r → ZMod 2 => facOn C J s) (2 * (w - 1) * M + 3) := by
  classical
  obtain ⟨rep, Fd, hrep, -, hinv, hFd, hcollect⟩ := collect hw hM hne hdisj
  obtain ⟨u, hu, hu', hUU, hrot⟩ := rotate hdisj
  have hblock := (((Block.locals (G := G) (pos := pos) u hu).comp hcollect).comp (Block.meas (G := G) (pos := pos) rep hrep)).comp
    (hcollect.comp (Block.locals (G := G) (pos := pos) (fun q => (u q)ᴴ) hu'))
  have ht : 1 + (w - 1) * M + 1 + ((w - 1) * M + 1) ≤ 2 * (w - 1) * M + 3 := by
    rw [Nat.mul_assoc]
    omega
  refine (hblock.mono ht).map (fun p => IntrinsicCost.bits p.1.2) ?_
  rintro ⟨⟨⟨⟨⟩, ⟨⟩⟩, r⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  have h1 : locOp (fun q => (u q)ᴴ) * detM Fd * (measOp rep r * (detM Fd * locOp u)) =
      conjHom (locOp u) hUU (detM Fd * (measOp rep r * detM Fd)) := by
    change _ = (locOp u)ᴴ * (detM Fd * (measOp rep r * detM Fd)) * locOp u
    rw [locOp_conjTranspose]
    simp only [Matrix.mul_assoc]
  refine h1.trans ?_
  rw [parity_part hinv hFd, map_list_prod, List.map_ofFn]
  unfold facOn
  congr 2
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j ∈ J
  · rw [dif_pos hj, if_pos hj]
    change (locOp u)ᴴ * ((1 / 2 : ℂ) • (1 + zs ((r ⟨j, hj⟩ : ℕ) : ZMod 2) • pauliOp (zvec C j))) * locOp u = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU, Matrix.mul_smul, Matrix.smul_mul, hrot j hj]
    unfold fac IntrinsicCost.bits
    rw [dif_pos hj]
    unfold PauliList.check
    congr 2
    rw [smul_smul, zs_add]
    congr 1
    change _ = zs _ * zs (C.sign j) * zs (C.sign j)
    rw [mul_assoc, zs_mul_self, mul_one]
  · rw [dif_neg hj, if_neg hj, map_one]

variable (C)

/-- **All checks.**  The classes of a greedy coloring with at most `w (δ - 1) + 1` colors are measured one after the other. -/
theorem all_checks_three (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty) {w δ M : ℕ} (hw : C.WeightLE w) (hδ : C.IncidenceLE δ)
    (hM : Matchings G pos M) :
    Block G pos (fun s : Fin C.r → ZMod 2 => C.proj s) ((w * (δ - 1) + 1) * (2 * (w - 1) * M + 3)) := by
  classical
  obtain ⟨f, hf1, hf2⟩ := greedy_coloring (fun i j : Fin C.r => ¬ Disjoint (bsupp (C.bin i)) (bsupp (C.bin j)))
    (fun i j h h' => h h'.symm) (w * (δ - 1)) Finset.univ (fun i _ => conflict_degree C hw hδ i)
  have key : ∀ k : ℕ, Block G pos (fun s : Fin C.r → ZMod 2 => facOn C (Finset.univ.filter fun j => f j < k) s) (k * (2 * (w - 1) * M + 3)) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_mul]
      refine Block.one 0 ?_
      have h1 : (Finset.univ.filter fun j => f j < 0) = ∅ := by simp
      rw [h1, facOn_empty]
    | succ k ih =>
      have hblock := class_block_three (G := G) (pos := pos) (C := C) (J := Finset.univ.filter fun j => f j = k) hw hM (fun j _ => hne j) (by
        intro i hi j hj hij
        by_contra hcon
        exact hf2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij hcon ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
      have hd : Disjoint (Finset.univ.filter fun j => f j = k) (Finset.univ.filter fun j => f j < k) := by
        rw [Finset.disjoint_left]
        intro j hj hj'
        have h1 := (Finset.mem_filter.mp hj).2
        have h2 := (Finset.mem_filter.mp hj').2
        omega
      have hu : (Finset.univ.filter fun j => f j = k) ∪ (Finset.univ.filter fun j => f j < k) = Finset.univ.filter fun j => f j < k + 1 := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [Nat.succ_mul]
      refine (ih.comp hblock).map (fun p j => if j ∈ Finset.univ.filter (fun j => f j = k) then p.2 j else p.1 j) ?_
      intro p
      rw [facOn_mul C hC hd, hu]
  refine (key (w * (δ - 1) + 1)).map id fun s => ?_
  have h1 : (Finset.univ.filter fun j => f j < w * (δ - 1) + 1) = Finset.univ := Finset.filter_true_of_mem fun j _ => Nat.lt_succ_of_le (hf1 j)
  rw [h1, facOn_univ]
  rfl

lemma after_preparation (hC : C.Commuting) (T : GTree V (HwLocal G) (Fin C.r → ZMod 2))
    (hex : ((C3.Fixed.zeroS pos).run T).IsExact C) :
    ((C3.Fixed.zeroS pos).run (.step (silentPrep G pos) (fun _ => T))).IsExact C := by
  refine C3.exact_of_prop C hC _ ?_
  rintro ⟨k, ⟨o, a, β⟩, b⟩
  obtain ⟨z, hz⟩ := C3.Fixed.silentPrep_emb (G := G) (pos := pos) o a
  obtain ⟨u, hu⟩ := Upstream.Theorem35.t35_K_prop C hC _ hex (k, β, b)
  refine ⟨z * u, ?_⟩
  rw [mul_smul]
  change _ = z • (u • C.proj (((C3.Fixed.zeroS pos).run T).report (k, β, b)))
  rw [← hu]
  ext x y
  rw [Matrix.smul_apply]
  refine (zeroStart_K (pos := pos) (.step (silentPrep G pos) (fun _ => T)) (k, ⟨o,a,β⟩, b) x y).trans ?_
  change (T.op β * (silentPrep G pos).op o a * emb pos) (fullCfg pos x b) y =
    z • ((zeroStart pos T).K (k, β, b) x y)
  rw [Matrix.mul_assoc, hz, Matrix.mul_smul, Matrix.smul_apply, zeroStart_K]

/-- Appendix E with an explicitly charged initial reset. The stated budget
still holds, since there is at least one color in the budget. -/
theorem grid_schedule_counted (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty)
    (hn : 1 ≤ Fintype.card D) {w δ : ℕ} (hw : C.WeightLE w) (hδ : C.IncidenceLE δ)
    {a b : ℕ} (hab : a ≤ b) (hN : Fintype.card D ≤ a * b) :
    ∃ (pos : D ↪ Fin a × Fin b) (sh : List (Slot (gridGraph a b)))
      (T : GTree (Fin a × Fin b) (HwLocal (gridGraph a b)) (Fin C.r → ZMod 2)),
      let sh' := Slot.gate (silentPrep (gridGraph a b) pos) :: sh
      sh'.length ≤ totalLayers (Fintype.card D) a b w δ ∧ (∀ L, Slot.gate L ∈ sh' → ∀ i, Simple (L.prim i)) ∧
      Follows sh' T ∧ ((C3.Fixed.zeroS pos).run T).IsExact C ∧ CountsPreparation ((C3.Fixed.zeroS pos).run T) := by
  obtain ⟨pos, hM⟩ := placement_matchings (D := D) hn hab hN
  obtain ⟨sh, T, h1, h2, h3, h4⟩ := exact_run C hC (all_checks_three C hC hne hw hδ hM)
  let L := silentPrep (gridGraph a b) pos
  refine ⟨pos, sh, .step L (fun _ => T), ?_, ?_, Follows.gate L _ (fun _ => h3),
    after_preparation C hC T h4, silentPrep_first (fun _ => T)⟩
  · change sh.length + 1 ≤ _
    unfold totalLayers
    rw [Nat.mul_add] at h1 ⊢
    omega
  · intro M hM'
    rcases List.mem_cons.mp hM' with h | h
    · cases h
      exact fun _ => Or.inr ⟨Finset.card_singleton _, Or.inr (Or.inr ⟨_, rfl⟩)⟩
    · exact h2 M h

theorem grid_circuit_counted (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty)
    (hn : 1 ≤ Fintype.card D) {w δ : ℕ} (hw : C.WeightLE w) (hδ : C.IncidenceLE δ)
    {a b : ℕ} (hab : a ≤ b) (hN : Fintype.card D ≤ a * b) :
    ∃ (pos : D ↪ Fin a × Fin b) (c : HwCircuit (gridGraph a b) pos (Fin C.r → ZMod 2)),
      c.IsExact C ∧ CountsPreparation c ∧ c.AllPrims Simple ∧ c.depth ≤ totalLayers (Fintype.card D) a b w δ := by
  classical
  obtain ⟨pos, sh, T, h1, h2, h3, h4, h5⟩ := grid_schedule_counted C hC hne hn hw hδ hab hN
  refine ⟨pos, _, h4, h5, h3.allPrims h2 corrLayer_simple, ?_⟩
  refine Finset.sup_le fun β _ => ?_
  exact (h3.layers_le β.2.1).trans h1

/-- The numerical budget in Appendix E includes preparation. -/
theorem grid_example_counted (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty)
    (hn : 1 ≤ Fintype.card D) (hw : C.WeightLE 6) (hδ : C.IncidenceLE 6) :
    ∃ (pos : D ↪ Fin (4 * Fintype.card D) × Fin (4 * Fintype.card D))
      (c : HwCircuit (gridGraph (4 * Fintype.card D) (4 * Fintype.card D)) pos (Fin C.r → ZMod 2)),
      c.IsExact C ∧ CountsPreparation c ∧ c.AllPrims Simple ∧ c.depth ≤ 15965 := by
  obtain ⟨pos, c, h1, hp, h2, h3⟩ := grid_circuit_counted C hC hne hn hw hδ (le_refl (4 * Fintype.card D)) (by nlinarith)
  rw [(layers_example hn).1, (layers_example hn).2] at h3
  exact ⟨pos, c, h1, hp, h2, h3⟩

lemma counted_list {R : Type} (ls tail : List (GLayer V (HwLocal G))) (rep : C3.Fixed.Record ls → R)
    (h : ls = silentPrep G pos :: tail) :
    PreparedFirst (C3.Fixed.tree ls rep) (Finset.univ.map pos) := by
  subst ls
  exact silentPrep_first (fun o => C3.Fixed.tree tail (fun r => rep (o, r)))

/-- Frame tracking erases only the correction slots, so it retains the
preparation of all ancillas in the first layer. -/
theorem framed_grid_circuit_counted (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty)
    (hn : 1 ≤ Fintype.card D) {w δ : ℕ} (hw : C.WeightLE w) (hδ : C.IncidenceLE δ)
    {a b : ℕ} (hab : a ≤ b) (hN : Fintype.card D ≤ a * b) :
    ∃ (pos : D ↪ Fin a × Fin b) (c : FixedCircuit (gridGraph a b) pos ((Fin C.r → ZMod 2) × BinVec D)),
      c.start = C3.Fixed.zeroS pos ∧ c.n = 1 ∧ CountsPreparation c.toHw ∧
      (∀ i, ∀ L ∈ c.sched i, ∀ j, Simple (L.prim j)) ∧ c.toHw.IsFramedExact C ∧
      (∀ β, ∃ z : ℂ, c.toHw.K β = z • (pauliOp (c.toHw.report β).2 * C.proj (c.toHw.report β).1)) ∧
      c.toHw.depth ≤ totalLayers (Fintype.card D) a b w δ := by
  obtain ⟨pos, sh, T, h1, h2, h3, h4, -⟩ := grid_schedule_counted C hC hne hn hw hδ hab hN
  obtain ⟨c, e1, e2, e3, e4, e5, e6⟩ := framed_schedule C hC (C3.Fixed.zeroS pos) h3
    (fun L hL => tracksL_of fun i => (h2 L hL i).tracks) h4
  refine ⟨pos, c, e1, e2, ?_, fun i L hL j => ?_, e4, e5, (e6.trans (gates_length_le _)).trans h1⟩
  · exact fun i => counted_list (pos := pos) (c.sched i) (gates sh) (c.rep i) (e3 i)
  · rw [e3 i] at hL
    exact h2 L (mem_gates hL) j

end Class

end C3.Slots
