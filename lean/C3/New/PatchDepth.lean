import C3.New.PatchCuts
import C3.New.LayerCapacity
import C3.New.InterleavedCounts

/-!
# The depth of the rotated surface code with preparation and measurement layers

If every two-qubit operation of an exact circuit is a CNOT gate, a CZ gate or a projective measurement of a
single two-qubit Pauli operator, the two regions of `PatchCuts` and Lemma 17 give `4 w - 2 ≤ w (D - 1)`, and
`4 w - 2 ≤ w (D - 2)` when the preparation of the ancilla qubits is counted.  Hence the minimum depth is six
with counted preparation (`patch_depth_six`).  If the check qubits are supplied in the states `|+⟩` and
`|0⟩` at no cost, the minimum depth is five (`patch_depth_five`).

`supplied_exact` removes the layer of preparations from the circuit of a schedule.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Circuits with supplied product states -/

section Supplied

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {r T : ℕ} {H : Fin r → D → ZMod 2}

open Classical in
/-- The state supplied at a site: `|+⟩` for the check qubits of the `X` checks, `|0⟩` otherwise. -/
noncomputable def supplied (kind : Fin r → Bool) (E : CheckSites G pos H) (v : V) : Fin 2 → ℂ :=
  if ∃ j, kind j = false ∧ E.anc j = v then QOp.ketPlus else QOp.ket0

omit [Fintype V] [Fintype D] [DecidableEq D] in
lemma supplied_norm (kind : Fin r → Bool) (E : CheckSites G pos H) (v : V) :
    ∑ b, ‖supplied kind E v b‖ ^ 2 = 1 := by
  unfold supplied
  split_ifs
  · simp only [QOp.ketPlus, Complex.norm_real, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  · simp [QOp.ket0]

/-- The circuit with the tree `t` in which the check qubits start in the states of their checks. -/
noncomputable def suppliedStart {R : Type} (kind : Fin r → Bool) (E : CheckSites G pos H)
    (t : GTree V (HwLocal G) R) : HwCircuit G pos R where
  ancK := fun _ => 1
  ancVec := fun w _ => supplied kind E w.1
  anc_norm := fun w => by
    rw [Fin.sum_univ_one]
    exact supplied_norm kind E w.1
  tree := t

/-- Every ancilla qubit starts in `|0⟩` or in `|+⟩`. -/
def StartsInProduct {R : Type} (c : HwCircuit G pos R) : Prop :=
  ∀ w k, c.ancVec w k = QOp.ket0 ∨ c.ancVec w k = QOp.ketPlus

omit [DecidableEq D] in
open Classical in
/-- The product state in terms of the support after the preparations. -/
lemma supplied_prod (kind : Fin r → Bool) (E : CheckSites G pos H) (y : D → Fin 2)
    (a : Anc pos → Fin 2) : ∏ w : Anc pos, supplied kind E w.1 (a w) =
      (if Src kind E (List.finRange r) (fullCfg pos y a) y then 1 else 0) *
        ∏ w : Anc pos, if ∃ j, kind j = false ∧ E.anc j = w.1 then rh else 1 := by
  have h1 : ∀ w : Anc pos, supplied kind E w.1 (a w) =
      if (∃ j, kind j = false ∧ E.anc j = w.1) then rh else (if a w = 0 then 1 else 0) := by
    intro w
    unfold supplied
    split_ifs with h2 h3 <;> simp_all [QOp.ket0, ketPlus_eq]
  have h2 : Src kind E (List.finRange r) (fullCfg pos y a) y ↔
      ∀ w : Anc pos, (¬ ∃ j, kind j = false ∧ E.anc j = w.1) → a w = 0 := by
    unfold Src
    constructor
    · rintro ⟨-, h3⟩ w hw
      have h4 := h3 w.1 w.2 fun j _ hj h5 => hw ⟨j, hj, h5⟩
      rwa [fullCfg_anc] at h4
    · intro h3
      refine ⟨fun q => fullCfg_data pos y a q, fun v hv hv' => ?_⟩
      have h4 := h3 ⟨v, hv⟩ fun ⟨j, hj, h5⟩ => hv' j (List.mem_finRange j) hj h5
      exact (fullCfg_anc pos y a ⟨v, hv⟩).trans h4
  rw [Finset.prod_congr rfl fun w _ => h1 w]
  by_cases h3 : Src kind E (List.finRange r) (fullCfg pos y a) y
  · rw [if_pos h3, one_mul]
    refine Finset.prod_congr rfl fun w _ => ?_
    split_ifs with h4 h5
    · rfl
    · rfl
    · exact absurd (h2.mp h3 w h4) h5
  · rw [if_neg h3, zero_mul]
    rw [h2] at h3
    push Not at h3
    obtain ⟨w, hw, h4⟩ := h3
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by
      rw [if_neg (by push Not; exact hw), if_neg h4])

variable (S : Schedule H T) (kind : Fin r → Bool) (E : CheckSites G pos H) {N : ℕ} (cd : Coding V N)

/-- The layers of a schedule after the preparations. -/
noncomputable def Schedule.rest : List (List Gate) :=
  ((List.range T).map (S.pairs kind pos E.anc)).map (List.map (cxg cd)) ++
    [measL kind E cd (List.finRange r)]

omit [Fintype V] [DecidableEq D] in
lemma Schedule.rest_valid : ∀ l ∈ S.rest kind E cd, LayerValid G cd.dec l := fun l hl =>
  S.prog_valid kind E cd l (List.mem_cons_of_mem _ hl)

/-- **The circuit of a schedule with supplied check qubits**: `T` layers of CNOT gates and one layer of
measurements. -/
noncomputable def Schedule.suppliedCircuit (σ : Fin r → ZMod 2) : HwCircuit G pos (Fin r → ZMod 2) :=
  suppliedStart kind E (progTree G cd.dec (fun ρ (j : Fin r) => ρ j.val + σ j) (S.rest kind E cd)
    (S.rest_valid kind E cd) 0)

/-- **Supplying the check qubits in their states instead of preparing them keeps a circuit exact.** -/
theorem Schedule.supplied_exact (σ : Fin r → ZMod 2) (hC : (cssCode kind H σ).Commuting)
    (hex : (S.circuit kind E cd σ).IsExact (cssCode kind H σ)) :
    (S.suppliedCircuit kind E cd σ).IsExact (cssCode kind H σ) := by
  classical
  refine exact_of_prop _ hC _ fun β => ?_
  obtain ⟨k, β', z⟩ := β
  let o : (i : Fin (prepL kind E cd (List.finRange r)).length) →
      Fin (gateOp cd.dec 0 ((prepL kind E cd (List.finRange r)).get i)).nOut :=
    fun i => ⟨0, (gateOp_pos _ _ _).1⟩
  let a : (i : Fin (prepL kind E cd (List.finRange r)).length) →
      Fin (gateOp cd.dec 0 ((prepL kind E cd (List.finRange r)).get i)).nKr :=
    fun i => ⟨0, (gateOp_pos _ _ _).2⟩
  have hrec : record (prepL kind E cd (List.finRange r)) (fun i => (o i).val) 0 = 0 :=
    record_of_noMeas _ _ _ fun g hg => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg; rfl
  obtain ⟨c, h1, hc⟩ := prep_layer kind E cd (List.finRange r) (List.nodup_finRange r)
    (prepL_valid kind E cd) 0 o a
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (hc fun _ => rfl).ne'
  -- the same trajectory of the circuit with preparations
  have key : ∀ ρ (_ : ρ = 0) (β'' : (progTree G cd.dec (fun ρ (j : Fin r) => ρ j.val + σ j)
      (S.rest kind E cd) (S.rest_valid kind E cd) ρ).Traj), HEq β'' β' →
      (progTree G cd.dec (fun ρ (j : Fin r) => ρ j.val + σ j) (S.rest kind E cd)
        (S.rest_valid kind E cd) ρ).report β'' = (S.suppliedCircuit kind E cd σ).report ⟨k, β', z⟩ ∧
      ∃ w : ℂ, ∀ x y, (S.suppliedCircuit kind E cd σ).K ⟨k, β', z⟩ x y = w *
        ((progTree G cd.dec (fun ρ (j : Fin r) => ρ j.val + σ j) (S.rest kind E cd)
          (S.rest_valid kind E cd) ρ).op β'' *
            ((layerOf G cd.dec 0 (prepL kind E cd (List.finRange r)) (prepL_valid kind E cd)).op o a *
              emb pos)) (fullCfg pos x z) y := by
    rintro ρ rfl β'' h2
    obtain rfl := eq_of_heq h2
    refine ⟨rfl, (∏ w : Anc pos, if ∃ j, kind j = false ∧ E.anc j = w.1 then rh else 1) * (c : ℂ)⁻¹,
      fun x y => ?_⟩
    change ∑ b : Anc pos → Fin 2, _ * ∏ w : Anc pos, supplied kind E w.1 (b w) = _
    rw [Matrix.mul_apply, sum_cfg pos, Finset.sum_eq_single y, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [supplied_prod kind E y b, h1]
      split_ifs
      · rw [one_mul]
        calc _ = ((progTree G cd.dec (fun ρ (j : Fin r) => ρ j.val + σ j) (S.rest kind E cd)
              (S.rest_valid kind E cd) 0).op β'' (fullCfg pos x z) (fullCfg pos y b)) *
              ∏ w : Anc pos, (if ∃ j, kind j = false ∧ E.anc j = w.1 then rh else 1) := rfl
          _ = _ := by field_simp
      · rw [zero_mul, mul_zero, mul_zero, mul_zero]
    · intro y' _ hy'
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [h1, if_neg, mul_zero]
      rintro ⟨h3, -⟩
      exact hy' (funext fun q => (fullCfg_data pos y' b q).symm.trans (h3 q))
    · intro h3
      exact absurd (Finset.mem_univ _) h3
  obtain ⟨β'', h2⟩ : ∃ β'' : (progTree G cd.dec (fun ρ (j : Fin r) => ρ j.val + σ j)
      (S.rest kind E cd) (S.rest_valid kind E cd) (record (prepL kind E cd (List.finRange r))
        (fun i => (o i).val) 0)).Traj, HEq β'' β' := by
    rw [hrec]
    exact ⟨β', HEq.rfl⟩
  obtain ⟨h3, w, h4⟩ := key _ hrec β'' h2
  obtain ⟨t, ht⟩ := CheckP10.t35_K_prop (cssCode kind H σ) hC _ hex
    ⟨fun _ => (0 : Fin 1), ⟨o, a, β''⟩, z⟩
  refine ⟨w * t, ?_⟩
  have h6 : (S.circuit kind E cd σ).report ⟨fun _ => (0 : Fin 1), ⟨o, a, β''⟩, z⟩ =
      (S.suppliedCircuit kind E cd σ).report ⟨k, β', z⟩ := h3
  ext x y
  refine (h4 x y).trans ?_
  have h5 : (S.circuit kind E cd σ).K ⟨fun _ => (0 : Fin 1), ⟨o, a, β''⟩, z⟩ x y =
      t * (cssCode kind H σ).proj ((S.suppliedCircuit kind E cd σ).report ⟨k, β', z⟩) x y := by
    rw [← h6]
    exact congrFun (congrFun ht x) y
  refine Eq.trans ?_ (mul_assoc w t _).symm
  refine congrArg (w * ·) (Eq.trans ?_ h5)
  refine Eq.trans ?_ (zeroStart_K _ _ x y).symm
  exact congrFun (congrFun (Matrix.mul_assoc _ _ _).symm _) _

/-- The layers of the circuit with supplied check qubits. -/
theorem Schedule.supplied_counts (σ : Fin r → ZMod 2) (hr : 0 < r)
    (hT : ∀ t : Fin T, ∃ j q, H j q ≠ 0 ∧ S.time j q = t) :
    (S.suppliedCircuit kind E cd σ).AllPrims ProgramGate ∧
      StartsInProduct (S.suppliedCircuit kind E cd σ) ∧
      (S.suppliedCircuit kind E cd σ).depth = T + 1 := by
  classical
  refine ⟨progTree_allPrims ProgramGate (fun g ρ hg => hg.programGate ρ) _ (S.rest_valid kind E cd) 0,
    fun w _ => ?_, ?_⟩
  · change supplied kind E w.1 = _ ∨ supplied kind E w.1 = _
    unfold supplied
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · obtain ⟨β₀, hβ₀⟩ := exists_K_ne_zero (S.suppliedCircuit kind E cd σ)
    have h1 : ∀ β : (S.suppliedCircuit kind E cd σ).FTraj,
        (S.suppliedCircuit kind E cd σ).tree.layers β.2.1 = T + 1 := fun β => by
      refine (progTree_layers _ (S.rest_valid kind E cd) 0 β.2.1).trans ?_
      have h2 := S.prog_length kind E cd hr
      have h3 : (Finset.univ.filter fun t : Fin T => (S.edgesAt t).Nonempty).card = T := by
        rw [Finset.filter_true_of_mem fun t _ => ?_, Finset.card_univ, Fintype.card_fin]
        obtain ⟨j, q, h4, h5⟩ := hT t
        exact ⟨(j, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, by rw [h5]⟩⟩
      rw [h3] at h2
      have h4 : S.prog kind E cd = prepL kind E cd (List.finRange r) :: S.rest kind E cd := rfl
      rw [h4, List.countP_cons] at h2
      have h5 : (prepL kind E cd (List.finRange r)).isEmpty = false := by
        obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
        rw [List.finRange_succ]
        rfl
      rw [h5] at h2
      simp only [Bool.not_false, if_true] at h2
      omega
    unfold HwCircuit.depth
    refine le_antisymm (Finset.sup_le fun β _ => (h1 β).le) ?_
    rw [← h1 β₀]
    exact Finset.le_sup (f := fun β : (S.suppliedCircuit kind E cd σ).FTraj =>
      (S.suppliedCircuit kind E cd σ).tree.layers β.2.1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ₀⟩)

end Supplied

/-! ### The rotated patch -/

section Patch

variable {h w : ℕ} (σ : Fin (Fintype.card (Cell h w)) → ZMod 2)

/-- The region of `PatchCuts` as a test on the sites. -/
noncomputable def rowsTest (b : ℕ) (v : (Fin h × Fin w) ⊕ Fin (patch h w σ).r) : Bool := by
  classical
  exact decide (v ∈ rowsRegion σ b)

lemma reg_rowsTest (b : ℕ) : reg (rowsTest σ b) = rowsRegion σ b := by
  classical
  ext v
  unfold reg rowsTest
  rw [Finset.mem_filter, decide_eq_true_iff]
  exact and_iff_right (Finset.mem_univ _)

lemma cut_rowsTest (hh : 0 < h) {b : ℕ} (d : Fin h × Fin w) (a : Fin (patch h w σ).r)
    (hd : patchRow h w a d ≠ 0) : cutE (rowsTest σ b) (Sum.inl d) (Sum.inr a) = true ↔
      (d.1 : ℕ) = 1 ∧ (((d.2 : ℕ) % 2 = b) ↔ ((patchCell h w a).1.1 : ℕ) = 2) := by
  classical
  have h1 := boundary_region σ hh (b := b) d a hd
  rw [mem_boundary ((patch_adj σ).mpr hd)] at h1
  rw [← h1]
  unfold cutE rowsTest
  by_cases h2 : (Sum.inl d : (Fin h × Fin w) ⊕ Fin (patch h w σ).r) ∈ rowsRegion σ b <;>
    by_cases h3 : (Sum.inr a : (Fin h × Fin w) ⊕ Fin (patch h w σ).r) ∈ rowsRegion σ b <;>
      simp [h2, h3]

/-- One at each data qubit of the second row. -/
def secondRowN : (Fin h × Fin w) ⊕ Fin (patch h w σ).r → ℕ :=
  Sum.elim (fun d => if (d.1 : ℕ) = 1 then 1 else 0) fun _ => 0

lemma sum_secondRowN (hh : 1 < h) : ∑ v, secondRowN σ v = w := by
  have h1 := sum_secondRow σ hh
  have h2 : ∀ v, secondRow σ v = (secondRowN σ v : ℝ) := by
    rintro (d | a)
    · change (if (d.1 : ℕ) = 1 then (1 : ℝ) else 0) = ((if (d.1 : ℕ) = 1 then 1 else 0 : ℕ) : ℝ)
      split_ifs <;> norm_num
    · exact Nat.cast_zero.symm
  rw [Finset.sum_congr rfl fun v _ => h2 v, ← Nat.cast_sum] at h1
  exact_mod_cast h1

lemma rowsTest_feasible (hh : 0 < h) (u v : (Fin h × Fin w) ⊕ Fin (patch h w σ).r)
    (huv : (tanner (patch h w σ)).Adj u v) :
    ∑ i : Fin 2, 1 * (cutE (rowsTest σ (i : ℕ)) u v).toNat ≤ secondRowN σ u + secondRowN σ v := by
  have key : ∀ (d : Fin h × Fin w) (a : Fin (patch h w σ).r), patchRow h w a d ≠ 0 →
      ∑ i : Fin 2, 1 * (cutE (rowsTest σ (i : ℕ)) (Sum.inl d) (Sum.inr a)).toNat ≤
        secondRowN σ (Sum.inl d) + secondRowN σ (Sum.inr a) := by
    intro d a hd
    have h0 := cut_rowsTest σ hh (b := 0) d a hd
    have h1 := cut_rowsTest σ hh (b := 1) d a hd
    change _ ≤ (if (d.1 : ℕ) = 1 then 1 else 0) + 0
    rw [Fin.sum_univ_two, one_mul, one_mul]
    change (cutE (rowsTest σ 0) (Sum.inl d) (Sum.inr a)).toNat +
      (cutE (rowsTest σ 1) (Sum.inl d) (Sum.inr a)).toNat ≤ _
    cases h2 : cutE (rowsTest σ 0) (Sum.inl d) (Sum.inr a) <;>
      cases h3 : cutE (rowsTest σ 1) (Sum.inl d) (Sum.inr a)
    · exact Nat.zero_le _
    · rw [if_pos (h1.mp h3).1]
      rfl
    · rw [if_pos (h0.mp h2).1]
      rfl
    · have h4 := h0.mp h2
      have h5 := h1.mp h3
      omega
  rcases u with d | a <;> rcases v with d' | a'
  · exact huv.elim
  · exact key d a' ((patch_adj σ).mp huv)
  · rw [add_comm (secondRowN σ _)]
    refine le_trans (le_of_eq ?_) (key d' a ((patch_adj σ).mp huv.symm))
    exact Finset.sum_congr rfl fun i _ => by rw [cutE_symm]
  · exact huv.elim

/-- **Counted preparation and measurement.**  If every two-qubit operation of an exact circuit is a CNOT gate, a
CZ gate or a projective measurement of a single two-qubit Pauli operator, the depth is at least five, and at
least six if the preparation of the ancilla qubits is counted. -/
theorem patch_depth_le (hh : 3 ≤ h) (hw : 3 ≤ w)
    (c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ)) (Fin (patch h w σ).r → ZMod 2))
    (hex : c.IsExact (patch h w σ)) (hr : c.AllPrims fun p => p.IsTwoQubit → p.IsRankTwo) :
    5 ≤ c.depth ∧ (CountsPreparation c → 6 ≤ c.depth) := by
  classical
  obtain ⟨β, hβ⟩ := exists_K_ne_zero c
  have hG := tanner_ancilla (patch h w σ)
  have h1 : ∀ i : Fin 2, 2 * w - 1 ≤ wsum (crossIn (reg (rowsTest σ (i : ℕ)))) (layerList c.tree β.2.1)
      (cKept (layerList c.tree β.2.1)) := fun i => by
    have h2 := chi_le_kept hG (patch h w σ) (patch_commuting σ) (patch_indep (by omega) (by omega) σ) c
      hex hr β hβ (rowsRegion σ (i : ℕ))
    rw [data_region, chi_rows σ hh (by omega) i.2] at h2
    rwa [reg_rowsTest]
  have h2 := weighted_cut (fun i : Fin 2 => rowsTest σ (i : ℕ)) (fun _ => 1) (secondRowN σ)
    (rowsTest_feasible σ (by omega)) (layerList c.tree β.2.1) (cKept (layerList c.tree β.2.1))
    (fun _ => 2 * w - 1) h1
  rw [Fin.sum_univ_two, sum_secondRowN σ (by omega), one_mul] at h2
  have h3 : c.tree.layers β.2.1 ≤ c.depth := by
    unfold HwCircuit.depth
    exact Finset.le_sup (f := fun β : c.FTraj => c.tree.layers β.2.1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩)
  have h4 : 4 ≤ wsum twoIn (layerList c.tree β.2.1) (cKept (layerList c.tree β.2.1)) := by
    by_contra h5
    have h6 := Nat.mul_le_mul_right w (show wsum twoIn (layerList c.tree β.2.1)
      (cKept (layerList c.tree β.2.1)) ≤ 3 by omega)
    omega
  refine ⟨?_, fun hp => ?_⟩
  · have h5 := kept_le c.tree β.2.1
    omega
  · have h5 := kept_le_prepared hG c.tree β.2.1 hp
    omega

/-- **The minimum depth is six** if every two-qubit operation is a CNOT gate, a CZ gate or a projective
measurement of a single two-qubit Pauli operator and the preparation of the ancilla qubits is counted. -/
theorem patch_depth_six (hh : 3 ≤ h) (hw : 3 ≤ w) :
    IsLeast {t | ∃ c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ))
      (Fin (patch h w σ).r → ZMod 2), c.IsExact (patch h w σ) ∧
        (c.AllPrims fun p => p.IsTwoQubit → p.IsRankTwo) ∧ CountsPreparation c ∧ c.depth = t} 6 := by
  constructor
  · obtain ⟨c, h1, h2, h3, -, -, h4⟩ := patch_circuit (by omega : 1 < h) (by omega : 1 < w) σ
    exact ⟨c, h1, allPrims_mono (fun _ hp => hp.isRankTwo) h2, h3, h4⟩
  · rintro t ⟨c, h1, h2, h3, rfl⟩
    exact (patch_depth_le σ hh hw c h1 h2).2 h3

/-- All four layers of the schedule of the patch have a gate. -/
lemma patchSchedule_full (hh : 1 < h) (hw : 1 < w) : 0 < Fintype.card (Cell h w) ∧
    ∀ t : Fin 4, ∃ j q, patchRow h w j q ≠ 0 ∧ (patchSchedule h w).time j q = t := by
  have h0 : Kept h w 1 1 := Or.inl ⟨one_pos, hh, one_pos, hw⟩
  let a : Fin (Fintype.card (Cell h w)) :=
    (patchCell h w).symm ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), h0⟩
  have ha : (patchCell h w a).1 = (⟨1, by omega⟩, ⟨1, by omega⟩) :=
    congrArg Subtype.val ((patchCell h w).apply_symm_apply _)
  refine ⟨lt_of_le_of_lt (Nat.zero_le _) a.2, fun t => ?_⟩
  have ht := t.2
  have hd : patchRow h w a (⟨(t : ℕ) / 2, by omega⟩, ⟨(t : ℕ) % 2, by omega⟩) ≠ 0 := by
    rw [patchRow_ne_zero, ha]
    dsimp only
    omega
  refine ⟨a, _, hd, Fin.ext ?_⟩
  change (patchTime _ _ : ℕ) = _
  rw [patchTime_val hd, ha]
  dsimp only
  omega

/-- **The minimum depth is five** if the check qubits are supplied in product states at no cost.  It is attained
by a circuit with named operations whose check qubits start in `|0⟩` or in `|+⟩`. -/
theorem patch_depth_five (hh : 3 ≤ h) (hw : 3 ≤ w) :
    IsLeast {t | ∃ c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ))
      (Fin (patch h w σ).r → ZMod 2), c.IsExact (patch h w σ) ∧
        (c.AllPrims fun p => p.IsTwoQubit → p.IsRankTwo) ∧ c.depth = t} 5 ∧
    ∃ c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ)) (Fin (patch h w σ).r → ZMod 2),
      c.IsExact (patch h w σ) ∧ c.AllPrims ProgramGate ∧ StartsInProduct c ∧ c.depth = 5 := by
  have h0 : ∃ c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ))
      (Fin (patch h w σ).r → ZMod 2),
      c.IsExact (patch h w σ) ∧ c.AllPrims ProgramGate ∧ StartsInProduct c ∧ c.depth = 5 := by
    obtain ⟨hr, hT⟩ := patchSchedule_full (h := h) (w := w) (by omega) (by omega)
    have hne : Nonempty (Fin h × Fin w) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    let E := tannerSites (patchKind h w) (patchRow h w) σ
    obtain ⟨h1, h2, h3⟩ := (patchSchedule h w).supplied_counts (patchKind h w) E (codingOf _) σ hr hT
    exact ⟨_, (patchSchedule h w).supplied_exact _ E (codingOf _) σ (patch_commuting σ)
      ((patchSchedule h w).exact_of_balanced _ E (codingOf _) σ (patch_commuting σ) (patch_balanced h w)),
      h1, h2, h3⟩
  refine ⟨⟨?_, ?_⟩, h0⟩
  · obtain ⟨c, h1, h2, -, h3⟩ := h0
    exact ⟨c, h1, allPrims_mono (fun _ hp => hp.isRankTwo) h2, h3⟩
  · rintro t ⟨c, h1, h2, rfl⟩
    exact (patch_depth_le σ hh hw c h1 h2).1

end Patch

end C3
