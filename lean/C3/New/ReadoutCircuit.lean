import C3.New.FinalReadout
import C3.New.NoFeedforward

/-!
# Theorem 38: the upper bound with final readout only, and `Θ(√n)`

* `final_readout`: an exact circuit without classical feedforward on the `m × m` grid whose measurements all take place in the final
  layer.  All ancilla qubits start in `|0⟩`, and all other layers consist of one- and two-qubit unitary gates.
* `theorem_38_family`: for the codes of the family theorem, the minimum depth without classical feedforward over all placements is
  `Θ(√n)` for every `m × m` grid with `N = m² ≥ 2n` sites, also if all measurements must take place in the final layer.
-/

set_option linter.unusedSectionVars false

namespace C3.Fixed

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic IntrinsicCost.Upstream.Lemma33 IntrinsicCost.Upstream.Corollary39

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V} {R : Type}

/-! ### Depth, seeds and final readout -/

lemma tree_layers_le {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} : ∀ (ls : List (GLayer X ok)) (rep : Record ls → R)
    (β : (tree ls rep).Traj), (tree ls rep).layers β ≤ ls.length
  | [], _, _ => le_refl _
  | L :: ls, rep, ⟨o, a, β⟩ => by
    have h := tree_layers_le ls (fun r => rep (o, r)) β
    change (if 0 < L.m then 1 else 0) + (tree ls fun r => rep (o, r)).layers β ≤ _
    rw [List.length_cons]
    split_ifs <;> omega

/-- The depth is at most the number of scheduled layers. -/
lemma FixedCircuit.depth_le (c : FixedCircuit G pos R) {t : ℕ} (h : ∀ i, (c.sched i).length ≤ t) : c.toHw.depth ≤ t := by
  classical
  unfold HwCircuit.depth
  refine Finset.sup_le fun β _ => ?_
  obtain ⟨k, ⟨i, β⟩, b⟩ := β
  exact (tree_layers_le (c.sched i) (c.rep i) β).trans (h i)

/-- A circuit is exact if every trajectory of every seed applies a multiple of the reported projector. -/
theorem FixedCircuit.exact_of (C : PauliList D) (hC : C.Commuting) (c : FixedCircuit G pos (Fin C.r → ZMod 2))
    (h : ∀ i β, ∃ z : ℂ, (c.seed i).K β = z • C.proj ((c.seed i).report β)) : c.toHw.IsExact C := by
  refine exact_of_prop C hC _ fun β => ?_
  obtain ⟨k, ⟨i, β⟩, b⟩ := β
  obtain ⟨z, hz⟩ := h i (k, β, b)
  refine ⟨((Real.sqrt (c.p i) : ℝ) : ℂ) * z, ?_⟩
  have h1 : c.toHw.K (k, ⟨i, β⟩, b) = ((Real.sqrt (c.p i) : ℝ) : ℂ) • (c.seed i).K (k, β, b) := by
    rw [c39_K_eq, c39_K_eq]
    change c39_P pos b * (((Real.sqrt (c.p i) : ℝ) : ℂ) • (tree (c.sched i) (c.rep i)).op β) * _ = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [h1, hz, smul_smul]
  rfl

/-- All measurements take place in the final layer: the layers before it consist of unitary gates without outcomes, and the operations of
the final layer are measurements of Pauli operators on single qubits. -/
def FixedCircuit.FinalReadout (c : FixedCircuit G pos R) : Prop :=
  ∀ i, ∃ (ls : List (GLayer V (HwLocal G))) (M : GLayer V (HwLocal G)), c.sched i = ls ++ [M] ∧ (∀ L ∈ ls, UnitaryLayer L) ∧
    ∀ j, (M.prim j).IsPauliMeas ∧ (M.prim j).sites.card = 1

/-- All ancilla qubits start in `|0⟩`. -/
def FixedCircuit.ZeroStart (c : FixedCircuit G pos R) : Prop := ∀ w k, c.start.ancVec w k = QOp.ket0

/-! ### The first and the last layer -/

/-- Every ancilla qubit in `|0⟩`. -/
noncomputable def zeroS (pos : D ↪ V) : Start pos := ⟨fun _ => 1, fun _ _ => QOp.ket0, fun _ => by simp [QOp.ket0]⟩

lemma fl_ind (v : V) (x : V → Fin 2) (w : V) : fl (ind {v}) x w = if w = v then x w + 1 else x w := by
  unfold fl ind
  by_cases h : w = v
  · simp [h]
  · simp [h]

open Classical in
/-- The amplitudes of the ancilla qubits after the first layer: `|+⟩` on the check qubits `pa j` and `|0⟩` on all others. -/
noncomputable def plusAmp {r : ℕ} (pos : D ↪ V) (pa : Fin r → V) (x : V → Fin 2) : ℂ :=
  if ∀ w : Anc pos, (∀ j, pa j ≠ w.1) → x w.1 = 0 then rh ^ r else 0

/-- Hadamard gates on the check qubits turn `|0⟩` into `|+⟩`. -/
theorem hadamards {r : ℕ} (pos : D ↪ V) (pa : Fin r → V) (hpa : Function.Injective pa) (hne : ∀ j q, pa j ≠ pos q) :
    ∃ H : Op V, Sched G 1 H ∧ ∃ amp : (V → Fin 2) → ℂ, H * emb pos = jj pos amp ∧
      (∀ x x' : V → Fin 2, (∀ w : Anc pos, x w.1 = x' w.1) → amp x = amp x') ∧ ∀ x j, amp (fl (ind {pa j}) x) = amp x := by
  classical
  have htp : ∀ j : Fin r, ∑ _o : Fin 1, (lift1 (pa j) hada)ᴴ * lift1 (pa j) hada = 1 := fun j =>
    sum_kraus_one (by rw [lift1_conjTranspose, lift1_mul, hada_herm, hada_sq, lift1_one])
  have h := Sched.gates (G := G) (fun j : Fin r => ({pa j} : Finset V)) (fun j (_ : Fin 1) => lift1 (pa j) hada) htp
    (fun i j hij => Finset.disjoint_singleton.mpr fun h => hij (hpa h)) (fun j => Or.inl (Finset.card_singleton _))
  refine ⟨_, h, plusAmp pos pa, ?_, ?_, ?_⟩
  · ext x y
    unfold emb
    rw [mul_detM_apply]
    unfold uOp jj plusAmp
    have h0 : ∀ j, fullCfg pos y 0 (pa j) = 0 := fun j => fullCfg_anc pos y 0 ⟨pa j, fun q h => hne j q h.symm⟩
    have h1 : ∀ j, lift1 (pa j) hada (restrictCfg {pa j} x) (restrictCfg {pa j} (fullCfg pos y 0)) = rh := by
      intro j
      change hada (x (pa j)) (fullCfg pos y 0 (pa j)) = rh
      rw [h0 j]
      rcases fin2_cases (x (pa j)) with h2 | h2 <;> rw [h2] <;> simp [hada]
    by_cases h2 : ∀ w, (∀ j, w ∉ ({pa j} : Finset V)) → x w = fullCfg pos y 0 w
    · have h3 : (fun q => x (pos q)) = y := by
        funext q
        rw [h2 (pos q) fun j hj => hne j q (Finset.mem_singleton.mp hj).symm, fullCfg_data]
      have h4 : ∀ w : Anc pos, (∀ j, pa j ≠ w.1) → x w.1 = 0 := by
        intro w hw
        rw [h2 w.1 fun j hj => hw j (Finset.mem_singleton.mp hj).symm, fullCfg_anc]
        rfl
      rw [if_pos h2, if_pos h3, if_pos h4]
      refine (Finset.prod_congr rfl fun j _ => h1 j).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [if_neg h2]
      by_cases h3 : (fun q => x (pos q)) = y
      · rw [if_pos h3, if_neg]
        intro h4
        refine h2 fun w hw => ?_
        by_cases hq : ∃ q, pos q = w
        · obtain ⟨q, rfl⟩ := hq
          rw [fullCfg_data]
          exact congrFun h3 q
        · push Not at hq
          have h5 := fullCfg_anc pos y 0 ⟨w, hq⟩
          exact (h4 ⟨w, hq⟩ fun j hj => hw j (Finset.mem_singleton.mpr hj.symm)).trans h5.symm
      · rw [if_neg h3]
  · intro x x' h
    unfold plusAmp
    refine if_congr ⟨fun h1 w hw => ?_, fun h1 w hw => ?_⟩ rfl rfl
    · rw [← h w]; exact h1 w hw
    · rw [h w]; exact h1 w hw
  · intro x j
    unfold plusAmp
    refine if_congr ⟨fun h1 w hw => ?_, fun h1 w hw => ?_⟩ rfl rfl
    · have h2 := h1 w hw
      rwa [fl_ind, if_neg (hw j).symm] at h2
    · rw [fl_ind, if_neg (hw j).symm]
      exact h1 w hw

/-- The final layer: `X` measurements of the check qubits. -/
noncomputable def readLayer {r : ℕ} (pa : Fin r → V) (hpa : Function.Injective pa) : GLayer V (HwLocal G) where
  m := r
  prim := fun j => measP true {pa j}
  prim_ok := fun _ => Or.inl (Finset.card_singleton _)
  disj := fun _ _ h => Finset.disjoint_singleton.mpr fun h' => h (hpa h')

lemma prod_act {Y : Type} (A : Matrix (V → Fin 2) Y ℂ) : ∀ {r : ℕ} (f : Fin r → Op V) (c : Fin r → ℂ), (∀ j, f j * A = c j • A) →
    (List.ofFn f).prod * A = (∏ j, c j) • A
  | 0, _, _, _ => by simp
  | r + 1, f, c, h => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_assoc, prod_act A (fun j => f j.succ) (fun j => c j.succ) fun j => h j.succ, Matrix.mul_smul,
      h 0, smul_smul, Fin.prod_univ_succ, mul_comm (c 0)]

lemma zs_half (a b : ZMod 2) : (1 / 2 : ℂ) * (1 + zs a * zs b) = if a = b then 1 else 0 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> norm_num [zs]

/-- The final readout of a state in which each check qubit is in `|±⟩` with the sign `t j`. -/
lemma read_act {r : ℕ} (pa : Fin r → V) (hpa : Function.Injective pa) {Y : Type} (A : Matrix (V → Fin 2) Y ℂ) (t : Fin r → ZMod 2)
    (hA : ∀ j x y, A (fl (ind {pa j}) x) y = zs (t j) * A x y) (o : (readLayer (G := G) pa hpa).Out) (a : (readLayer (G := G) pa hpa).KIdx) :
    (readLayer (G := G) pa hpa).op o a * A = (if ∀ j : Fin r, bt (o j) = t j then (1 : ℂ) else 0) • A := by
  have h := prod_act A (fun j : Fin r => embedOp {pa j} ((1 / 2 : ℂ) • (1 + zs (bt (o j)) • pauliOp (allP true {pa j}))))
    (fun j => if bt (o j) = t j then 1 else 0) fun j => by
      ext x y
      rw [act_measX, hA, Matrix.smul_apply, smul_eq_mul, ← zs_half]
      ring
  refine Eq.trans h ?_
  congr 1
  by_cases h1 : ∀ j : Fin r, bt (o j) = t j
  · rw [if_pos h1]
    exact Finset.prod_eq_one fun j _ => if_pos (h1 j)
  · rw [if_neg h1]
    push Not at h1
    obtain ⟨j, hj⟩ := h1
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-! ### The operator of a trajectory -/

/-- **The operator of a trajectory with outcomes `o`** is a multiple of the projector of the syndrome `o + σ`, with the signs `σ` of the
checks. -/
theorem readout_K (C : PauliList D) (hC : C.Commuting) (pa : Fin C.r → V) (hpa : Function.Injective pa) (hne : ∀ j q, pa j ≠ pos q) (U : Op V)
    (hU : ∀ {Y : Type} (A : Matrix (V → Fin 2) Y ℂ) (t : Fin C.r → ZMod 2), (∀ j, pauliOp (push pos (C.bin j)) * A = zs (t j) • A) →
      ∀ x y, (U * A) x y = zs (∑ j, bt (x (pa j)) * t j) * A x y)
    (amp : (V → Fin 2) → ℂ) (h1 : ∀ x x' : V → Fin 2, (∀ w : Anc pos, x w.1 = x' w.1) → amp x = amp x')
    (h2 : ∀ x j, amp (fl (ind {pa j}) x) = amp x) (o : (readLayer (G := G) pa hpa).Out) (a : (readLayer (G := G) pa hpa).KIdx)
    (b : Anc pos → Fin 2) :
    ∃ z : ℂ, ∀ x y, ((readLayer (G := G) pa hpa).op o a * (U * jj pos amp)) (fullCfg pos x b) y =
      z * C.proj (fun j => bt (o j) + C.sign j) x y := by
  let K : Op D := fun x y => ((readLayer (G := G) pa hpa).op o a * (U * jj pos amp)) (fullCfg pos x b) y
  -- the sector of the syndrome `s`
  have key : ∀ s : Fin C.r → ZMod 2, ∀ x y, (K * C.proj s) x y = (if ∀ j : Fin C.r, bt (o j) = s j + C.sign j then (1 : ℂ) else 0) *
      (zs (∑ j, bt (fullCfg pos (0 : D → Fin 2) b (pa j)) * (s j + C.sign j)) * (amp (fullCfg pos (0 : D → Fin 2) b) * C.proj s x y)) := by
    intro s x y
    have hA : ∀ j, pauliOp (push pos (C.bin j)) * (jj pos amp * C.proj s) = zs (s j + C.sign j) • (jj pos amp * C.proj s) := by
      intro j
      have h3 : pauliOp (C.bin j) = zs (C.sign j) • C.check j := by
        change _ = zs (C.sign j) • (zs (C.sign j) • pauliOp (C.bin j))
        rw [smul_smul, zs_mul_self, one_smul]
      rw [pauliOp_push, ← Matrix.mul_assoc, lift_jj pos amp h1, Matrix.mul_assoc, h3, Matrix.smul_mul, check_mul_proj C hC, smul_smul,
        ← zs_add, Matrix.mul_smul, add_comm]
    have hU' := hU _ _ hA
    have hflip : ∀ j x y, (U * (jj pos amp * C.proj s)) (fl (ind {pa j}) x) y = zs (s j + C.sign j) * (U * (jj pos amp * C.proj s)) x y := by
      intro j x y
      rw [hU', hU', jj_mul, jj_mul, h2]
      have h3 : (fun q => fl (ind {pa j}) x (pos q)) = fun q => x (pos q) := funext fun q => by rw [fl_ind, if_neg (hne j q).symm]
      have h4 : ∑ i, bt (fl (ind {pa j}) x (pa i)) * (s i + C.sign i) = (s j + C.sign j) + ∑ i, bt (x (pa i)) * (s i + C.sign i) := by
        have h5 : ∀ i, bt (fl (ind {pa j}) x (pa i)) * (s i + C.sign i) = (if i = j then s i + C.sign i else 0) + bt (x (pa i)) * (s i + C.sign i) := by
          intro i
          rw [fl_ind]
          by_cases h6 : i = j
          · rw [if_pos (congrArg pa h6), if_pos h6, bt_add, bt_one]
            ring
          · rw [if_neg fun h => h6 (hpa h), if_neg h6, zero_add]
        rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]
      rw [h3, h4, zs_add]
      ring
    have h3 := read_act (G := G) pa hpa _ _ hflip o a
    have h4 : (K * C.proj s) x y = ((readLayer (G := G) pa hpa).op o a * (U * (jj pos amp * C.proj s))) (fullCfg pos x b) y := by
      rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc]
      rfl
    have h5 : (fun q => fullCfg pos x b (pos q)) = x := funext fun q => fullCfg_data pos x b q
    have h6 : amp (fullCfg pos x b) = amp (fullCfg pos (0 : D → Fin 2) b) := h1 _ _ fun w => by rw [fullCfg_anc, fullCfg_anc]
    have h7 : ∀ j, fullCfg pos x b (pa j) = fullCfg pos (0 : D → Fin 2) b (pa j) := by
      intro j
      have h8 : ∀ x : D → Fin 2, fullCfg pos x b (pa j) = b ⟨pa j, fun q h => hne j q h.symm⟩ := fun x =>
        fullCfg_anc pos x b ⟨pa j, fun q h => hne j q h.symm⟩
      rw [h8, h8]
    rw [h4, h3, Matrix.smul_apply, smul_eq_mul, hU', jj_mul, h5, h6, Finset.sum_congr rfl fun j _ => by rw [h7 j]]
  refine ⟨zs (∑ j, bt (fullCfg pos (0 : D → Fin 2) b (pa j)) * ((bt (o j) + C.sign j) + C.sign j)) * amp (fullCfg pos (0 : D → Fin 2) b), ?_⟩
  intro x y
  let s₀ : Fin C.r → ZMod 2 := fun j => bt (o j) + C.sign j
  have h3 : K = ∑ s, K * C.proj s := by rw [← Finset.mul_sum, r36_proj_sum, Matrix.mul_one]
  have h4 : K x y = ∑ s, (K * C.proj s) x y := (congrFun (congrFun h3 x) y).trans (Matrix.sum_apply _ _ _ _)
  change K x y = _
  refine h4.trans ((Finset.sum_eq_single s₀ (fun s _ hs => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_)
  · rw [key, if_neg, zero_mul]
    intro h
    refine hs (funext fun j => ?_)
    change s j = bt (o j) + C.sign j
    rw [h j, add_assoc, two_bits, add_zero]
  · rw [key, if_pos fun j => by change _ = bt (o j) + C.sign j + C.sign j; rw [add_assoc, two_bits, add_zero], one_mul, mul_assoc]

end C3.Fixed
