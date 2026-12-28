import Mathlib
import IntrinsicCost.Circuit.Classical
import IntrinsicCost.Extraction.Projectors

/-!
# From protocols to exact extraction circuits

`emb pos` places a data state on the data sites and `|0⟩` on every ancilla.
`exact_of_proto` turns a protocol that acts on `emb pos` as a scalar multiple of the reported
syndrome projector into a circuit of Definition 2 of the paper with `|0⟩` ancillas, and proves
that it is exact.  The weights of the trajectories are not computed: that they add up to one for
each syndrome with a nonzero projector follows from trace preservation of the circuit.
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}

section FullCfg

omit [Fintype V] [DecidableEq D] in
lemma fullCfg_data (pos : D ↪ V) (x : D → Fin 2) (a : Anc pos → Fin 2) (q : D) :
    fullCfg pos x a (pos q) = x q := by
  have h : ∃ q', pos q' = pos q := ⟨q, rfl⟩
  unfold fullCfg
  rw [dif_pos h, pos.injective h.choose_spec]

omit [Fintype V] [DecidableEq D] in
lemma fullCfg_anc (pos : D ↪ V) (x : D → Fin 2) (a : Anc pos → Fin 2) (w : Anc pos) :
    fullCfg pos x a w.1 = a w := by
  unfold fullCfg
  rw [dif_neg fun ⟨q, hq⟩ => w.2 q hq]

omit [Fintype V] [DecidableEq D] in
lemma fullCfg_inj (pos : D ↪ V) {x x' : D → Fin 2} {a a' : Anc pos → Fin 2} :
    fullCfg pos x a = fullCfg pos x' a' ↔ x = x' ∧ a = a' := by
  constructor
  · intro h
    refine ⟨funext fun q => ?_, funext fun w => ?_⟩
    · have := congrFun h (pos q)
      rwa [fullCfg_data, fullCfg_data] at this
    · have := congrFun h w.1
      rwa [fullCfg_anc, fullCfg_anc] at this
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Fintype V] [DecidableEq D] in
lemma eq_fullCfg_zero_iff (pos : D ↪ V) (X : V → Fin 2) (y : D → Fin 2) :
    X = fullCfg pos y 0 ↔ (∀ q, X (pos q) = y q) ∧ ∀ v, (∀ q, pos q ≠ v) → X v = 0 := by
  constructor
  · rintro rfl
    exact ⟨fun q => fullCfg_data pos y 0 q, fun v hv => fullCfg_anc pos y 0 ⟨v, hv⟩⟩
  · rintro ⟨h1, h2⟩
    funext v
    by_cases hv : ∃ q, pos q = v
    · obtain ⟨q, rfl⟩ := hv
      rw [h1, fullCfg_data]
    · push Not at hv
      rw [h2 v hv]
      exact (fullCfg_anc pos y 0 ⟨v, hv⟩).symm

end FullCfg

/-- Place a data state on the data sites and `|0⟩` on every ancilla. -/
noncomputable def emb (pos : D ↪ V) : Matrix (V → Fin 2) (D → Fin 2) ℂ :=
  detM fun y => fullCfg pos y 0

lemma emb_mul_apply (pos : D ↪ V) {Y : Type*} (N : Matrix (D → Fin 2) Y ℂ)
    (x : D → Fin 2) (a : Anc pos → Fin 2) (y : Y) [Decidable (a = 0)] :
    (emb pos * N) (fullCfg pos x a) y = if a = 0 then N x y else 0 := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · unfold emb detM
    by_cases h : a = 0
    · rw [if_pos h, if_pos (by rw [h]), one_mul]
    · rw [if_neg h, if_neg fun h' => h ((fullCfg_inj pos).mp h').2, zero_mul]
  · intro x' _ hx'
    unfold emb detM
    rw [if_neg fun h' => hx' ((fullCfg_inj pos).mp h').1.symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq D] in
lemma emb_iso (pos : D ↪ V) : (emb pos)ᴴ * emb pos = 1 :=
  detM_conjTranspose_mul fun _ _ h => ((fullCfg_inj pos).mp h).1

/-- **Adaptive circuits that act as syndrome projectors are exact extraction circuits.**  If on
every trajectory of the tree `T` the operator sends data ⊗ `|0…0⟩` to a multiple of
`Π_s ⊗ |0…0⟩`, where `s` is the report, then `T`, with all ancillas starting in `|0⟩`, is an exact
extraction circuit. -/
theorem exact_of_tree (pos : D ↪ V) (C : PauliList D) (hC : C.Commuting) {t : ℕ}
    (T : GTree V (HwLocal G) (Fin C.r → ZMod 2))
    (hT : ∀ β : T.Traj, T.layers β ≤ t ∧
      ∃ z : ℂ, T.op β * emb pos = z • (emb pos * C.proj (T.report β))) :
    ∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C ∧ c.tree = T ∧ c.depth ≤ t ∧
      ∀ w k, c.ancVec w k = QOp.ket0 := by
  classical
  choose z hz0 using fun β => (hT β).2
  have hz : ∀ β, T.op β * emb pos = z β • (emb pos * C.proj (T.report β)) := hz0
  let c : HwCircuit G pos (Fin C.r → ZMod 2) :=
    { ancK := fun _ => 1
      ancVec := fun _ _ => QOp.ket0
      anc_norm := fun _ => by simp [QOp.ket0]
      tree := T }
  -- the trajectory operators
  have hK : ∀ β : c.FTraj, c.K β =
      (if β.2.2 = 0 then z β.2.1 else 0) • C.proj (T.report β.2.1) := by
    intro β
    ext x y
    change ∑ a : Anc pos → Fin 2, T.op β.2.1 (fullCfg pos x β.2.2) (fullCfg pos y a) *
      ∏ w, QOp.ket0 (a w) = _
    rw [Finset.sum_eq_single 0]
    · have h1 : ∏ w : Anc pos, QOp.ket0 ((0 : Anc pos → Fin 2) w) = 1 :=
        Finset.prod_eq_one fun w _ => by simp [QOp.ket0]
      rw [h1, mul_one]
      have h2 : (T.op β.2.1 * emb pos) (fullCfg pos x β.2.2) y =
          T.op β.2.1 (fullCfg pos x β.2.2) (fullCfg pos y 0) := mul_detM_apply _ _ _ _
      rw [← h2, hz, Matrix.smul_apply, emb_mul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      split_ifs <;> simp
    · intro a _ ha
      have h1 : ∃ w, a w ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact ha (funext hcon)
      obtain ⟨w, hw⟩ := h1
      rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp [QOp.ket0, hw]), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- trace preservation on the embedded data
  have hsum : ∑ β : T.Traj, (z β * star (z β)) • C.proj (T.report β) = 1 := by
    have h1 := congrArg (fun M => (emb pos)ᴴ * M * emb pos) (tree_tp T)
    simp only [Matrix.mul_one] at h1
    rw [emb_iso] at h1
    rw [← h1, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    calc (z β * star (z β)) • C.proj (T.report β)
        = (z β • (emb pos * C.proj (T.report β)))ᴴ * (z β • (emb pos * C.proj (T.report β))) := by
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, proj_herm C hC, mul_comm (star (z β))]
          congr 1
          calc C.proj (T.report β) = C.proj (T.report β) * 1 * C.proj (T.report β) := by
                rw [Matrix.mul_one, proj_mul_proj C hC, if_pos rfl]
            _ = _ := by rw [← emb_iso pos]; simp only [Matrix.mul_assoc]
      _ = (T.op β * emb pos)ᴴ * (T.op β * emb pos) := by rw [hz]
      _ = (emb pos)ᴴ * ((T.op β)ᴴ * T.op β) * emb pos := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  -- the weights of each syndrome
  have hweight : ∀ s, (∑ β ∈ Finset.univ.filter (fun β => T.report β = s), z β * star (z β)) •
      C.proj s = C.proj s := by
    intro s
    have h1 := congrArg (fun M => M * C.proj s) hsum
    simp only [Matrix.one_mul, Finset.sum_mul, Matrix.smul_mul, proj_mul_proj C hC] at h1
    conv_rhs => rw [← h1]
    rw [Finset.sum_smul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs with h
    · rw [h]
    · rw [smul_zero]
  refine ⟨c, ?_, rfl, ?_, fun _ _ => rfl⟩
  · intro s ρ
    have h1 : ∀ β ∈ Finset.univ.filter (fun β : c.FTraj => c.report β = s),
        c.K β * ρ * (c.K β)ᴴ =
          (if β.2.2 = 0 then z β.2.1 * star (z β.2.1) else 0) • (C.proj s * ρ * C.proj s) := by
      intro β hβ
      have h2 : T.report β.2.1 = s := (Finset.mem_filter.mp hβ).2
      rw [hK, h2, Matrix.conjTranspose_smul, proj_herm C hC, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      congr 1
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_smul]
    have h3 : ∑ β ∈ Finset.univ.filter (fun β : c.FTraj => c.report β = s),
        (if β.2.2 = 0 then z β.2.1 * star (z β.2.1) else 0) =
          ∑ β ∈ Finset.univ.filter (fun β => T.report β = s), z β * star (z β) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      change ∑ β : ((w : Anc pos) → Fin 1) × T.Traj × (Anc pos → Fin 2),
        (if T.report β.2.1 = s then (if β.2.2 = 0 then z β.2.1 * star (z β.2.1) else 0) else 0) = _
      rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_eq_single 0]
      · simp only [if_true]
      · intro b _ hb
        simp only [if_neg hb, ite_self]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h3]
    calc _ = ((∑ β ∈ Finset.univ.filter (fun β => T.report β = s), z β * star (z β)) • C.proj s) *
          ρ * C.proj s := by rw [Matrix.smul_mul, Matrix.smul_mul]
      _ = _ := by rw [hweight]
  · exact Finset.sup_le fun β _ => (hT β.2.1).1

/-- The form of the circuits constructed in this project: every ancilla starts in `|0⟩`, every
operation is a Clifford unitary (on one qubit or on an edge) or the measurement of a Pauli operator
on one qubit, and there are neither resets nor random choices. -/
def IsBasic {R : Type} {pos : D ↪ V} (c : HwCircuit G pos R) : Prop :=
  (∀ w k, c.ancVec w k = QOp.ket0) ∧ Elementary c.tree

omit [Fintype D] [DecidableEq D] [Fintype V] in
/-- A basic circuit uses the gate set of the published statement of Theorem 7.2 of v2. -/
lemma IsBasic.allPrims {R : Type} {pos : D ↪ V} {c : HwCircuit G pos R} (h : IsBasic c) :
    c.AllPrims CompilerGates :=
  h.2.allPrims

/-- **Protocols that act as syndrome projectors give exact extraction circuits.** -/
theorem exact_of_proto (pos : D ↪ V) (C : PauliList D) (hC : C.Commuting) {t : ℕ}
    (h : Proto G (emb pos) (fun s : Fin C.r → ZMod 2 => emb pos * C.proj s) t) :
    ∃ c : HwCircuit G pos (Fin C.r → ZMod 2),
      c.IsExact C ∧ IsBasic c ∧ c.depth ≤ t := by
  obtain ⟨T, hP, hT⟩ := h
  obtain ⟨c, h1, h2, h3, h4⟩ := exact_of_tree pos C hC T hT
  exact ⟨c, h1, ⟨h4, h2 ▸ hP⟩, h3⟩

end IntrinsicCost
