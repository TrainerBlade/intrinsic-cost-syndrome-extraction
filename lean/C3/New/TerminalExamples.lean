import C3.New.CutCount
import C3.New.GateRanks
import C3.New.InterleavedCounts
import C3.New.LayerWeights

/-!
# The assumptions of Lemma 17

Lemma 17 omits the two-qubit operations in the last layer that act on a qubit discarded afterwards.  None of
its three assumptions can be dropped.  Each example is an exact circuit for the single check `Z₁ Z₂` with an
arbitrary sign, together with a region that separates the two data qubits.  The intrinsic cost of the region
is one, and the count without the omitted operations is zero.

* `later_use_needed`: the check qubit is measured in a later layer, so it is not discarded after the last layer
  with a two-qubit operation.
* `ancilla_needed`: the last layer is a parity measurement on two data qubits.
* `named_needed`: a CNOT gate and the readout of its target are fused into one operation of operator Schmidt
  rank two.  `fused_not_controlled` shows where the proof of the lemma fails: no basis of the discarded qubit
  makes the Kraus operators of this operation diagonal.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Circuits with one operation in each layer -/

section One

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {R : Type}

/-- The layer with one operation. -/
def oneLayer (p : QOp V) (hp : HwLocal G p) : GLayer V (HwLocal G) where
  m := 1
  prim := fun _ => p
  prim_ok := fun _ => hp
  disj := fun i j hij => absurd (Subsingleton.elim i j) hij

lemma oneLayer_op (p : QOp V) (hp : HwLocal G p) (o : Fin 1 → Fin p.nOut) (a : Fin 1 → Fin p.nKr) :
    (oneLayer p hp).op o a = embedOp p.sites (p.kraus (o 0) (a 0)) := by
  unfold GLayer.op
  change (List.ofFn fun i : Fin 1 => embedOp p.sites (p.kraus (o i) (a i))).prod = _
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]

/-- One layer with the operation `p`. -/
def oneTree (p : QOp V) (hp : HwLocal G p) (rep : (Fin 1 → Fin p.nOut) → R) : GTree V (HwLocal G) R :=
  GTree.step (oneLayer p hp) fun o => GTree.stop (rep o)

/-- One layer with the operation `p`, followed by the tree `t`. -/
def thenTree (p : QOp V) (hp : HwLocal G p) (t : GTree V (HwLocal G) R) : GTree V (HwLocal G) R :=
  GTree.step (oneLayer p hp) fun _ => t

lemma oneTree_op (p : QOp V) (hp : HwLocal G p) (rep : (Fin 1 → Fin p.nOut) → R)
    (β : (oneTree p hp rep).Traj) : ∃ (o : Fin 1 → Fin p.nOut) (a : Fin 1 → Fin p.nKr),
      (oneTree p hp rep).report β = rep o ∧
        (oneTree p hp rep).op β = embedOp p.sites (p.kraus (o 0) (a 0)) := by
  obtain ⟨o, a, β'⟩ := β
  refine ⟨o, a, rfl, ?_⟩
  change 1 * (oneLayer p hp).op o a = _
  rw [Matrix.one_mul]
  exact oneLayer_op p hp o a

lemma thenTree_op (p : QOp V) (hp : HwLocal G p) (t : GTree V (HwLocal G) R)
    (β : (thenTree p hp t).Traj) : ∃ (o : Fin 1 → Fin p.nOut) (a : Fin 1 → Fin p.nKr) (β' : t.Traj),
      (thenTree p hp t).report β = t.report β' ∧
        (thenTree p hp t).op β = t.op β' * embedOp p.sites (p.kraus (o 0) (a 0)) := by
  obtain ⟨o, a, β'⟩ := β
  refine ⟨o, a, β', rfl, ?_⟩
  change t.op β' * (oneLayer p hp).op o a = _
  rw [← oneLayer_op p hp o a]

omit [Fintype D] [DecidableEq D] in
lemma two_layers_op (p1 p2 : QOp V) (h1 : HwLocal G p1) (h2 : HwLocal G p2)
    (rep : (Fin 1 → Fin p2.nOut) → R) (β : (thenTree p1 h1 (oneTree p2 h2 rep)).Traj) :
    ∃ o1 a1 o2 a2, (thenTree p1 h1 (oneTree p2 h2 rep)).report β = rep o2 ∧
      ∀ A : Matrix (V → Fin 2) (D → Fin 2) ℂ, (thenTree p1 h1 (oneTree p2 h2 rep)).op β * A =
        embedOp p2.sites (p2.kraus (o2 0) a2) * (embedOp p1.sites (p1.kraus o1 a1) * A) := by
  obtain ⟨o1, a1, β1, e1, e2⟩ := thenTree_op p1 h1 _ β
  obtain ⟨o2, a2, e3, e4⟩ := oneTree_op p2 h2 rep β1
  exact ⟨o1 0, a1 0, o2, a2 0, e1.trans e3, fun A => by rw [e2, e4, Matrix.mul_assoc]⟩

omit [Fintype D] [DecidableEq D] in
lemma three_layers_op (p1 p2 p3 : QOp V) (h1 : HwLocal G p1) (h2 : HwLocal G p2) (h3 : HwLocal G p3)
    (rep : (Fin 1 → Fin p3.nOut) → R) (β : (thenTree p1 h1 (thenTree p2 h2 (oneTree p3 h3 rep))).Traj) :
    ∃ o1 a1 o2 a2 o3 a3, (thenTree p1 h1 (thenTree p2 h2 (oneTree p3 h3 rep))).report β = rep o3 ∧
      ∀ A : Matrix (V → Fin 2) (D → Fin 2) ℂ,
        (thenTree p1 h1 (thenTree p2 h2 (oneTree p3 h3 rep))).op β * A =
          embedOp p3.sites (p3.kraus (o3 0) a3) * (embedOp p2.sites (p2.kraus o2 a2) *
            (embedOp p1.sites (p1.kraus o1 a1) * A)) := by
  obtain ⟨o1, a1, β1, e1, e2⟩ := thenTree_op p1 h1 _ β
  obtain ⟨o2, a2, o3, a3, e3, e4⟩ := two_layers_op (D := D) p2 p3 h2 h3 rep β1
  exact ⟨o1 0, a1 0, o2, a2, o3, a3, e1.trans e3, fun A => by rw [e2, Matrix.mul_assoc, e4]⟩

end One

/-! ### The check `Z₁ Z₂` -/

section Parity

variable (σ : Fin 1 → ZMod 2)

/-- The single check `Z₁ Z₂` with the sign `σ`. -/
def zz : PauliList (Fin 2) := cssCode (fun _ : Fin 1 => true) (fun _ _ => 1) σ

lemma zz_commuting : (zz σ).Commuting := by
  intro i j
  refine (symp_css _ _ σ i j).trans ?_
  rw [if_pos rfl]

lemma zz_proj (s : Fin 1 → ZMod 2) (x y : Fin 2 → Fin 2) :
    (zz σ).proj s x y = if x = y ∧ bt (x 0) + bt (x 1) = s 0 + σ 0 then 1 else 0 := by
  have h1 : (zz σ).proj s = (1 / 2 : ℂ) • (1 + zs (s 0) • (zs (σ 0) • pauliOp (tvec true fun _ => 1))) := by
    unfold PauliList.proj
    change (List.ofFn fun j : Fin 1 => (1 / 2 : ℂ) • (1 + (if s j = 1 then (-1 : ℂ) else 1) •
      (zz σ).check j)).prod = _
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rfl
  have h2 : (pauliOp (tvec true fun _ : Fin 2 => 1) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) x y =
      zs (bt (x 0) + bt (x 1)) * (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) x y := by
    have h3 := pauli_z_mul (fun _ : Fin 2 => (1 : ZMod 2)) (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) x y
    rw [Matrix.mul_one] at h3
    rw [h3]
    congr 2
    unfold dt mb
    rw [Fin.sum_univ_two]
    rfl
  rw [h1, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, h2, Matrix.one_apply]
  by_cases h3 : x = y
  · rw [if_pos h3]
    generalize bt (x 0) + bt (x 1) = b
    generalize s 0 = b1
    generalize σ 0 = b2
    simp only [h3, true_and, smul_eq_mul]
    have e : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases b1 with rfl | rfl <;>
      rcases zmod2_cases b2 with rfl | rfl <;> simp [zs, e] <;> norm_num
  · rw [if_neg h3, if_neg fun h4 => h3 h4.1]
    simp

/-- A region with one of the two data qubits has intrinsic cost one. -/
lemma zz_chi : chi (zz σ).space ({0} : Set (Fin 2)) = 1 := by
  have h0 : ∀ j : Fin 1, (zz σ).bin j ≠ 0 := fun j h => by
    have h1 := congrFun h (0, 1)
    change (if (1 : Fin 2) = 1 then (1 : ZMod 2) else 0) = 0 at h1
    exact absurd h1 (by decide)
  have key : ∀ (U : Set (Fin 2)) (q : Fin 2), q ∈ U → IndepOn (zz σ) U ∧
      ∀ j : Fin 1, ActsOn (zz σ) U j := by
    intro U q hq
    have h1 : ∀ j : Fin 1, (zz σ).bin j (q, 1) = 1 := fun j => by
      change (if (1 : Fin 2) = 1 then (1 : ZMod 2) else 0) = 1
      exact if_pos rfl
    refine ⟨fun g hg j _ => ?_, fun j => ⟨q, hq, 1, fun h => one_ne_zero ((h1 j).symm.trans h)⟩⟩
    have h2 := hg q hq 1
    change Fin 1 → ZMod 2 at g
    change Fin 1 at j
    have h3 : ∑ i : Fin 1, g i * (zz σ).bin i (q, 1) = 0 := h2
    rw [Fin.sum_univ_one, h1, mul_one] at h3
    rwa [Subsingleton.elim j 0]
  obtain ⟨h1, h2⟩ := key {0} 0 rfl
  obtain ⟨h3, h4⟩ := key ({0} : Set (Fin 2))ᶜ 1 (by simp)
  rw [(chi_eq_card (zz σ) {0} h1 h3 h0).2]
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim (α := Fin 1) a.1 b.1)⟩, ⟨⟨(0 : Fin 1), h2 _, h4 _⟩⟩⟩

end Parity

/-! ### The graph with one check qubit -/

section Examples

variable (σ : Fin 1 → ZMod 2)

/-- The data qubit `q` and the check qubit of the Tanner graph. -/
abbrev dq (q : Fin 2) : Fin 2 ⊕ Fin 1 := Sum.inl q

/-- The check qubit. -/
abbrev cq : Fin 2 ⊕ Fin 1 := Sum.inr 0

/-- The Tanner graph of the check: a path from the first data qubit over the check qubit to the second. -/
abbrev pathG : SimpleGraph (Fin 2 ⊕ Fin 1) := tanner (zz σ)

/-- The data qubits of the path. -/
abbrev pathPos : Fin 2 ↪ Fin 2 ⊕ Fin 1 := tannerPos (zz σ)

lemma path_adj (q : Fin 2) : (pathG σ).Adj (dq q) cq := ⟨1, by
  change (if (1 : Fin 2) = 1 then (1 : ZMod 2) else 0) ≠ 0
  rw [if_pos rfl]
  exact one_ne_zero⟩

lemma dq_ne_cq (q : Fin 2) : dq q ≠ cq := by simp

/-- The CNOT gate from a data qubit to the check qubit. -/
noncomputable def gateC (q : Fin 2) : QOp (Fin 2 ⊕ Fin 1) := cxOp (dq q) cq

lemma gateC_local (q : Fin 2) : HwLocal (pathG σ) (gateC q) := Or.inr ⟨dq q, cq, path_adj σ q, rfl⟩

/-- The region with the first data qubit and the check qubit. -/
def regionL : Finset (Fin 2 ⊕ Fin 1) := {dq 0, cq}

lemma regionL_data : (dataIn (pathPos σ) regionL : Set (Fin 2)) = {0} := by
  classical
  ext q
  unfold dataIn
  rw [Finset.mem_coe, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  change (Sum.inl q : Fin 2 ⊕ Fin 1) ∈ regionL ↔ q ∈ ({0} : Set (Fin 2))
  unfold regionL
  simp

lemma upd_dq (x : Fin 2 ⊕ Fin 1 → Fin 2) (q a : Fin 2) : Function.update x cq a (dq q) = x (dq q) :=
  Function.update_of_ne (dq_ne_cq q) a x

/-- The operator before the check qubit is read: the check qubit has collected the parity. -/
lemma two_gates (o1 a1 : Fin 1) (o2 a2 : Fin 1) (x : Fin 2 ⊕ Fin 1 → Fin 2) (y : Fin 2 → Fin 2) :
    (embedOp (gateC 1).sites ((gateC 1).kraus o2 a2) *
      (embedOp (gateC 0).sites ((gateC 0).kraus o1 a1) * emb (pathPos σ))) x y =
        if (∀ q, x (dq q) = y q) ∧ bt (x cq) = bt (x (dq 0)) + bt (x (dq 1)) then 1 else 0 := by
  refine (act_cx (dq_ne_cq 1) _ x y).trans ((act_cx (dq_ne_cq 0) _ _ y).trans ?_)
  refine if_congr ((eq_fullCfg_zero_iff _ _ _).trans ?_) rfl rfl
  refine and_congr (forall_congr' fun q => ?_) ?_
  · rw [show pathPos σ q = dq q from rfl, upd_dq, upd_dq]
  · have e2 : (∀ v : Fin 2 ⊕ Fin 1, (∀ q, pathPos σ q ≠ v) → Function.update (Function.update x cq
        (x cq + x (dq 1))) cq (Function.update x cq (x cq + x (dq 1)) cq +
          Function.update x cq (x cq + x (dq 1)) (dq 0)) v = 0) ↔ x cq + x (dq 1) + x (dq 0) = 0 := by
      constructor
      · intro h
        have h1 := h cq (fun q => dq_ne_cq q)
        rwa [Function.update_self, Function.update_self, upd_dq] at h1
      · rintro h (q | j) hv
        · exact absurd rfl (hv q)
        · rw [show (Sum.inr j : Fin 2 ⊕ Fin 1) = cq by rw [Subsingleton.elim j 0], Function.update_self,
            Function.update_self, upd_dq]
          exact h
    refine e2.trans ?_
    generalize x cq = a
    generalize x (dq 1) = b
    generalize x (dq 0) = c
    revert a b c
    decide

/-- The check qubit as an ancilla site. -/
def ancC : Anc (pathPos σ) := ⟨cq, fun q => dq_ne_cq q⟩

/-- The operator of a branch in which the check qubit is read with the outcome `t` and discarded with the
label `z`. -/
lemma read_proj (t : ZMod 2) (z : Anc (pathPos σ) → Fin 2) (x y : Fin 2 → Fin 2) (K : ℂ)
    (hK : K = if bt (fullCfg (pathPos σ) x z cq) = t then
      (if (∀ q, fullCfg (pathPos σ) x z (dq q) = y q) ∧ bt (fullCfg (pathPos σ) x z cq) =
        bt (fullCfg (pathPos σ) x z (dq 0)) + bt (fullCfg (pathPos σ) x z (dq 1)) then 1 else 0) else 0) :
    K = (if bt (z (ancC σ)) = t then 1 else 0) * (zz σ).proj (fun _ => t + σ 0) x y := by
  have e1 : ∀ q, fullCfg (pathPos σ) x z (dq q) = x q := fun q => fullCfg_data (pathPos σ) x z q
  have e2 : fullCfg (pathPos σ) x z cq = z (ancC σ) := fullCfg_anc (pathPos σ) x z (ancC σ)
  have e3 : t + σ 0 + σ 0 = t := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have e4 := zz_proj σ (fun _ => t + σ 0) x y
  rw [e3] at e4
  refine hK.trans (Eq.trans ?_ (congrArg _ e4.symm))
  rw [e1, e1, e2]
  simp only [e1]
  by_cases h1 : bt (z (ancC σ)) = t
  · rw [if_pos h1, if_pos h1, one_mul]
    refine if_congr (and_congr funext_iff.symm ?_) rfl rfl
    rw [h1]
    exact eq_comm
  · rw [if_neg h1, if_neg h1, zero_mul]

/-! ### First example: a later measurement of the check qubit -/

lemma local_cq (p : QOp (Fin 2 ⊕ Fin 1)) (hp : p.sites = {cq}) : HwLocal (pathG σ) p :=
  Or.inl (by rw [hp, Finset.card_singleton])

/-- Two CNOT gates onto the check qubit and then its measurement in the `Z` basis. -/
noncomputable def laterTree : GTree (Fin 2 ⊕ Fin 1) (HwLocal (pathG σ)) (Fin 1 → ZMod 2) :=
  thenTree (gateC 0) (gateC_local σ 0) (thenTree (gateC 1) (gateC_local σ 1)
    (oneTree (measP false {cq}) (local_cq σ _ rfl) fun o _ => ((o 0 : ℕ) : ZMod 2) + σ 0))

/-- The circuit starts with the check qubit in `|0⟩`. -/
noncomputable def laterCircuit : HwCircuit (pathG σ) (pathPos σ) (Fin 1 → ZMod 2) :=
  zeroStart (pathPos σ) (laterTree σ)

theorem laterCircuit_exact : (laterCircuit σ).IsExact (zz σ) := by
  refine exact_of_prop _ (zz_commuting σ) _ fun β => ?_
  obtain ⟨o1, a1, o2, a2, o3, a3, hrep, hop⟩ := three_layers_op (D := Fin 2) _ _ _ _ _ _ _ β.2.1
  refine ⟨if bt (β.2.2 (ancC σ)) = (((o3 0 : Fin 2) : ℕ) : ZMod 2) then 1 else 0,
    Eq.trans ?_ (congrArg (fun s => _ • (zz σ).proj s) hrep.symm)⟩
  ext x y
  refine read_proj σ (((o3 0 : Fin 2) : ℕ) : ZMod 2) β.2.2 x y _ ?_
  refine (zeroStart_K (laterTree σ) β x y).trans ?_
  refine (congrFun (congrFun (hop (emb (pathPos σ))) _) y).trans ?_
  refine (act_measZ {cq} (((o3 0 : Fin 2) : ℕ) : ZMod 2) _ _ y).trans ?_
  rw [dt_ind, Finset.sum_singleton]
  exact if_congr Iff.rfl (two_gates σ _ _ _ _ _ _) rfl

/-! ### Second example: a parity measurement of two data qubits -/

/-- One operation: the measurement of `Z₁ Z₂` on an edge between the two data qubits. -/
noncomputable def directTree : GTree (Fin 2) (HwLocal (⊤ : SimpleGraph (Fin 2))) (Fin 1 → ZMod 2) :=
  oneTree (measP false {0, 1}) (Or.inr ⟨0, 1, by simp, rfl⟩) fun o _ => ((o 0 : ℕ) : ZMod 2) + σ 0

/-- The circuit has two data qubits and no ancilla qubit. -/
noncomputable def directCircuit :
    HwCircuit (⊤ : SimpleGraph (Fin 2)) (Function.Embedding.refl (Fin 2)) (Fin 1 → ZMod 2) :=
  zeroStart _ (directTree σ)

theorem directCircuit_exact : (directCircuit σ).IsExact (zz σ) := by
  refine exact_of_prop _ (zz_commuting σ) _ fun β => ?_
  obtain ⟨o, a, hrep, hop⟩ := oneTree_op _ _ _ β.2.1
  refine ⟨1, Eq.trans ?_ (congrArg (fun s => _ • (zz σ).proj s) hrep.symm)⟩
  ext x y
  have h1 : fullCfg (Function.Embedding.refl (Fin 2)) x β.2.2 = x :=
    funext fun q => fullCfg_data (Function.Embedding.refl (Fin 2)) x β.2.2 q
  have h2 : fullCfg (Function.Embedding.refl (Fin 2)) y 0 = y :=
    funext fun q => fullCfg_data (Function.Embedding.refl (Fin 2)) y 0 q
  refine (zeroStart_K (directTree σ) β x y).trans ?_
  refine (congrFun (congrFun (congrArg (· * emb (Function.Embedding.refl (Fin 2))) hop) _) y).trans ?_
  refine (act_measZ {0, 1} (((o 0 : Fin 2) : ℕ) : ZMod 2) _ _ y).trans ?_
  rw [one_smul]
  refine Eq.trans ?_ (zz_proj σ _ x y).symm
  have e3 : (((o 0 : Fin 2) : ℕ) : ZMod 2) + σ 0 + σ 0 = (((o 0 : Fin 2) : ℕ) : ZMod 2) := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [e3, dt_ind, Finset.sum_pair (by norm_num), h1]
  by_cases h3 : bt (x 0) + bt (x 1) = (((o 0 : Fin 2) : ℕ) : ZMod 2)
  · rw [if_pos h3]
    change (if x = fullCfg (Function.Embedding.refl (Fin 2)) y 0 then (1 : ℂ) else 0) = _
    rw [h2]
    exact if_congr (by simp [h3]) rfl rfl
  · rw [if_neg h3, if_neg fun h4 => h3 h4.2]

/-! ### Third example: a gate fused with the readout of its target -/

/-- The gate from the second data qubit to the check qubit, fused with the readout of the check qubit. -/
noncomputable def fusedGate : QOp (Fin 2 ⊕ Fin 1) :=
  fusedOp (S := {dq 1, cq}) ⟨dq 1, Finset.mem_insert_self _ _⟩
    ⟨cq, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ (by simp)

/-- One CNOT gate and the fused operation. -/
noncomputable def fusedTree : GTree (Fin 2 ⊕ Fin 1) (HwLocal (pathG σ)) (Fin 1 → ZMod 2) :=
  thenTree (gateC 0) (gateC_local σ 0)
    (oneTree fusedGate (Or.inr ⟨dq 1, cq, path_adj σ 1, rfl⟩) fun o _ => ((o 0 : ℕ) : ZMod 2) + σ 0)

/-- The circuit starts with the check qubit in `|0⟩` and has two layers. -/
noncomputable def fusedCircuit : HwCircuit (pathG σ) (pathPos σ) (Fin 1 → ZMod 2) :=
  zeroStart (pathPos σ) (fusedTree σ)

/-- The fused operation is the gate followed by the readout. -/
lemma fused_act {Y : Type*} (t : Fin 2) (A : Matrix (Fin 2 ⊕ Fin 1 → Fin 2) Y ℂ)
    (x : Fin 2 ⊕ Fin 1 → Fin 2) (y : Y) : (embedOp fusedGate.sites (fusedGate.kraus t (0 : Fin 1)) * A) x y =
      if bt (x cq) = ((t : ℕ) : ZMod 2) then (embedOp (gateC 1).sites ((gateC 1).kraus (0 : Fin 1) (0 : Fin 1)) * A) x y
        else 0 := by
  have h1 : embedOp fusedGate.sites (fusedGate.kraus t (0 : Fin 1)) = embedOp {dq 1, cq}
      (readout ⟨cq, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ t) *
        embedOp (gateC 1).sites ((gateC 1).kraus (0 : Fin 1) (0 : Fin 1)) := (embedOp_mul _ _ _).symm
  rw [h1, Matrix.mul_assoc, embedOp_mul_apply, Finset.sum_eq_single (restrictCfg {dq 1, cq} x)]
  · have h2 : overlay {dq 1, cq} x (restrictCfg {dq 1, cq} x) = x := by
      funext v
      unfold overlay restrictCfg
      split_ifs <;> rfl
    rw [h2]
    unfold readout
    rw [Matrix.diagonal_apply_eq]
    have h3 : bt (x cq) = ((t : ℕ) : ZMod 2) ↔ x cq = t := bt_inj
    change (if x cq = t then (1 : ℂ) else 0) * _ = _
    split_ifs with h4 h5 h6
    · rw [one_mul]
    · exact absurd (h3.mpr h4) h5
    · exact absurd (h3.mp h6) h4
    · rw [zero_mul]
  · intro u _ hu
    unfold readout
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hu), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem fusedCircuit_exact : (fusedCircuit σ).IsExact (zz σ) := by
  refine exact_of_prop _ (zz_commuting σ) _ fun β => ?_
  obtain ⟨o1, a1, o2, a2, hrep, hop⟩ := two_layers_op (D := Fin 2) _ _ _ _ _ β.2.1
  refine ⟨if bt (β.2.2 (ancC σ)) = (((o2 0 : Fin 2) : ℕ) : ZMod 2) then 1 else 0,
    Eq.trans ?_ (congrArg (fun s => _ • (zz σ).proj s) hrep.symm)⟩
  ext x y
  refine read_proj σ (((o2 0 : Fin 2) : ℕ) : ZMod 2) β.2.2 x y _ ?_
  refine (zeroStart_K (fusedTree σ) β x y).trans ?_
  refine (congrFun (congrFun (hop (emb (pathPos σ))) _) y).trans ?_
  have ha : a2 = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [ha]
  refine (fused_act (o2 0) _ _ y).trans ?_
  exact if_congr Iff.rfl (two_gates σ _ _ _ _ _ _) rfl

/-! ### Counts without the operations of the last layer -/

section Counts

variable {V D : Type} [DecidableEq V] {pos : D ↪ V} {ok : QOp V → Prop} {R : Type}

open Classical in
/-- Like `remCount`, but the last layer is the last one with a two-qubit operation.  The omitted operations act on
an ancilla qubit that may take part in one-qubit operations afterwards. -/
noncomputable def remLastTwo (pos : D ↪ V) (L : Finset V) : (t : GTree V ok R) → t.Traj → ℕ
  | GTree.stop _, _ => 0
  | GTree.step Lr next, ⟨o, _, β⟩ =>
      (if (next o).layersWith QOp.IsTwoQubit β = 0 then keptCross pos L Lr
        else (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card) + remLastTwo pos L (next o) β
  | GTree.coin _ _ _ next, ⟨i, β⟩ => remLastTwo pos L (next i) β

open Classical in
/-- Like `remCount`, but all two-qubit operations of the last nonempty layer are omitted, also those on two data
qubits. -/
noncomputable def remAnyLast (L : Finset V) : (t : GTree V ok R) → t.Traj → ℕ
  | GTree.stop _, _ => 0
  | GTree.step Lr next, ⟨o, _, β⟩ =>
      (if (next o).layers β = 0 then 0
        else (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card) + remAnyLast L (next o) β
  | GTree.coin _ _ _ next, ⟨i, β⟩ => remAnyLast L (next i) β

variable {G : SimpleGraph V}

lemma remLastTwo_then (L : Finset V) (p : QOp V) (hp : HwLocal G p) (t : GTree V (HwLocal G) R)
    (h : ¬ p.Crosses L) (ht : ∀ β, remLastTwo pos L t β = 0) (β : (thenTree p hp t).Traj) :
    remLastTwo pos L (thenTree p hp t) β = 0 := by
  classical
  obtain ⟨o, a, β'⟩ := β
  have h1 : (if t.layersWith QOp.IsTwoQubit β' = 0 then keptCross pos L (oneLayer p hp)
      else (Finset.univ.filter fun i => ((oneLayer p hp).prim i).Crosses L).card) +
        remLastTwo pos L t β' = 0 := by
    have h2 : (Finset.univ.filter fun i => ((oneLayer p hp).prim i).Crosses L).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ => h
    have h3 : keptCross pos L (oneLayer p hp) = 0 := by
      unfold keptCross
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ h' => h h'.1
    rw [ht β', h2, h3, ite_self]
  exact h1

lemma remLastTwo_last (L : Finset V) (p : QOp V) (hp : HwLocal G p) (t : GTree V (HwLocal G) R)
    (h : OnAncilla pos p) (h0 : ∀ β, t.layersWith QOp.IsTwoQubit β = 0)
    (ht : ∀ β, remLastTwo pos L t β = 0) (β : (thenTree p hp t).Traj) :
    remLastTwo pos L (thenTree p hp t) β = 0 := by
  classical
  obtain ⟨o, a, β'⟩ := β
  have h1 : (if t.layersWith QOp.IsTwoQubit β' = 0 then keptCross pos L (oneLayer p hp)
      else (Finset.univ.filter fun i => ((oneLayer p hp).prim i).Crosses L).card) +
        remLastTwo pos L t β' = 0 := by
    have h3 : keptCross pos L (oneLayer p hp) = 0 := by
      unfold keptCross
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ h' => h'.2 h
    rw [ht β', h3, if_pos (h0 β')]
  exact h1

lemma remLastTwo_one (L : Finset V) (p : QOp V) (hp : HwLocal G p) (rep : (Fin 1 → Fin p.nOut) → R)
    (h : OnAncilla pos p) (β : (oneTree p hp rep).Traj) : remLastTwo pos L (oneTree p hp rep) β = 0 := by
  classical
  obtain ⟨o, a, β'⟩ := β
  have h3 : keptCross pos L (oneLayer p hp) = 0 := by
    unfold keptCross
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun _ _ h' => h'.2 h
  exact h3

lemma remCount_then (L : Finset V) (p : QOp V) (hp : HwLocal G p) (t : GTree V (HwLocal G) R)
    (h : ¬ p.Crosses L) (ht : ∀ β, remCount pos L t β = 0) (β : (thenTree p hp t).Traj) :
    remCount pos L (thenTree p hp t) β = 0 := by
  classical
  obtain ⟨o, a, β'⟩ := β
  have h1 : (if t.layers β' = 0 then keptCross pos L (oneLayer p hp)
      else (Finset.univ.filter fun i => ((oneLayer p hp).prim i).Crosses L).card) +
        remCount pos L t β' = 0 := by
    have h2 : (Finset.univ.filter fun i => ((oneLayer p hp).prim i).Crosses L).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ => h
    have h3 : keptCross pos L (oneLayer p hp) = 0 := by
      unfold keptCross
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ h' => h h'.1
    rw [ht β', h2, h3, ite_self]
  exact h1

lemma remCount_one (L : Finset V) (p : QOp V) (hp : HwLocal G p) (rep : (Fin 1 → Fin p.nOut) → R)
    (h : OnAncilla pos p) (β : (oneTree p hp rep).Traj) : remCount pos L (oneTree p hp rep) β = 0 := by
  classical
  obtain ⟨o, a, β'⟩ := β
  have h3 : keptCross pos L (oneLayer p hp) = 0 := by
    unfold keptCross
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun _ _ h' => h'.2 h
  exact h3

lemma remAnyLast_one (L : Finset V) (p : QOp V) (hp : HwLocal G p) (rep : (Fin 1 → Fin p.nOut) → R)
    (β : (oneTree p hp rep).Traj) : remAnyLast L (oneTree p hp rep) β = 0 := by
  obtain ⟨o, a, β'⟩ := β
  exact rfl

lemma one_allPrims {P : QOp V → Prop} (p : QOp V) (hp : HwLocal G p) (rep : (Fin 1 → Fin p.nOut) → R)
    (h : P p) : (oneTree p hp rep).AllPrims P := ⟨fun _ => h, fun _ => trivial⟩

lemma then_allPrims {P : QOp V → Prop} (p : QOp V) (hp : HwLocal G p) (t : GTree V (HwLocal G) R)
    (h : P p) (ht : t.AllPrims P) : (thenTree p hp t).AllPrims P := ⟨fun _ => h, fun _ => ht⟩

lemma one_layersWith {P : QOp V → Prop} (p : QOp V) (hp : HwLocal G p)
    (rep : (Fin 1 → Fin p.nOut) → R) (h : ¬ P p) (β : (oneTree p hp rep).Traj) :
    (oneTree p hp rep).layersWith P β = 0 := by
  classical
  obtain ⟨o, a, β'⟩ := β
  have h1 : (if ∃ i, P ((oneLayer p hp).prim i) then 1 else 0) + 0 = 0 := by
    rw [if_neg]
    rintro ⟨_, h2⟩
    exact h h2
  exact h1

end Counts

lemma gate0_inside : ¬ (gateC 0).Crosses regionL := by
  rintro ⟨u, -, v, hv, -, h⟩
  exact h hv

lemma on_check {p : QOp (Fin 2 ⊕ Fin 1)} (h : cq ∈ p.sites) : OnAncilla (pathPos σ) p :=
  ⟨cq, h, fun q => dq_ne_cq q⟩

lemma gateC_check (q : Fin 2) : cq ∈ (gateC q).sites :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

lemma gateC_named (q : Fin 2) : (gateC q).IsRankTwo := Or.inl (cxOp_isCNOT (dq_ne_cq q))

lemma meas_not_two : ¬ (measP false ({cq} : Finset (Fin 2 ⊕ Fin 1))).IsTwoQubit := fun h => by
  have h1 : ({cq} : Finset (Fin 2 ⊕ Fin 1)).card = 2 := h
  rw [Finset.card_singleton] at h1
  omega

/-- **The omitted qubit must not be used afterwards.**  In this circuit with named operations the last layer
with a two-qubit operation consists of a CNOT gate onto the check qubit, and the check qubit is measured in the
next layer.  The region with the first data qubit and the check qubit has intrinsic cost one.  Without the CNOT
gate of that layer no operation on the boundary of the region is counted. -/
theorem later_use_needed : (laterCircuit σ).IsExact (zz σ) ∧
    ((laterCircuit σ).AllPrims fun p => p.IsTwoQubit → p.IsRankTwo) ∧
    chi (zz σ).space (dataIn (pathPos σ) regionL : Set (Fin 2)) = 1 ∧
    ∀ β, remLastTwo (pathPos σ) regionL (laterCircuit σ).tree β = 0 :=
  ⟨laterCircuit_exact σ, then_allPrims _ _ _ (fun _ => gateC_named 0) (then_allPrims _ _ _
      (fun _ => gateC_named 1) (one_allPrims _ _ _ fun h => absurd h meas_not_two)),
    by rw [regionL_data]; exact zz_chi σ,
    remLastTwo_then _ _ _ _ gate0_inside (remLastTwo_last _ _ _ _ (on_check σ (gateC_check 1))
      (one_layersWith _ _ _ meas_not_two)
      (remLastTwo_one _ _ _ _ (on_check σ (Finset.mem_singleton_self _))))⟩

/-- **The omitted operation must act on an ancilla qubit.**  In this circuit the only operation is the projective
measurement of `Z₁ Z₂` on two data qubits.  The region with the first data qubit has intrinsic cost one, and
nothing is counted if the operation of the last layer is omitted. -/
theorem ancilla_needed : (directCircuit σ).IsExact (zz σ) ∧
    ((directCircuit σ).AllPrims fun p => p.IsTwoQubit → p.IsRankTwo) ∧
    chi (zz σ).space (dataIn (Function.Embedding.refl (Fin 2)) {0} : Set (Fin 2)) = 1 ∧
    ∀ β, remAnyLast {0} (directCircuit σ).tree β = 0 :=
  ⟨directCircuit_exact σ, one_allPrims _ _ _ fun h => Or.inr (Or.inr ⟨h, measP_isPauliMeas _ _⟩), by
    have h1 : (dataIn (Function.Embedding.refl (Fin 2)) {0} : Set (Fin 2)) = {0} := by
      classical
      ext q
      unfold dataIn
      simp
    rw [h1]
    exact zz_chi σ, remAnyLast_one _ _ _ _⟩

/-- **The named operations cannot be replaced by arbitrary ones of operator Schmidt rank at most two.**  The
circuit consists of a CNOT gate from the first data qubit to the check qubit, and in the next layer a CNOT gate
from the second data qubit fused with the readout of the check qubit.  The check qubit is discarded after the
last layer.  The region with the first data qubit and the check qubit has intrinsic cost one, and the count of
Lemma 17 is zero. -/
theorem named_needed : (fusedCircuit σ).IsExact (zz σ) ∧
    ((fusedCircuit σ).AllPrims fun p => p.IsTwoQubit → RankLE 2 p) ∧
    chi (zz σ).space (dataIn (pathPos σ) regionL : Set (Fin 2)) = 1 ∧
    ∀ β, remCount (pathPos σ) regionL (fusedCircuit σ).tree β = 0 :=
  ⟨fusedCircuit_exact σ, then_allPrims _ _ _ (fun _ => .of_isRankTwo (gateC_named 0))
      (one_allPrims _ _ _ fun _ => fusedOp_rankLE (Finset.card_pair (dq_ne_cq 1)) _),
    by rw [regionL_data]; exact zz_chi σ,
    remCount_then _ _ _ _ gate0_inside (remCount_one _ _ _ _
      (on_check σ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))⟩

/-- Where the proof of Lemma 17 fails: for no orthonormal basis `φ` of the discarded qubit `a` is the Kraus
operator of the fused operation of the form `∑ |φ_j⟩⟨φ_j|_a ⊗ B_j`. -/
theorem fused_not_controlled {X : Type} [DecidableEq X] {S : Finset X} (hS : S.card = 2) {c a : ↥S}
    (hca : c ≠ a) (t : Fin 2) (φ : Fin 2 → Fin 2 → ℂ)
    (hφ : ∀ j k, ∑ x, star (φ j x) * φ k x = if j = k then 1 else 0)
    (B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    fusedK c a t ≠ pairOp a c (fun j => Matrix.vecMulVec (φ j) (star (φ j))) B := by
  intro h
  rw [fusedK_eq hS hca t, pairOp_comm] at h
  let cfg : Fin 2 → Fin 2 → ↥S → Fin 2 := fun p q w => if w = a then p else q
  have ha : ∀ p q, cfg p q a = p := fun p q => if_pos rfl
  have hc : ∀ p q, cfg p q c = q := fun p q => if_neg hca
  have hN : ∀ p p' : Fin 2, (if p = t ∧ p' = t + 1 then (1 : ℂ) else 0) =
      ∑ j, B j 1 1 * (φ j p * star (φ j p')) := by
    intro p p'
    have h1 := congrFun (congrFun h (cfg p 1)) (cfg p' 1)
    simp only [pairOp, ha, hc, Fin.sum_univ_two, Matrix.vecMulVec_apply, Pi.star_apply] at h1
    have h2 : Matrix.single t (t + 0) (1 : ℂ) p p' * Matrix.single (0 : Fin 2) 0 (1 : ℂ) 1 1 +
        Matrix.single t (t + 1) (1 : ℂ) p p' * Matrix.single (1 : Fin 2) 1 (1 : ℂ) 1 1 =
          if p = t ∧ p' = t + 1 then 1 else 0 := by
      rw [Matrix.single_apply, Matrix.single_apply, Matrix.single_apply, Matrix.single_apply]
      simp only [eq_comm (a := t), eq_comm (a := t + 1)]
      simp
    refine h2.symm.trans (h1.trans ?_)
    rw [Fin.sum_univ_two]
    ring
  -- the vectors of the basis are eigenvectors of a nilpotent matrix
  have hE : ∀ k p, (if p = t then φ k (t + 1) else 0) = B k 1 1 * φ k p := by
    intro k p
    have h1 : ∑ p', (if p = t ∧ p' = t + 1 then (1 : ℂ) else 0) * φ k p' =
        if p = t then φ k (t + 1) else 0 := by
      rw [Finset.sum_eq_single (t + 1)]
      · by_cases h2 : p = t <;> simp [h2]
      · intro p' _ h2
        rw [if_neg fun h3 => h2 h3.2, zero_mul]
      · intro h2
        exact absurd (Finset.mem_univ _) h2
    rw [← h1]
    calc _ = ∑ p', ∑ j, B j 1 1 * φ j p * (star (φ j p') * φ k p') := by
          refine Finset.sum_congr rfl fun p' _ => ?_
          rw [hN, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, B j 1 1 * φ j p * ∑ p', star (φ j p') * φ k p' := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = B k 1 1 * φ k p := by
          rw [Finset.sum_eq_single k]
          · rw [hφ, if_pos rfl, mul_one]
          · intro j _ hj
            rw [hφ, if_neg hj, mul_zero]
          · intro h2
            exact absurd (Finset.mem_univ _) h2
  have hne : t + 1 ≠ t := (by decide : ∀ t : Fin 2, t + 1 ≠ t) t
  have h0 : ∀ k, φ k (t + 1) = 0 := by
    intro k
    have h1 := hE k (t + 1)
    have h2 := hE k t
    rw [if_neg hne] at h1
    rw [if_pos rfl] at h2
    rcases mul_eq_zero.mp h1.symm with h3 | h3
    · rw [h2, h3, zero_mul]
    · exact h3
  have hsum : ∀ j k, star (φ j t) * φ k t = if j = k then 1 else 0 := by
    intro j k
    rw [← hφ j k]
    symm
    refine Finset.sum_eq_single t (fun x _ hx => ?_) fun h2 => absurd (Finset.mem_univ _) h2
    have h3 : x = t + 1 := (by decide : ∀ t x : Fin 2, x ≠ t → x = t + 1) t x hx
    rw [h3, h0, h0, mul_zero]
  have h1 := hsum 0 1
  have h2 := hsum 0 0
  have h3 := hsum 1 1
  rw [if_neg (by decide)] at h1
  rw [if_pos rfl] at h2 h3
  rcases mul_eq_zero.mp h1 with h4 | h4
  · rw [h4, zero_mul] at h2
    exact zero_ne_one h2
  · rw [h4, mul_zero] at h3
    exact zero_ne_one h3

end Examples

end C3
