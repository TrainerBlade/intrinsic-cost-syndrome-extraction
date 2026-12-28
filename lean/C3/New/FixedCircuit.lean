import C3.New.LightCone
import C3.New.Relations
import C3.New.Symplectic

/-!
# Exact circuits without classical feedforward and the Pauli operators that commute with all checks

`FixedCircuit` is a circuit that chooses the sites and the operations of all layers in advance.  It may draw one seed before the first
layer, independently of the input, and it reports any function of the seed and of all outcomes.

* `exact_at`: for every seed of positive probability the circuit with this seed is exact.
* `heis_pauli`: the adjoint of an exact extraction with the syndrome forgotten keeps the Pauli operators that commute with all checks
  and maps all others to zero.
* `heis_mul`: the adjoint of a fixed schedule is multiplicative on observables of the data at distance greater than twice the number of
  layers with two-qubit operations.
* `commutant_split`: a Pauli operator on two such sets of data qubits commutes with all checks only if both factors do.
-/

set_option linter.unusedSectionVars false

namespace C3.Fixed

open IntrinsicCutCost Matrix IntrinsicCost IntrinsicCost.Upstream.Corollary39

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V} {R : Type}

/-! ### Data observables on the register -/

/-- The observable `O` of the data qubits as an observable of the register. -/
noncomputable def lift (pos : D ↪ V) (O : Op D) : Op V := ∑ b, (c39_P pos b)ᴴ * O * c39_P pos b

lemma P_mul (b b' : Anc pos → Fin 2) : c39_P pos b * (c39_P pos b')ᴴ = if b = b' then 1 else 0 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (fullCfg pos x b)]
  · simp only [c39_P, Matrix.conjTranspose_apply, if_true, one_mul]
    by_cases h : b = b'
    · subst h
      rw [if_pos rfl, Matrix.one_apply]
      by_cases hx : x = y
      · subst hx
        simp
      · rw [if_neg (fun h' => hx ((fullCfg_inj pos).mp h').1), if_neg hx, star_zero]
    · rw [if_neg h, if_neg (fun h' => h ((fullCfg_inj pos).mp h').2), star_zero]
      rfl
  · intro z _ hz
    simp only [c39_P, if_neg hz, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma lift_mul (A B : Op D) : lift pos (A * B) = lift pos A * lift pos B := by
  unfold lift
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single b]
  · have h1 : c39_P pos b * (c39_P pos b)ᴴ = 1 := (P_mul b b).trans (if_pos rfl)
    calc (c39_P pos b)ᴴ * (A * B) * c39_P pos b = (c39_P pos b)ᴴ * A * (c39_P pos b * (c39_P pos b)ᴴ) * (B * c39_P pos b) := by
          rw [h1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  · intro b' _ hb
    calc _ = (c39_P pos b)ᴴ * A * (c39_P pos b * (c39_P pos b')ᴴ) * (B * c39_P pos b') := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [P_mul, if_neg (Ne.symm hb), Matrix.mul_zero, Matrix.zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma cut_lift (A : Op D) (b : Anc pos → Fin 2) : c39_P pos b * lift pos A * (c39_P pos b)ᴴ = A := by
  unfold lift
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single b]
  · calc _ = (c39_P pos b * (c39_P pos b)ᴴ) * A * (c39_P pos b * (c39_P pos b)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [P_mul, if_pos rfl, Matrix.one_mul, Matrix.mul_one]
  · intro b' _ hb
    calc _ = (c39_P pos b * (c39_P pos b')ᴴ) * A * (c39_P pos b' * (c39_P pos b)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [P_mul, if_neg (Ne.symm hb), Matrix.zero_mul, Matrix.zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma lift_injective : Function.Injective (lift pos : Op D → Op V) := fun A B h => by
  rw [← cut_lift (pos := pos) A 0, h, cut_lift]

lemma lift_apply (O : Op D) (z z' : V → Fin 2) [Decidable (∀ w : Anc pos, z w.1 = z' w.1)] :
    lift pos O z z' = if (∀ w : Anc pos, z w.1 = z' w.1) then O (fun q => z (pos q)) (fun q => z' (pos q)) else 0 := by
  have hz : ∀ v : V → Fin 2, v = fullCfg pos (fun q => v (pos q)) (fun w => v w.1) := fun v => ((c39_fullEquiv pos).apply_symm_apply v).symm
  have h1 : ∀ (v : V → Fin 2) (x : D → Fin 2) (b : Anc pos → Fin 2), v = fullCfg pos x b ↔ x = (fun q => v (pos q)) ∧ b = fun w => v w.1 := by
    intro v x b
    conv_lhs => rw [hz v]
    rw [fullCfg_inj]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  unfold lift
  rw [Matrix.sum_apply, Finset.sum_eq_single fun w : Anc pos => z w.1]
  · rw [Matrix.mul_apply, Finset.sum_eq_single fun q => z' (pos q)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single fun q => z (pos q)]
      · simp only [Matrix.conjTranspose_apply, c39_P]
        rw [if_pos ((h1 z _ _).mpr ⟨rfl, rfl⟩), star_one, one_mul]
        by_cases h : ∀ w : Anc pos, z w.1 = z' w.1
        · rw [if_pos h, if_pos ((h1 z' _ _).mpr ⟨rfl, funext h⟩), mul_one]
        · rw [if_neg h, if_neg (fun h' => h fun w => congrFun ((h1 z' _ _).mp h').2 w), mul_zero]
      · intro x _ hx
        simp only [Matrix.conjTranspose_apply, c39_P]
        rw [if_neg (fun h => hx ((h1 z _ _).mp h).1), star_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro x _ hx
      simp only [c39_P]
      rw [if_neg (fun h => hx ((h1 z' _ _).mp h).1), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro b _ hb
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h2 : ((c39_P pos b)ᴴ * O) z x = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp only [Matrix.conjTranspose_apply, c39_P]
      rw [if_neg (fun h => hb ((h1 z _ _).mp h).2), star_zero, zero_mul]
    rw [h2, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

open Classical in
/-- The factors of a Pauli operator of the data at the sites of the register. -/
noncomputable def siteFactor (pos : D ↪ V) (v : BinVec D) (w : V) : Matrix (Fin 2) (Fin 2) ℂ :=
  if h : ∃ q, pos q = w then pauli1 (v (h.choose, 0)) (v (h.choose, 1)) else 1

lemma siteFactor_data (v : BinVec D) (q : D) : siteFactor pos v (pos q) = pauli1 (v (q, 0)) (v (q, 1)) := by
  have h : ∃ q', pos q' = pos q := ⟨q, rfl⟩
  unfold siteFactor
  rw [dif_pos h, pos.injective h.choose_spec]

lemma siteFactor_anc (v : BinVec D) (w : Anc pos) : siteFactor pos v w.1 = 1 := by
  unfold siteFactor
  rw [dif_neg fun ⟨q, hq⟩ => w.2 q hq]

lemma lift_pauli (v : BinVec D) : lift pos (pauliOp v) = locOp (siteFactor pos v) := by
  classical
  ext z z'
  rw [lift_apply]
  unfold locOp
  have hprod : ∏ w : V, siteFactor pos v w (z w) (z' w) =
      (∏ q : D, pauli1 (v (q, 0)) (v (q, 1)) (z (pos q)) (z' (pos q))) * ∏ w : Anc pos, (1 : Matrix (Fin 2) (Fin 2) ℂ) (z w.1) (z' w.1) := by
    have h1 := Fintype.prod_subtype_mul_prod_subtype (fun w : V => ∀ q, pos q ≠ w) fun w => siteFactor pos v w (z w) (z' w)
    rw [← h1, mul_comm]
    congr 1
    · refine Eq.symm (Fintype.prod_bijective (fun q : D => (⟨pos q, fun h => h q rfl⟩ : {w : V // ¬ ∀ q, pos q ≠ w})) ⟨?_, ?_⟩ _ _ fun q => ?_)
      · exact fun q q' h => pos.injective (congrArg Subtype.val h)
      · rintro ⟨w, hw⟩
        push Not at hw
        obtain ⟨q, rfl⟩ := hw
        exact ⟨q, rfl⟩
      · rw [siteFactor_data]
    · exact Finset.prod_congr rfl fun w _ => by rw [siteFactor_anc]
  rw [hprod]
  by_cases h : ∀ w : Anc pos, z w.1 = z' w.1
  · rw [if_pos h, Finset.prod_eq_one (s := Finset.univ) (f := fun w : Anc pos => (1 : Matrix (Fin 2) (Fin 2) ℂ) (z w.1) (z' w.1))
      fun w _ => by rw [h w, Matrix.one_apply_eq], mul_one]
    rfl
  · rw [if_neg h]
    push Not at h
    obtain ⟨w, hw⟩ := h
    have h5 : (1 : Matrix (Fin 2) (Fin 2) ℂ) (z w.1) (z' w.1) = 0 := Matrix.one_apply_ne hw
    have h6 : ∏ w : Anc pos, (1 : Matrix (Fin 2) (Fin 2) ℂ) (z w.1) (z' w.1) = 0 := Finset.prod_eq_zero (Finset.mem_univ w) h5
    exact ((congrArg _ h6).trans (mul_zero _)).symm

/-- A Pauli operator supported on `U` acts only on the sites of `U`. -/
lemma lift_pauli_on (v : BinVec D) (U : Finset D) (hv : bsupp v ⊆ U) : On (U.map pos) (lift pos (pauliOp v)) := by
  rw [lift_pauli]
  refine locOp_on _ _ fun w hw => ?_
  by_cases h : ∃ q, pos q = w
  · obtain ⟨q, rfl⟩ := h
    rw [siteFactor_data]
    have hq : q ∉ U := fun h => hw (Finset.mem_map_of_mem _ h)
    have h1 : ∀ i, v (q, i) = 0 := by
      intro i
      by_contra hcon
      refine hq (hv ?_)
      unfold bsupp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases fin2_cases i with rfl | rfl
      · exact Or.inl hcon
      · exact Or.inr hcon
    rw [h1, h1, pauli1_zero]
  · push Not at h
    exact siteFactor_anc v ⟨w, h⟩

/-! ### The preparation of the ancilla qubits as a layer -/

/-- The Kraus operators `|φ_k⟩⟨b|` that prepare a one-qubit state. -/
noncomputable def prepK (w : V) (φ : Fin 2 → ℂ) (b : Fin 2) : Matrix (↥({w} : Finset V) → Fin 2) (↥({w} : Finset V) → Fin 2) ℂ :=
  fun x y => φ (x ⟨w, Finset.mem_singleton_self w⟩) * if y ⟨w, Finset.mem_singleton_self w⟩ = b then 1 else 0

omit [Fintype V] in
lemma prepK_tp (w : V) (m : ℕ) (φ : Fin m → Fin 2 → ℂ) (h : ∑ k, ∑ b, ‖φ k b‖ ^ 2 = 1) :
    ∑ b : Fin 2, ∑ k : Fin m, (prepK w (φ k) b)ᴴ * prepK w (φ k) b = 1 := by
  have h1 : ∀ (b : Fin 2) (k : Fin m) (x y : ↥({w} : Finset V) → Fin 2), ((prepK w (φ k) b)ᴴ * prepK w (φ k) b) x y =
      (if x ⟨w, Finset.mem_singleton_self w⟩ = b ∧ y ⟨w, Finset.mem_singleton_self w⟩ = b then 1 else 0) * ((∑ c, ‖φ k c‖ ^ 2 : ℝ) : ℂ) := by
    intro b k x y
    rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (siteEquiv w) _ _ fun u => ?_
    have hu : siteEquiv w u = u ⟨w, Finset.mem_singleton_self w⟩ := rfl
    simp only [Matrix.conjTranspose_apply, prepK]
    rw [hu]
    by_cases hx : x ⟨w, Finset.mem_singleton_self w⟩ = b
    · by_cases hy : y ⟨w, Finset.mem_singleton_self w⟩ = b
      · rw [if_pos hx, if_pos hy, if_pos ⟨hx, hy⟩, mul_one, one_mul, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      · rw [if_neg hy, if_neg (show ¬ (x ⟨w, Finset.mem_singleton_self w⟩ = b ∧ y ⟨w, Finset.mem_singleton_self w⟩ = b) from fun h => hy h.2),
          mul_zero, mul_zero, zero_mul]
    · rw [if_neg hx, if_neg (show ¬ (x ⟨w, Finset.mem_singleton_self w⟩ = b ∧ y ⟨w, Finset.mem_singleton_self w⟩ = b) from fun h => hx h.1),
        mul_zero, star_zero, zero_mul, zero_mul]
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, h1]
  simp only [← Finset.mul_sum]
  rw [← Complex.ofReal_sum, h, Complex.ofReal_one]
  simp only [mul_one]
  rw [Matrix.one_apply, Finset.sum_eq_single (x ⟨w, Finset.mem_singleton_self w⟩)]
  · have h2 : (y ⟨w, Finset.mem_singleton_self w⟩ = x ⟨w, Finset.mem_singleton_self w⟩) ↔ x = y := by
      constructor
      · intro h
        funext s
        have hs : s = ⟨w, Finset.mem_singleton_self w⟩ := Subtype.ext (Finset.mem_singleton.mp s.2)
        rw [hs, h]
      · intro h
        rw [h]
    exact if_congr ⟨fun h => h2.mp h.2, fun h => ⟨rfl, h2.mpr h⟩⟩ rfl rfl
  · intro b _ hb
    exact if_neg fun h => hb h.1.symm
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The layer that prepares the initial states of all ancilla qubits. -/
noncomputable def prep (c : HwCircuit G pos R) : GLayer V (HwLocal G) where
  m := Fintype.card (Anc pos)
  prim := fun i =>
    { sites := {((Fintype.equivFin (Anc pos)).symm i).1}
      nOut := 2
      nKr := c.ancK ((Fintype.equivFin (Anc pos)).symm i)
      kraus := fun b k => prepK _ (c.ancVec ((Fintype.equivFin (Anc pos)).symm i) k) b
      tp := prepK_tp _ _ _ (c.anc_norm _) }
  prim_ok := fun _ => Or.inl (Finset.card_singleton _)
  disj := fun _ _ h => Finset.disjoint_singleton.mpr fun h' => h ((Fintype.equivFin (Anc pos)).symm.injective (Subtype.ext h'))

/-- One branch of the preparation: discard the ancilla qubits in the basis state `b` and prepare the vectors `k`. -/
lemma prep_op (c : HwCircuit G pos R) (b : Anc pos → Fin 2) (k : (w : Anc pos) → Fin (c.ancK w)) :
    (prep c).op (fun i => b ((Fintype.equivFin (Anc pos)).symm i)) (fun i => k ((Fintype.equivFin (Anc pos)).symm i)) =
      c39_J c k * c39_P pos b := by
  classical
  ext z z'
  set e := Fintype.equivFin (Anc pos)
  have h := prod_embedOp_apply (Fintype.card (Anc pos)) (fun i => {(e.symm i).1})
    (fun i => prepK (e.symm i).1 (c.ancVec (e.symm i) (k (e.symm i))) (b (e.symm i)))
    (fun i j h => Finset.disjoint_singleton.mpr fun h' => h (e.symm.injective (Subtype.ext h'))) z z'
  refine (Eq.trans rfl h).trans ?_
  have hz' : z' = fullCfg pos (fun q => z' (pos q)) (fun w => z' w.1) := ((c39_fullEquiv pos).apply_symm_apply z').symm
  have hR : (c39_J c k * c39_P pos b) z z' = c39_J c k z (fun q => z' (pos q)) * if (fun w : Anc pos => z' w.1) = b then 1 else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single fun q => z' (pos q)]
    · congr 1
      unfold c39_P
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [hz'] at h
        exact ((fullCfg_inj pos).mp h).2
      · rw [← h]
        exact hz'
    · intro x _ hx
      unfold c39_P
      rw [if_neg, mul_zero]
      intro h
      rw [hz'] at h
      exact hx ((fullCfg_inj pos).mp h).1.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hR, c39_J_apply]
  have hprod : ∏ i, prepK (e.symm i).1 (c.ancVec (e.symm i) (k (e.symm i))) (b (e.symm i)) (restrictCfg {(e.symm i).1} z)
      (restrictCfg {(e.symm i).1} z') = (∏ w : Anc pos, c.ancVec w (k w) (z w.1)) * ∏ w : Anc pos, if z' w.1 = b w then 1 else 0 := by
    rw [← Finset.prod_mul_distrib]
    exact Equiv.prod_comp e.symm fun w : Anc pos => c.ancVec w (k w) (z w.1) * if z' w.1 = b w then 1 else 0
  rw [hprod]
  have h2 : (∀ w, (∀ i, w ∉ ({(e.symm i).1} : Finset V)) → z w = z' w) ↔ ((c39_fullEquiv pos).symm z).1 = fun q => z' (pos q) := by
    constructor
    · intro h
      funext q
      exact h (pos q) fun i hi => (e.symm i).2 q (Finset.mem_singleton.mp hi)
    · intro h w hw
      have h3 : ∃ q, pos q = w := by
        by_contra hcon
        push Not at hcon
        have h4 := hw (e ⟨w, hcon⟩)
        rw [e.symm_apply_apply] at h4
        exact h4 (Finset.mem_singleton_self w)
      obtain ⟨q, rfl⟩ := h3
      exact congrFun h q
  have h3 : (∏ w : Anc pos, if z' w.1 = b w then (1 : ℂ) else 0) = if (fun w : Anc pos => z' w.1) = b then 1 else 0 := by
    by_cases h : (fun w : Anc pos => z' w.1) = b
    · rw [if_pos h]
      exact Finset.prod_eq_one fun w _ => if_pos (congrFun h w)
    · rw [if_neg h]
      have h4 : ∃ w : Anc pos, z' w.1 ≠ b w := by
        by_contra hcon
        push Not at hcon
        exact h (funext hcon)
      obtain ⟨w, hw⟩ := h4
      exact Finset.prod_eq_zero (Finset.mem_univ w) (if_neg hw)
  rw [h3]
  by_cases h : ((c39_fullEquiv pos).symm z).1 = fun q => z' (pos q)
  · rw [if_pos (h2.mpr h), if_pos h]
    rfl
  · rw [if_neg (fun h' => h (h2.mp h')), if_neg h, zero_mul]

/-- The adjoint of the preparation is the expectation in the initial state of the ancilla qubits. -/
lemma prep_adj (c : HwCircuit G pos R) (M : Op V) :
    adjL (List.ofFn (prep c).prim) M = lift pos (∑ k, (c39_J c k)ᴴ * M * c39_J c k) := by
  set e := Fintype.equivFin (Anc pos)
  rw [← list_adj]
  have h1 : ∀ F : ((i : Fin (prep c).m) → Fin ((prep c).prim i).nOut) → ((i : Fin (prep c).m) → Fin ((prep c).prim i).nKr) → Op V,
      ∑ o, ∑ a, F o a = ∑ b : Anc pos → Fin 2, ∑ k : (w : Anc pos) → Fin (c.ancK w), F (fun i => b (e.symm i)) (fun i => k (e.symm i)) := by
    intro F
    refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ : Anc pos => Fin 2) e).symm _ _ fun o => ?_
    refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun w : Anc pos => Fin (c.ancK w)) e).symm _ _ fun a => ?_
    have ho : (fun i => (Equiv.piCongrLeft' (fun _ : Anc pos => Fin 2) e).symm o (e.symm i)) = o :=
      (Equiv.piCongrLeft' (fun _ : Anc pos => Fin 2) e).apply_symm_apply o
    have ha : (fun i => (Equiv.piCongrLeft' (fun w : Anc pos => Fin (c.ancK w)) e).symm a (e.symm i)) = a :=
      (Equiv.piCongrLeft' (fun w : Anc pos => Fin (c.ancK w)) e).apply_symm_apply a
    exact (congrArg₂ F ho ha).symm
  rw [h1]
  unfold lift
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 := prep_op c b k
  change ((prep c).op _ _)ᴴ * M * (prep c).op _ _ = _
  rw [h2, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-! ### The adjoint channel on the data qubits -/

/-- The adjoint of the channel on the data qubits, with every report forgotten. -/
noncomputable def heis (c : HwCircuit G pos R) (O : Op D) : Op D := ∑ β : c.FTraj, (c.K β)ᴴ * O * c.K β

lemma heis_smul (c : HwCircuit G pos R) (a : ℂ) (O : Op D) : heis c (a • O) = a • heis c O := by
  unfold heis
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The initial states of the ancilla qubits: a product of one-qubit states. -/
structure Start (pos : D ↪ V) where
  /-- Number of terms in the decomposition of each initial state. -/
  ancK : Anc pos → ℕ
  /-- The vectors of the decomposition. -/
  ancVec : (w : Anc pos) → Fin (ancK w) → Fin 2 → ℂ
  /-- Unit trace. -/
  anc_norm : ∀ w, ∑ k, ∑ b, ‖ancVec w k b‖ ^ 2 = 1

/-- The circuit with the tree `T` and these initial states. -/
def Start.run (a : Start pos) (T : GTree V (HwLocal G) R) : HwCircuit G pos R := ⟨a.ancK, a.ancVec, a.anc_norm, T⟩

/-- The adjoint of a fixed schedule on the data qubits, computed on the register. -/
theorem lift_heis (a : Start pos) (ls : List (GLayer V (HwLocal G))) (rep : Record ls → R) (O : Op D) :
    lift pos (heis (a.run (tree ls rep)) O) = back (prep (a.run (tree ls rep)) :: ls) (lift pos O) := by
  set c := a.run (tree ls rep) with hc
  change _ = adjL (List.ofFn (prep c).prim) (back ls (lift pos O))
  rw [prep_adj, ← tree_adj ls rep]
  congr 1
  unfold heis
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ => ?_
  unfold lift
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [c39_K_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rfl

open Classical in
lemma twoLayers_cons {X : Type} [DecidableEq X] {ok : QOp X → Prop} (L : GLayer X ok) (ls : List (GLayer X ok)) :
    twoLayers (L :: ls) = (if ∃ i, (L.prim i).IsTwoQubit then 1 else 0) + twoLayers ls := rfl

lemma prep_two (c : HwCircuit G pos R) (ls : List (GLayer V (HwLocal G))) : twoLayers (prep c :: ls) = twoLayers ls := by
  rw [twoLayers_cons, if_neg, Nat.zero_add]
  rintro ⟨i, hi⟩
  unfold QOp.IsTwoQubit at hi
  have h1 : ((prep c).prim i).sites.card = 1 := Finset.card_singleton _
  omega

/-- **Separated supports.**  The adjoint channel of a fixed schedule is multiplicative on Pauli operators of data qubits at distance greater
than twice the number of layers with two-qubit operations. -/
theorem heis_mul (a : Start pos) (ls : List (GLayer V (HwLocal G))) (rep : Record ls → R) {U W : Finset D} {v w : BinVec D}
    (hv : bsupp v ⊆ U) (hw : bsupp w ⊆ W) (hfar : Far G (2 * twoLayers ls) (U.map pos) (W.map pos)) :
    heis (a.run (tree ls rep)) (pauliOp v * pauliOp w) = heis (a.run (tree ls rep)) (pauliOp v) * heis (a.run (tree ls rep)) (pauliOp w) := by
  refine lift_injective (pos := pos) ?_
  rw [lift_mul, lift_heis, lift_heis, lift_heis, lift_mul]
  refine far_mul _ ?_ (lift_pauli_on v U hv) (lift_pauli_on w W hw)
  rw [prep_two]
  exact hfar

/-! ### Circuits without feedforward -/

/-- A circuit without classical feedforward.  The seed `i` has probability `p i` and is drawn before the first layer, independently of the
input.  The layers `sched i` are fixed in advance, and the report is any function of the seed and of all outcomes. -/
structure FixedCircuit (G : SimpleGraph V) (pos : D ↪ V) (R : Type) where
  /-- The initial states of the ancilla qubits. -/
  start : Start pos
  /-- The number of values of the seed. -/
  n : ℕ
  /-- The distribution of the seed. -/
  p : Fin n → ℝ
  /-- It is a probability distribution. -/
  hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
  /-- The layers for each value of the seed. -/
  sched : Fin n → List (GLayer V (HwLocal G))
  /-- The report. -/
  rep : (i : Fin n) → Record (sched i) → R

/-- The circuit as a circuit of Definition 2. -/
def FixedCircuit.toHw (c : FixedCircuit G pos R) : HwCircuit G pos R :=
  c.start.run (GTree.coin c.n c.p c.hp fun i => tree (c.sched i) (c.rep i))

/-- The circuit with a fixed value of the seed. -/
def FixedCircuit.seed (c : FixedCircuit G pos R) (i : Fin c.n) : HwCircuit G pos R := c.start.run (tree (c.sched i) (c.rep i))

/-- **Fixing the seed.**  Each branch of an exact circuit that reports `s` applies a multiple of `Π_s`, so the circuit with a fixed value of
the seed of positive probability is exact as well. -/
theorem FixedCircuit.exact_at (C : PauliList D) (hC : C.Commuting) (c : FixedCircuit G pos (Fin C.r → ZMod 2)) (hex : c.toHw.IsExact C)
    (i : Fin c.n) (hi : 0 < c.p i) : (c.seed i).IsExact C := by
  refine exact_of_prop C hC _ fun β => ?_
  obtain ⟨z, hz⟩ := Upstream.Theorem35.t35_K_prop C hC c.toHw hex (β.1, ⟨i, β.2.1⟩, β.2.2)
  have h1 : c.toHw.K (β.1, ⟨i, β.2.1⟩, β.2.2) = ((Real.sqrt (c.p i) : ℝ) : ℂ) • (c.seed i).K β := by
    rw [c39_K_eq, c39_K_eq]
    change c39_P pos β.2.2 * (((Real.sqrt (c.p i) : ℝ) : ℂ) • (tree (c.sched i) (c.rep i)).op β.2.1) * _ = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have h2 : ((Real.sqrt (c.p i) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hi)
  refine ⟨((Real.sqrt (c.p i) : ℝ) : ℂ)⁻¹ * z, ?_⟩
  have hz' : c.toHw.K (β.1, ⟨i, β.2.1⟩, β.2.2) = z • C.proj ((c.seed i).report β) := hz
  rw [mul_smul, ← hz', h1, smul_smul, inv_mul_cancel₀ h2, one_smul]

lemma tree_layersWith {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R : Type} :
    ∀ (ls : List (GLayer X ok)) (rep : Record ls → R) (β : (tree ls rep).Traj), (tree ls rep).layersWith QOp.IsTwoQubit β = twoLayers ls
  | [], _, _ => rfl
  | L :: ls, rep, ⟨o, a, β⟩ => by
    rw [twoLayers_cons, ← tree_layersWith ls (fun r => rep (o, r)) β]
    rfl

/-- The number of layers with two-qubit operations for a seed of positive probability is at most `T₂`. -/
theorem FixedCircuit.twoLayers_le (c : FixedCircuit G pos R) (i : Fin c.n) (hi : 0 < c.p i) : twoLayers (c.sched i) ≤ c.toHw.T2 := by
  classical
  have h1 : ∃ β : (c.seed i).FTraj, (c.seed i).K β ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h2 := c39_KK (c.seed i)
    rw [Finset.sum_eq_zero fun β _ => by rw [hcon β, Matrix.mul_zero]] at h2
    exact zero_ne_one h2
  obtain ⟨β, hβ⟩ := h1
  have h2 : c.toHw.K (β.1, ⟨i, β.2.1⟩, β.2.2) = ((Real.sqrt (c.p i) : ℝ) : ℂ) • (c.seed i).K β := by
    rw [c39_K_eq, c39_K_eq]
    change c39_P pos β.2.2 * (((Real.sqrt (c.p i) : ℝ) : ℂ) • (tree (c.sched i) (c.rep i)).op β.2.1) * _ = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have h3 : c.toHw.K (β.1, ⟨i, β.2.1⟩, β.2.2) ≠ 0 := by
    rw [h2]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hi)) hβ
  unfold HwCircuit.T2 HwCircuit.worstLayersWith
  refine le_trans (le_of_eq (tree_layersWith (c.sched i) (c.rep i) β.2.1).symm) ?_
  refine Finset.le_sup (f := fun β : c.toHw.FTraj => c.toHw.tree.layersWith QOp.IsTwoQubit β.2.1) (b := (β.1, ⟨i, β.2.1⟩, β.2.2)) ?_
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, h3⟩

/-- Some value of the seed has positive probability. -/
lemma FixedCircuit.exists_seed (c : FixedCircuit G pos R) : ∃ i, 0 < c.p i := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ i, c.p i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hcon i) (c.hp.1 i)
  rw [c.hp.2] at h1
  exact one_ne_zero h1

/-! ### The adjoint channel of an exact circuit -/

lemma check_anti (C : PauliList D) (v : BinVec D) (j : Fin C.r) (h : symp v (C.bin j) ≠ 0) :
    pauliOp v * C.check j = -(C.check j * pauliOp v) := by
  have h1 : symp v (C.bin j) = 1 := (zmod2_cases _).resolve_left h
  unfold PauliList.check
  rw [Matrix.mul_smul, Matrix.smul_mul, Upstream.Lemma34.l33_pauliOp_anti v _ h1, smul_neg]

lemma check_commute (C : PauliList D) (v : BinVec D) (j : Fin C.r) (h : symp v (C.bin j) = 0) :
    pauliOp v * C.check j = C.check j * pauliOp v := by
  unfold PauliList.check
  rw [Matrix.mul_smul, Matrix.smul_mul, Upstream.Lemma34.l33_pauliOp_comm v _ h]

/-- **The adjoint of the ideal measurement with the syndrome forgotten.** -/
theorem heis_pauli (C : PauliList D) (hC : C.Commuting) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (v : BinVec D)
    [Decidable (∀ j, symp v (C.bin j) = 0)] : heis c (pauliOp v) = if ∀ j, symp v (C.bin j) = 0 then pauliOp v else 0 := by
  classical
  have h1 : heis c (pauliOp v) = ∑ s : Fin C.r → ZMod 2, C.proj s * pauliOp v * C.proj s := by
    unfold heis
    rw [← Finset.sum_fiberwise Finset.univ (fun β => c.report β)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hex s (pauliOp v)]
    refine Finset.sum_congr rfl fun β _ => ?_
    obtain ⟨z, hz⟩ := Upstream.Theorem35.t35_K_prop C hC c hex β
    rw [hz, Matrix.conjTranspose_smul, proj_herm C hC]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm]
  rw [h1]
  by_cases h : ∀ j, symp v (C.bin j) = 0
  · rw [if_pos h]
    have h2 : ∀ s, C.proj s * pauliOp v * C.proj s = pauliOp v * C.proj s := by
      intro s
      have h3 : Commute (pauliOp v) (C.proj s) := by
        unfold PauliList.proj
        refine Commute.list_prod_right _ _ fun x hx => ?_
        rw [List.mem_ofFn] at hx
        obtain ⟨j, rfl⟩ := hx
        exact (((Commute.one_right _).add_right (Commute.smul_right (check_commute C v j (h j)) _)).smul_right _)
      rw [← h3.eq, Matrix.mul_assoc, proj_mul_proj C hC, if_pos rfl]
    rw [Finset.sum_congr rfl fun s _ => h2 s, ← Finset.mul_sum, r36_proj_sum, Matrix.mul_one]
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hj⟩ := h
    refine Finset.sum_eq_zero fun s _ => ?_
    have h2 : C.check j * C.proj s = zs (s j) • C.proj s := check_mul_proj C hC s j
    have h3 : C.proj s * C.check j = zs (s j) • C.proj s := by
      have h4 := congrArg Matrix.conjTranspose h2
      rw [Matrix.conjTranspose_mul, proj_herm C hC, Matrix.conjTranspose_smul, proj_herm C hC] at h4
      have h5 : (C.check j)ᴴ = C.check j := Upstream.Lemma34.l33_check_herm C j
      have h6 : star (zs (s j)) = zs (s j) := by
        unfold zs
        split_ifs <;> simp
      rwa [h5, h6] at h4
    have h4 : C.proj s * pauliOp v * C.proj s = -(C.proj s * pauliOp v * C.proj s) := by
      calc C.proj s * pauliOp v * C.proj s = zs (s j) • (zs (s j) • (C.proj s * pauliOp v * C.proj s)) := by
            rw [smul_smul, zs_mul_self, one_smul]
        _ = zs (s j) • (C.proj s * pauliOp v * (C.check j * C.proj s)) := by rw [h2, Matrix.mul_smul]
        _ = zs (s j) • (C.proj s * (pauliOp v * C.check j) * C.proj s) := by simp only [Matrix.mul_assoc]
        _ = zs (s j) • (-(C.proj s * C.check j * pauliOp v * C.proj s)) := by
            rw [check_anti C v j hj, Matrix.mul_neg, Matrix.neg_mul]
            simp only [Matrix.mul_assoc]
        _ = -(C.proj s * pauliOp v * C.proj s) := by
            rw [h3, Matrix.smul_mul, Matrix.smul_mul, smul_neg, smul_smul, zs_mul_self, one_smul]
    have h5 : (2 : ℂ) • (C.proj s * pauliOp v * C.proj s) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h4]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h5).resolve_left two_ne_zero

/-- **The commutant splits over separated sets.**  If a circuit with a fixed schedule is exact, then a Pauli operator on two sets of data
qubits at distance greater than `2 t` commutes with all checks only if both factors do. -/
theorem commutant_split (C : PauliList D) (hC : C.Commuting) (a : Start pos) (ls : List (GLayer V (HwLocal G)))
    (rep : Record ls → Fin C.r → ZMod 2) (hex : (a.run (tree ls rep)).IsExact C) {U W : Finset D} {v w : BinVec D}
    (hv : bsupp v ⊆ U) (hw : bsupp w ⊆ W) (hfar : Far G (2 * twoLayers ls) (U.map pos) (W.map pos))
    (h : ∀ j, symp (v + w) (C.bin j) = 0) : ∀ j, symp v (C.bin j) = 0 := by
  classical
  by_contra hcon
  obtain ⟨c, hc, h1⟩ := Symplectic.pauli_add v w
  have h2 := heis_pauli C hC _ hex (v + w)
  rw [if_pos h, h1, heis_smul, heis_mul a ls rep hv hw hfar, heis_pauli C hC _ hex v, if_neg hcon, Matrix.zero_mul, smul_zero, ← h1] at h2
  have h3 := Upstream.Lemma34.l33_pauliOp_sq (v + w)
  rw [← h2, Matrix.zero_mul] at h3
  exact zero_ne_one h3

end C3.Fixed
