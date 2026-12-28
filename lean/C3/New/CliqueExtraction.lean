import C3.New.CliqueCircuits
import C3.New.FrameTracking
import C3.New.ResourceState
import C3.New.TannerCode

/-!
# Exact extraction with cliques and a classical register: the partition method

* `CliqueCircuit`: a circuit of the clique model.  The data qubits start and end at their sites, the ancilla qubits start in one-qubit states, the
  register `X` starts in any state, and a measurement of the register gives the reported result.
* `CliqueCircuit.IsExact`: exact syndrome extraction.
* `corrected_growth`: after a Pauli correction that depends on the result, the relative entropy of entanglement across the data qubits of a region
  is at most `depth · |∂_v L|`, for every product state of the data qubits.
* `code_entE`: every state of the code space has `E_R(U : Uᶜ) ≥ S(ω_U)` for a correctable set `U`.
* `clique_partition`: `k ≤ depth · B_v` for every partition of the sites into sets with fewer than `d` data qubits.
-/

set_option linter.unusedSectionVars false

namespace C3.Clique

open IntrinsicCutCost Matrix Finset C3.Sep
open CheckP10 (t35_SR t35_tens t35_rV t35_split t35_restrict_glue t35_rV_glue t35_cfgL t35_cfgLc t35_cfgL_spec t35_cfgLc_spec)
open scoped ComplexOrder Kronecker

/-! ### Products of one-qubit operators -/

section Product

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The tensor product of one-qubit operators. -/
def prodOp (τ : ι → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ := fun x y => ∏ i, τ i (x i) (y i)

lemma prodOp_psd {τ : ι → Matrix (Fin 2) (Fin 2) ℂ} (h : ∀ i, (τ i).PosSemidef) : (prodOp τ).PosSemidef := by
  choose x hx using fun i => psd_sum (h i)
  have h1 : prodOp τ = ∑ κ : ι → Fin 2, ket fun z => ∏ i, x i (κ i) (z i) := by
    ext a b
    rw [Matrix.sum_apply]
    unfold prodOp
    have h2 : ∀ i, τ i (a i) (b i) = ∑ k, x i k (a i) * star (x i k (b i)) := fun i => by
      conv_lhs => rw [hx i]
      rw [Matrix.sum_apply]
      rfl
    rw [prod_congr rfl fun i _ => h2 i, Fintype.prod_sum]
    refine sum_congr rfl fun κ _ => ?_
    rw [ket_apply, star_prod, ← prod_mul_distrib]
  rw [h1]
  exact posSemidef_sum _ fun κ _ => ket_psd _

lemma prodOp_trace (τ : ι → Matrix (Fin 2) (Fin 2) ℂ) : (prodOp τ).trace = ∏ i, (τ i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, prodOp]
  rw [Fintype.prod_sum]

lemma prodOp_density {τ : ι → Matrix (Fin 2) (Fin 2) ℂ} (h : ∀ i, IsDensity (τ i)) : IsDensity (prodOp τ) :=
  ⟨prodOp_psd fun i => (h i).1, by rw [prodOp_trace, prod_congr rfl fun i _ => (h i).2, prod_const_one]⟩

/-- An operator in the coordinates of the cut `U | Uᶜ`. -/
noncomputable def cutState (U : Finset ι) (M : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :
    Matrix ((↥U → Fin 2) × ({i : ι // i ∉ U} → Fin 2)) ((↥U → Fin 2) × ({i : ι // i ∉ U} → Fin 2)) ℂ :=
  M.submatrix (t35_split U).symm (t35_split U).symm

lemma split_symm (U : Finset ι) (a : ↥U → Fin 2) (c : {i : ι // i ∉ U} → Fin 2) : (t35_split U).symm (a, c) = glueCfg U a c := rfl

lemma glue_in (U : Finset ι) (a : ↥U → Fin 2) (c : {i : ι // i ∉ U} → Fin 2) (i : ↥U) : glueCfg U a c i.1 = a i := congrFun (t35_restrict_glue U a c) i

lemma glue_out (U : Finset ι) (a : ↥U → Fin 2) (c : {i : ι // i ∉ U} → Fin 2) (i : {i : ι // i ∉ U}) : glueCfg U a c i.1 = c i :=
  congrFun (t35_rV_glue U a c) i

lemma prod_two_sides (U : Finset ι) (F : ι → ℂ) : ∏ i, F i = (∏ i : ↥U, F i.1) * ∏ i : {i : ι // i ∉ U}, F i.1 := by
  convert (Fintype.prod_subtype_mul_prod_subtype (fun i : ι => i ∈ U) F).symm

lemma prodOp_cut (U : Finset ι) (τ : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    cutState U (prodOp τ) = prodOp (fun i : ↥U => τ i.1) ⊗ₖ prodOp (fun i : {i : ι // i ∉ U} => τ i.1) := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [cutState, Matrix.submatrix_apply, split_symm, kroneckerMap_apply, prodOp]
  rw [prod_two_sides U]
  simp only [glue_in, glue_out]

lemma cutState_mul (U : Finset ι) (M N : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) : cutState U (M * N) = cutState U M * cutState U N :=
  (Matrix.submatrix_mul_equiv M N _ (t35_split U).symm _).symm

lemma cutState_trace (U : Finset ι) (M : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) : (cutState U M).trace = M.trace :=
  (t35_split U).symm.sum_comp fun x => M x x

lemma cutState_density {U : Finset ι} {M : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (h : IsDensity M) : IsDensity (cutState U M) :=
  ⟨h.1.submatrix _, by rw [cutState_trace, h.2]⟩

end Product

/-! ### Circuits -/

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- **A circuit of the clique model** for data qubits at the sites `pos`.  Every site holds one qubit; the ancilla qubits, at the other sites,
start in one-qubit states, and the register `X` starts in the state `reg`.  The layers are maps of the form `CliqueLayer`.  At the end the ancilla
qubits are discarded, and the measurement `read` of the register gives the result. -/
structure CliqueCircuit (G : SimpleGraph V) (pos : D ↪ V) (R : Type) [Fintype R] where
  /-- The basis of the finite-dimensional register for the classical processing. -/
  X : Type
  [fintypeX : Fintype X]
  [deceqX : DecidableEq X]
  /-- The initial states of the ancilla qubits. -/
  anc : Anc pos → Matrix (Fin 2) (Fin 2) ℂ
  anc_density : ∀ w, IsDensity (anc w)
  /-- The initial state of the register. -/
  reg : Matrix X X ℂ
  reg_density : IsDensity reg
  /-- The layers; the first element of the list acts first. -/
  layers : List (CliqueLayer G X)
  /-- The measurement of the register. -/
  read : R → Matrix X X ℂ
  read_psd : ∀ r, (read r).PosSemidef
  read_sum : ∑ r, read r = 1

attribute [instance] CliqueCircuit.fintypeX CliqueCircuit.deceqX

namespace CliqueCircuit

variable {G : SimpleGraph V} {pos : D ↪ V} {R : Type} [Fintype R]

/-- The initial operator on all sites and the register for the data operator `ρ`. -/
def initial (c : CliqueCircuit G pos R) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) : Matrix ((V → Fin 2) × c.X) ((V → Fin 2) × c.X) ℂ :=
  fun p q => ρ (fun d => p.1 (pos d)) (fun d => q.1 (pos d)) * (∏ w : Anc pos, c.anc w (p.1 w.1) (q.1 w.1)) * c.reg p.2 q.2

/-- **The data operator for the result `r`**: the layers act, the ancilla qubits are discarded, and the register is measured with the result `r`. -/
noncomputable def out (c : CliqueCircuit G pos R) (r : R) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun x y => ∑ a : Anc pos → Fin 2, ∑ ξ, ∑ ξ', evolve c.layers (c.initial ρ) (fullCfg pos x a, ξ) (fullCfg pos y a, ξ') * c.read r ξ' ξ

/-- **Exact extraction** of the syndrome of a list of checks: the result `s` occurs with the operation `ρ ↦ Π_s ρ Π_s`. -/
def IsExact (C : PauliList D) (c : CliqueCircuit G pos (Fin C.r → ZMod 2)) : Prop :=
  ∀ (s : Fin C.r → ZMod 2) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ), c.out s ρ = C.proj s * ρ * C.proj s

/-- The depth: the number of layers. -/
def depth (c : CliqueCircuit G pos R) : ℕ := c.layers.length

/-- The state of the data qubits after the Pauli correction `v r` for the result `r`. -/
noncomputable def corrected (c : CliqueCircuit G pos R) (v : R → BinVec D) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  ∑ r, pauliOp (v r) * c.out r ρ * (pauliOp (v r))ᴴ

/-! ### The branches after the readout -/

section Branches

variable (c : CliqueCircuit G pos R)

/-- The one-qubit states at all sites when the data qubits start in the states `τ q`. -/
noncomputable def siteState (τ : D → Matrix (Fin 2) (Fin 2) ℂ) (v : V) : Matrix (Fin 2) (Fin 2) ℂ := by
  classical
  exact if h : ∃ q, pos q = v then τ h.choose else c.anc ⟨v, fun q hq => h ⟨q, hq⟩⟩

lemma siteState_data (τ : D → Matrix (Fin 2) (Fin 2) ℂ) (q : D) : c.siteState τ (pos q) = τ q := by
  have h : ∃ q', pos q' = pos q := ⟨q, rfl⟩
  unfold siteState
  rw [dif_pos h]
  exact congrArg τ (pos.injective h.choose_spec)

lemma siteState_anc (τ : D → Matrix (Fin 2) (Fin 2) ℂ) (w : Anc pos) : c.siteState τ w.1 = c.anc w := by
  have h : ¬ ∃ q', pos q' = w.1 := fun ⟨q, hq⟩ => w.2 q hq
  unfold siteState
  rw [dif_neg h]

lemma siteState_density {τ : D → Matrix (Fin 2) (Fin 2) ℂ} (hτ : ∀ q, IsDensity (τ q)) (v : V) : IsDensity (c.siteState τ v) := by
  unfold siteState
  split_ifs with h
  · exact hτ _
  · exact c.anc_density _

/-- A product state of the data qubits gives a product state of all sites and the register. -/
lemma initial_product (τ : D → Matrix (Fin 2) (Fin 2) ℂ) : c.initial (prodOp τ) = prodOp (c.siteState τ) ⊗ₖ c.reg := by
  ext ⟨y, ξ⟩ ⟨y', ξ'⟩
  rw [kroneckerMap_apply]
  unfold initial prodOp
  rw [Slots.prod_split pos fun v => c.siteState τ v (y v) (y' v)]
  simp only [siteState_data, siteState_anc]

end Branches

end CliqueCircuit

section Readout

variable {X : Type} [Fintype X] [DecidableEq X]

lemma product_cut (L : Finset V) (σ : V → Matrix (Fin 2) (Fin 2) ℂ) (N : Matrix X X ℂ) :
    cutOp L (prodOp σ ⊗ₖ N) = prodOp (fun v : ↥L => σ v.1) ⊗ₖ (prodOp (fun v : {v : V // v ∉ L} => σ v.1) ⊗ₖ N) := by
  ext ⟨a, c, ξ⟩ ⟨b, d, η⟩
  have h1 := congrFun (congrFun (prodOp_cut L σ) (a, c)) (b, d)
  rw [cutState, Matrix.submatrix_apply, split_symm, split_symm, kroneckerMap_apply] at h1
  rw [cutOp, Matrix.submatrix_apply, cutX_symm, cutX_symm, kroneckerMap_apply, kroneckerMap_apply, kroneckerMap_apply, h1, mul_assoc]

/-- The Kraus operator of the readout that projects the ancilla qubits on the basis state `a` and the register on the vector `z`. -/
noncomputable def readOp (pos : D ↪ V) (a : Anc pos → Fin 2) (z : X → ℂ) : Matrix (D → Fin 2) ((V → Fin 2) × X) ℂ :=
  fun x p => if p.1 = fullCfg pos x a then star (z p.2) else 0

lemma readOp_conj (pos : D ↪ V) (a : Anc pos → Fin 2) (z : X → ℂ) (F : Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ) (x y : D → Fin 2) :
    (readOp pos a z * F * (readOp pos a z)ᴴ) x y = ∑ ξ, ∑ ξ', F (fullCfg pos x a, ξ) (fullCfg pos y a, ξ') * (z ξ' * star (z ξ)) := by
  have h1 : ∀ p, (readOp pos a z * F) x p = ∑ ξ, star (z ξ) * F (fullCfg pos x a, ξ) p := by
    intro p
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun ξ _ => ?_
    simp only [readOp, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq', if_pos (mem_univ _)]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp only [h1, Matrix.conjTranspose_apply, readOp]
  rw [sum_comm]
  have h2 : ∀ y' : V → Fin 2, ∀ ξ', (∑ ξ, star (z ξ) * F (fullCfg pos x a, ξ) (y', ξ')) * star (if y' = fullCfg pos y a then star (z ξ') else 0) =
      if y' = fullCfg pos y a then ∑ ξ, F (fullCfg pos x a, ξ) (y', ξ') * (z ξ' * star (z ξ)) else 0 := by
    intro y' ξ'
    split_ifs with h
    · rw [star_star, sum_mul]
      exact sum_congr rfl fun ξ _ => by ring
    · rw [star_zero, mul_zero]
  simp only [h2]
  rw [sum_comm]
  simp only [Finset.sum_ite_eq', if_pos (mem_univ _)]
  exact sum_comm

/-- An operator from the sites and the register to the data qubits, in the coordinates of the cut. -/
noncomputable def mixCut (pos : D ↪ V) (L : Finset V) (T : Matrix (D → Fin 2) ((V → Fin 2) × X) ℂ) :
    Matrix ((↥(dataIn pos L) → Fin 2) × ({q : D // q ∉ dataIn pos L} → Fin 2)) ((↥L → Fin 2) × (({v : V // v ∉ L} → Fin 2) × X)) ℂ :=
  T.submatrix (t35_split (dataIn pos L)).symm (cutX L X).symm

/-- The readout is a tensor product across the cut, because the register lies on one side. -/
lemma readOp_rank (pos : D ↪ V) (L : Finset V) (a : Anc pos → Fin 2) (z : X → ℂ) : SRank 1 (mixCut pos L (readOp pos a z)) := by
  have h1 : mixCut pos L (readOp pos a z) =
      (fun (x : ↥(dataIn pos L) → Fin 2) (y : ↥L → Fin 2) => if y = t35_cfgL pos L x (fun w => a w.1) then (1 : ℂ) else 0) ⊗ₖ
        fun (x : {q : D // q ∉ dataIn pos L} → Fin 2) (y : ({v : V // v ∉ L} → Fin 2) × X) =>
          if y.1 = t35_cfgLc pos L x (fun w => a w.1) then star (z y.2) else 0 := by
    ext ⟨x, x'⟩ ⟨y, y', ξ⟩
    change (if glueCfg L y y' = fullCfg pos (glueCfg (dataIn pos L) x x') a then star (z ξ) else 0) =
      (if y = t35_cfgL pos L x (fun w => a w.1) then (1 : ℂ) else 0) * (if y' = t35_cfgLc pos L x' (fun w => a w.1) then star (z ξ) else 0)
    have h2 := t35_cfgL_spec pos L (glueCfg (dataIn pos L) x x') a
    have h3 := t35_cfgLc_spec pos L (glueCfg (dataIn pos L) x x') a
    rw [t35_restrict_glue] at h2
    rw [t35_rV_glue] at h3
    have h4 : glueCfg L y y' = fullCfg pos (glueCfg (dataIn pos L) x x') a ↔
        y = t35_cfgL pos L x (fun w => a w.1) ∧ y' = t35_cfgLc pos L x' (fun w => a w.1) := by
      rw [← h2, ← h3]
      constructor
      · intro h
        rw [← h, t35_restrict_glue, t35_rV_glue]
        exact ⟨rfl, rfl⟩
      · rintro ⟨h, h'⟩
        rw [h, h']
        exact glue_restrict L _
    by_cases h5 : y = t35_cfgL pos L x (fun w => a w.1)
    · by_cases h6 : y' = t35_cfgLc pos L x' (fun w => a w.1)
      · rw [if_pos (h4.mpr ⟨h5, h6⟩), if_pos h5, if_pos h6, one_mul]
      · rw [if_neg fun h => h6 (h4.mp h).2, if_neg h6, mul_zero]
    · rw [if_neg fun h => h5 (h4.mp h).1, if_neg h5, zero_mul]
  rw [h1]
  exact SRank.product _ _

lemma pauliOp_rank (U : Finset D) (v : BinVec D) : SRank 1 (cutState U (pauliOp v)) := by
  have h1 : pauliOp v = prodOp fun q => pauli1 (v (q, 0)) (v (q, 1)) := rfl
  rw [h1, prodOp_cut]
  exact SRank.product _ _

end Readout

/-! ### Growth in a circuit -/

section CircuitGrowth

variable {G : SimpleGraph V} {pos : D ↪ V} {R : Type} [Fintype R]

lemma pauli_unitary (v : BinVec D) : (pauliOp v)ᴴ * pauliOp v = 1 := by
  rw [IntrinsicCost.Upstream.Lemma33.l33_pauliOp_herm, IntrinsicCost.Upstream.Lemma33.l33_pauliOp_sq]

/-- The trace of all results together. -/
lemma out_trace (c : CliqueCircuit G pos R) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) : ∑ r, (c.out r ρ).trace = (evolve c.layers (c.initial ρ)).trace := by
  set F := evolve c.layers (c.initial ρ) with hF
  have h1 : ∑ r, (c.out r ρ).trace = ∑ x : D → Fin 2, ∑ a : Anc pos → Fin 2, ∑ ξ, ∑ ξ', F (fullCfg pos x a, ξ) (fullCfg pos x a, ξ') * ∑ r, c.read r ξ' ξ := by
    simp only [Matrix.trace, Matrix.diag_apply, CliqueCircuit.out, ← hF, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun ξ _ => ?_
    rw [sum_comm]
  have h2 : ∀ ξ' ξ, ∑ r, c.read r ξ' ξ = (1 : Matrix c.X c.X ℂ) ξ' ξ := by
    intro ξ' ξ
    rw [← c.read_sum, Matrix.sum_apply]
  have h3 : ∀ (y : V → Fin 2) (ξ : c.X), ∑ ξ', F (y, ξ) (y, ξ') * (1 : Matrix c.X c.X ℂ) ξ' ξ = F (y, ξ) (y, ξ) := by
    intro y ξ
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (mem_univ _)]
  rw [h1]
  simp only [h2, h3]
  rw [Matrix.trace, Fintype.sum_prod_type, ← (IntrinsicCost.Upstream.Corollary39.c39_fullEquiv pos).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **The entanglement after a corrected circuit.**  The data qubits start in a product state, the circuit acts, the ancilla qubits are discarded
and a Pauli correction that depends on the result follows.  For every region `L` the relative entropy of entanglement between the data qubits in
`L` and the other data qubits is at most `depth · |∂_v L|`. -/
theorem corrected_growth (c : CliqueCircuit G pos R) (v : R → BinVec D) {τ : D → Matrix (Fin 2) (Fin 2) ℂ} (hτ : ∀ q, IsDensity (τ q)) :
    IsDensity (c.corrected v (prodOp τ)) ∧ ∀ L : Finset V,
      entE (cutState (dataIn pos L) (c.corrected v (prodOp τ))) ≤ ((c.depth * (vertexBoundary G L).card : ℕ) : ℝ) := by
  classical
  obtain ⟨J, _, K, h1, h2, h3⟩ := evolve_kraus c.layers
  choose z hz using fun r => psd_sum (c.read_psd r)
  set σ := prodOp (c.siteState τ) ⊗ₖ c.reg with hσ
  have hσd : IsDensity σ := by
    have h4 := prodOp_density fun v => c.siteState_density hτ v
    exact ⟨h4.1.kronecker c.reg_density.1, by rw [hσ, trace_kronecker, h4.2, c.reg_density.2, mul_one]⟩
  have hout : ∀ r, c.out r (prodOp τ) = ∑ a : Anc pos → Fin 2, ∑ e : c.X, readOp pos a (z r e) * evolve c.layers σ * (readOp pos a (z r e))ᴴ := by
    intro r
    ext x y
    rw [Matrix.sum_apply]
    unfold CliqueCircuit.out
    rw [c.initial_product, ← hσ]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.sum_apply]
    simp only [readOp_conj]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun ξ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun ξ' _ => ?_
    rw [← mul_sum]
    congr 1
    conv_rhs => rw [hz r]
    rw [Matrix.sum_apply]
    rfl
  let T : R × (Anc pos → Fin 2) × c.X × J → Matrix (D → Fin 2) ((V → Fin 2) × c.X) ℂ :=
    fun i => pauliOp (v i.1) * readOp pos i.2.1 (z i.1 i.2.2.1) * K i.2.2.2
  have hT : c.corrected v (prodOp τ) = ∑ i, T i * σ * (T i)ᴴ := by
    unfold CliqueCircuit.corrected
    simp only [Fintype.sum_prod_type, hout, h3, T]
    refine sum_congr rfl fun r _ => ?_
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htr : (c.corrected v (prodOp τ)).trace = 1 := by
    unfold CliqueCircuit.corrected
    have h4 : ∀ r, (pauliOp (v r) * c.out r (prodOp τ) * (pauliOp (v r))ᴴ).trace = (c.out r (prodOp τ)).trace := by
      intro r
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, pauli_unitary, Matrix.one_mul]
    rw [Matrix.trace_sum, sum_congr rfl fun r _ => h4 r, out_trace, c.initial_product, ← hσ, h3, trace_channel h2, hσd.2]
  refine ⟨⟨?_, htr⟩, fun L => ?_⟩
  · rw [hT]
    exact posSemidef_sum _ fun i _ => hσd.1.mul_mul_conjTranspose_same _
  · have h5 : cutState (dataIn pos L) (c.corrected v (prodOp τ)) = ∑ i, mixCut pos L (T i) * cutOp L σ * (mixCut pos L (T i))ᴴ := by
      rw [hT]
      ext p q
      rw [cutState, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
      refine sum_congr rfl fun i _ => ?_
      have h6 : mixCut pos L (T i) * cutOp L σ * (mixCut pos L (T i))ᴴ =
          (T i * σ * (T i)ᴴ).submatrix (t35_split (dataIn pos L)).symm (t35_split (dataIn pos L)).symm := by
        rw [mixCut, cutOp, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      rw [h6, Matrix.submatrix_apply]
    have h7 : ∀ i, SRank (2 ^ (c.depth * (vertexBoundary G L).card)) (mixCut pos L (T i)) := by
      intro i
      have h8 : mixCut pos L (T i) = cutState (dataIn pos L) (pauliOp (v i.1)) * mixCut pos L (readOp pos i.2.1 (z i.1 i.2.2.1)) * cutOp L (K i.2.2.2) := by
        rw [mixCut, cutState, cutOp, mixCut, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      have h9 := ((pauliOp_rank (dataIn pos L) (v i.1)).mul (readOp_rank pos L i.2.1 (z i.1 i.2.2.1))).mul (h1 L i.2.2.2)
      rw [one_mul, one_mul] at h9
      rw [h8]
      exact h9
    have h10 := cutState_trace (dataIn pos L) (c.corrected v (prodOp τ))
    rw [htr, h5, hσ, product_cut] at h10
    rw [h5, hσ, product_cut]
    exact entE_le_exponent h7 (prodOp_psd fun v => (c.siteState_density hτ _).1)
      ((prodOp_psd fun v => (c.siteState_density hτ _).1).kronecker c.reg_density.1) h10

end CircuitGrowth

/-! ### The entanglement of code states -/

section CodeStates

open IntrinsicCost.Upstream.Lemma33

/-- A Hermitian operator with `Q² = N Q` satisfies `Q ≤ N`. -/
lemma le_of_sq {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℂ} (hQ : Qᴴ = Q) {N : ℝ} (hN : 0 < N) (h : Q * Q = (N : ℂ) • Q) :
    ((N : ℂ) • (1 : Matrix n n ℂ) - Q).PosSemidef := by
  have h0 : star (N : ℂ) = N := Complex.conj_ofReal _
  have h1 : (N : ℂ) • (1 : Matrix n n ℂ) - Q = ((N⁻¹ : ℝ) : ℂ) • (((N : ℂ) • (1 : Matrix n n ℂ) - Q)ᴴ * ((N : ℂ) • (1 : Matrix n n ℂ) - Q)) := by
    have h2 : ((N⁻¹ : ℝ) : ℂ) * N = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hN.ne', Complex.ofReal_one]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hQ, h0, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, h, sub_self, sub_zero, smul_sub, smul_smul,
      h2, one_smul, smul_smul, h2, one_smul]
  rw [h1]
  exact (posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hN.le))

/-- The partial trace of the code projector over `U` is at most `2^{|U| + dim S_{Uᶜ} - r}`. -/
lemma proj_partial (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) :
    ((((2 : ℝ) ^ U.card * 2 ^ Module.finrank (ZMod 2) (supportedIn C.space ((U : Set D)ᶜ)) / 2 ^ C.r : ℝ) : ℂ) •
      (1 : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) - trA (cutState U (C.proj 0))).PosSemidef := by
  set a := Module.finrank (ZMod 2) (supportedIn C.space ((U : Set D)ᶜ)) with ha
  set Q := ∑ e ∈ l33_EV C Uᶜ, l33_H C Uᶜ e with hQ
  have h1 := l33_ptrace_proj0 C Uᶜ
  rw [← hQ] at h1
  have h2 := l33_Q_sq C hC Uᶜ
  rw [← hQ, l33_card_EV C hI Uᶜ, coe_compl, ← ha] at h2
  have h3 : Fintype.card {x : D // x ∉ Uᶜ} = U.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext q
    simp
  rw [h3] at h1
  set w : ℝ := ((2 : ℝ) ^ C.r)⁻¹ * 2 ^ U.card with hw
  have hw0 : 0 < w := by positivity
  have h1' : ptrace Uᶜ (C.proj 0) = (w : ℂ) • Q := by
    rw [h1, hw]
    push_cast
    rfl
  have h4 : Qᴴ = Q := by
    have h5 : (ptrace Uᶜ (C.proj 0))ᴴ = ptrace Uᶜ (C.proj 0) := l33_ptrace_herm _ _ (l33_proj0_herm C hC)
    have h6 : star (w : ℂ) = w := Complex.conj_ofReal _
    rw [h1', Matrix.conjTranspose_smul, h6] at h5
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hw0.ne') h5
  have h7 := le_of_sq h4 (N := 2 ^ a) (by positivity) (by rw [h2]; push_cast; rfl)
  have h8 := h7.smul (Complex.zero_le_real.mpr hw0.le)
  let e : ({q : D // q ∉ U} → Fin 2) → (↥(Uᶜ) → Fin 2) := fun b q => b ⟨q.1, mem_compl.mp q.2⟩
  have he : Function.Injective e := by
    intro b b' h
    funext q
    exact congrFun h ⟨q.1, mem_compl.mpr q.2⟩
  have h9 : trA (cutState U (C.proj 0)) = (ptrace Uᶜ (C.proj 0)).submatrix e e := by
    ext b b'
    rw [Matrix.submatrix_apply]
    unfold trA ptrace
    let f : (↥U → Fin 2) ≃ ({x : D // x ∉ Uᶜ} → Fin 2) :=
      { toFun := fun a q => a ⟨q.1, by simpa using q.2⟩
        invFun := fun c q => c ⟨q.1, by simp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv f _ _ fun a => ?_
    have h10 : ∀ b, glueCfg Uᶜ (e b) (f a) = glueCfg U a b := by
      intro b
      funext q
      unfold glueCfg
      by_cases hq : q ∈ U
      · rw [dif_neg (by simpa using hq), dif_pos hq]
        rfl
      · rw [dif_pos (mem_compl.mpr hq), dif_neg hq]
    rw [h10, h10]
    rfl
  have h11 := h8.submatrix e
  convert h11 using 1
  rw [h9, h1']
  ext b b'
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply, he.eq_iff, smul_eq_mul, hw]
  push_cast
  ring

/-- **The relative entropy of entanglement of code states.**  If the erasure of `U` is correctable, every state of the code space satisfies
`E_R(U : Uᶜ) ≥ S(ω_U) = |U| - dim S_U`. -/
theorem code_entE (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) {U : Finset D} (hU : C.Correctable U) {ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ}
    (hρ : C.IsCodeState ρ) :
    ((vnEntropy (ptrace U C.omega) : ℝ) : EReal) ≤ entE (cutState U ρ) ∧
      vnEntropy (ptrace U C.omega) = (U.card : ℝ) - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) := by
  have h0 := l33_entropy_V C hC hI U
  refine ⟨?_, h0⟩
  have hherm : (cutState U (C.proj 0))ᴴ = cutState U (C.proj 0) := by
    have h1 : (C.proj 0)ᴴ = C.proj 0 := l33_proj0_herm C hC
    rw [cutState, Matrix.conjTranspose_submatrix, h1]
  have hidem : cutState U (C.proj 0) * cutState U (C.proj 0) = cutState U (C.proj 0) := by
    rw [← cutState_mul, l33_proj0_sq C hC]
  have hfix : cutState U (C.proj 0) * cutState U ρ = cutState U ρ := by
    rw [← cutState_mul]
    conv_lhs => rw [← hρ.2]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l33_proj0_sq C hC, hρ.2]
  have h1 := le_entE (cutState_density hρ.1) hherm hidem hfix (by positivity) (proj_partial C hC hI U)
  refine le_trans (le_of_eq ?_) h1
  rw [h0]
  congr 1
  have h2 := IntrinsicCost.chi_add_finrank C.space (U : Set D)
  have h3 := ((mutual_information C hC hI U).2.2.2 hU).2.1
  rw [l33_finrank_space C hI] at h2
  have h4 : (C.r : ℝ) = 2 * (U.card : ℝ) - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) +
      Module.finrank (ZMod 2) (supportedIn C.space ((U : Set D)ᶜ)) := by
    have h5 : (C.r : ℤ) = 2 * (U.card : ℤ) - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) +
        Module.finrank (ZMod 2) (supportedIn C.space ((U : Set D)ᶜ)) := by omega
    exact_mod_cast h5
  have hlog : ∀ m : ℕ, Real.logb 2 ((2 : ℝ) ^ m) = m := fun m => by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity), hlog, hlog, hlog, h4]
  ring

end CodeStates

/-! ### The partition method -/

section Partition

open IntrinsicCost.Upstream.Lemma33

variable {G : SimpleGraph V} {pos : D ↪ V}

/-- Pauli corrections that map the eigenspace of every syndrome of a valid list to the code space. -/
lemma exists_correction {C : PauliList D} (hC : C.Commuting) (hV : C.Valid) :
    ∃ v : (Fin C.r → ZMod 2) → BinVec D, ∀ s, C.proj 0 * (pauliOp (v s) * C.proj s) = pauliOp (v s) * C.proj s := by
  classical
  have h1 : ∀ s, ∃ v : BinVec D, C.proj 0 * (pauliOp v * C.proj s) = pauliOp v * C.proj s := by
    intro s
    by_cases hs : C.proj s = 0
    · exact ⟨0, by rw [hs, Matrix.mul_zero, Matrix.mul_zero]⟩
    · obtain ⟨v, hv⟩ := Resource.exists_pauli hC hs hV
      refine ⟨v, ?_⟩
      have h2 : (fun i => s i + symp (C.bin i) v) = 0 := by
        funext i
        rw [hv i, Pi.zero_apply, add_zero]
        exact CharTwo.add_self_eq_zero _
      have h3 : pauliOp v * C.proj s = C.proj 0 * pauliOp v := by
        rw [IntrinsicCost.Upstream.Lemma34.l33_pauliOp_eq, Matrix.smul_mul, Resource.xz_proj, h2, Matrix.mul_smul]
      rw [h3, ← Matrix.mul_assoc, l33_proj0_sq C hC]
  choose v hv using h1
  exact ⟨v, hv⟩

/-- **One region.**  For an exact circuit and a region whose data qubits `Λ` are correctable, the entropy `S(ω_Λ) = |Λ| - dim S_Λ` is at most
`depth · |∂_v L|`. -/
theorem clique_region {C : PauliList D} (hC : C.Commuting) (hV : C.Valid) (c : CliqueCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    (L : Finset V) (hL : C.Correctable (dataIn pos L)) :
    (dataIn pos L).card ≤ Module.finrank (ZMod 2) (supportedIn C.space (dataIn pos L : Set D)) + c.depth * (vertexBoundary G L).card := by
  obtain ⟨A, hA, hI, hS, hP⟩ := Tanner.exists_indep_valid C hC hV
  obtain ⟨v, hv⟩ := exists_correction hC hV
  obtain ⟨h1, h2⟩ := corrected_growth c v (τ := fun _ => ket (Pi.single 0 1)) fun _ => density_single _
  set ρ := c.corrected v (prodOp fun _ => ket (Pi.single 0 1)) with hρ
  have h3 : A.IsCodeState ρ := by
    refine ⟨h1, ?_⟩
    rw [hP, hρ]
    unfold CliqueCircuit.corrected
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [hex s]
    have h4 : ∀ B : Matrix (D → Fin 2) (D → Fin 2) ℂ, pauliOp (v s) * (C.proj s * B * C.proj s) * (pauliOp (v s))ᴴ =
        (pauliOp (v s) * C.proj s) * B * (pauliOp (v s) * C.proj s)ᴴ := by
      intro B
      rw [Matrix.conjTranspose_mul, IntrinsicCost.proj_herm C hC]
      simp only [Matrix.mul_assoc]
    rw [h4]
    have h5 := hv s
    have h6 : (pauliOp (v s) * C.proj s)ᴴ * C.proj 0 = (pauliOp (v s) * C.proj s)ᴴ := by
      have h7 := congrArg conjTranspose h5
      rwa [Matrix.conjTranspose_mul, IntrinsicCost.proj_herm C hC] at h7
    generalize pauliOp (v s) * C.proj s = T at h5 h6
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h5, Matrix.mul_assoc, h6]
  have hL' : A.Correctable (dataIn pos L) := by
    unfold PauliList.Correctable PauliList.IsCodeState at hL ⊢
    rw [hP]
    exact hL
  obtain ⟨h8, h9⟩ := code_entE A hA hI hL' h3
  have h10 := h8.trans (h2 L)
  rw [h9, EReal.coe_le_coe_iff, hS] at h10
  have h11 : ((dataIn pos L).card : ℝ) ≤ Module.finrank (ZMod 2) (supportedIn C.space (dataIn pos L : Set D)) +
      (c.depth * (vertexBoundary G L).card : ℕ) := by linarith
  exact_mod_cast h11

/-- Sets with fewer qubits than the distance are correctable. -/
lemma correctable_of_card {C : PauliList D} (hC : C.Commuting) (hV : C.Valid) {U : Finset D} (hU : (U.card : ℕ∞) < C.distance) : C.Correctable U := by
  obtain ⟨A, hA, hI, hS, hP⟩ := Tanner.exists_indep_valid C hC hV
  have h1 : A.distance = C.distance := by
    unfold PauliList.distance PauliList.IsLogical
    rw [hP]
  have h2 := (mutual_information A hA hI U).2.1 (h1 ▸ hU)
  unfold PauliList.Correctable PauliList.IsCodeState at h2 ⊢
  rwa [hP] at h2

/-- A partition of the sites partitions the data qubits. -/
lemma sum_dataIn (pos : D ↪ V) {ι : Type} [Fintype ι] {Γ : ι → Finset V} (hd : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j)) (hcov : ∀ v, ∃ i, v ∈ Γ i) :
    ∑ i, (dataIn pos (Γ i)).card = Fintype.card D := by
  classical
  rw [← card_biUnion, ← card_univ]
  · congr 1
    ext q
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    obtain ⟨i, hi⟩ := hcov (pos q)
    exact ⟨i, (CheckP10.t35_mem_dataIn pos _ q).mpr hi⟩
  · intro i _ j _ h
    rw [Function.onFun, disjoint_left]
    intro q h1 h2
    exact disjoint_left.mp (hd i j h) ((CheckP10.t35_mem_dataIn pos _ q).mp h1) ((CheckP10.t35_mem_dataIn pos _ q).mp h2)

/-- The dimension count for a partition into correctable sets: a bound on every entropy `|Λ_i| - dim S_{Λ_i}` gives a bound on `k`. -/
lemma partition_count (C : PauliList D) {ι : Type} [Fintype ι] {Γ : ι → Finset V} (hd : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j))
    (hcov : ∀ v, ∃ i, v ∈ Γ i) {t : ℕ} {b : ι → ℕ}
    (h : ∀ i, (dataIn pos (Γ i)).card ≤ Module.finrank (ZMod 2) (supportedIn C.space (dataIn pos (Γ i) : Set D)) + t * b i) :
    C.k ≤ t * ∑ i, b i := by
  classical
  have h1 := sum_dataIn pos hd hcov
  have h2 := IntrinsicCost.sum_finrank_supportedIn_le C.space univ (fun i => (dataIn pos (Γ i) : Set D)) fun i _ j _ hij => by
    rw [disjoint_coe, disjoint_left]
    intro q h3 h4
    exact disjoint_left.mp (hd i j hij) ((CheckP10.t35_mem_dataIn pos _ q).mp h3) ((CheckP10.t35_mem_dataIn pos _ q).mp h4)
  have h3 : Module.finrank (ZMod 2) (supportedIn C.space (⋃ i ∈ univ, (dataIn pos (Γ i) : Set D))) ≤ Module.finrank (ZMod 2) C.space :=
    Submodule.finrank_mono inf_le_left
  have h4 := sum_le_sum fun i (_ : i ∈ univ) => h i
  rw [h1, sum_add_distrib, ← mul_sum] at h4
  unfold PauliList.k
  omega

/-- **The partition method**, `k ≤ depth(C) B_v`.  Let an exact circuit of the clique model extract the syndrome of an `[[n,k,d]]` stabilizer code,
given by a list of commuting signed Pauli operators, and let the sites be partitioned into sets `Γ_i` with fewer than `d` data qubits each.  Then
`k ≤ depth(C) ∑_i |∂_v Γ_i|`. -/
theorem clique_partition {C : PauliList D} (hC : C.Commuting) (hV : C.Valid) (c : CliqueCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    {ι : Type} [Fintype ι] {Γ : ι → Finset V} (hd : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j)) (hcov : ∀ v, ∃ i, v ∈ Γ i)
    (hΓ : ∀ i, ((dataIn pos (Γ i)).card : ℕ∞) < C.distance) : C.k ≤ c.depth * ∑ i, (vertexBoundary G (Γ i)).card :=
  partition_count C hd hcov fun i => clique_region hC hV c hex (Γ i) (correctable_of_card hC hV (hΓ i))

/-- **Eq. (bfs-partition-consequence)** and the stronger bound without the factor three; and the case of an empty boundary: then an exact circuit
exists only for `k = 0`. -/
theorem clique_partition_depth {C : PauliList D} (hC : C.Commuting) (hV : C.Valid) (c : CliqueCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    {ι : Type} [Fintype ι] {Γ : ι → Finset V} (hd : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j)) (hcov : ∀ v, ∃ i, v ∈ Γ i)
    (hΓ : ∀ i, ((dataIn pos (Γ i)).card : ℕ∞) < C.distance) :
    (0 < ∑ i, (vertexBoundary G (Γ i)).card →
      (C.k : ℝ) / (3 * (∑ i, (vertexBoundary G (Γ i)).card : ℕ)) ≤ (C.k : ℝ) / (∑ i, (vertexBoundary G (Γ i)).card : ℕ) ∧
        (C.k : ℝ) / (∑ i, (vertexBoundary G (Γ i)).card : ℕ) ≤ c.depth) ∧
      (∑ i, (vertexBoundary G (Γ i)).card = 0 → C.k = 0) := by
  have h1 := clique_partition hC hV c hex hd hcov hΓ
  generalize ∑ i, (vertexBoundary G (Γ i)).card = B at h1 ⊢
  refine ⟨fun hB => ⟨?_, ?_⟩, fun hB => ?_⟩
  · have hB' : (0 : ℝ) < B := by exact_mod_cast hB
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hB' (by linarith)
  · rw [div_le_iff₀ (by exact_mod_cast hB)]
    exact_mod_cast h1
  · rw [hB, mul_zero] at h1
    omega

end Partition

end C3.Clique
