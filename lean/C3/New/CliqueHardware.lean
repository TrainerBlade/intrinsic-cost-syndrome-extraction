import C3.New.CliqueExtraction
import C3.New.RankBounds
import C3.New.SignedLists

/-!
# The partition method for the hardware model

In the model of the paper with two-qubit operations every clique with vertices on both sides of a cut is an edge.

* `two_matching_le`: twice the largest number of disjoint boundary edges is at most `|∂_v L|`.
* `hardware_growth`: the bound for the relative entropy of entanglement after a corrected circuit, with the number of two-qubit layers.
* `hardware_partition`: `2k ≤ T₂(C) B_v ≤ depth(C) B_v`.
-/

set_option linter.unusedSectionVars false

namespace C3.Clique

open IntrinsicCutCost Matrix Finset C3.Sep
open CheckP10 (t35_SR t35_tens t35_rV t35_split t35_restrict_glue t35_rV_glue)
open scoped ComplexOrder Kronecker

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V}

lemma cutState_rank (U : Finset D) {m : ℕ} {M : Matrix (D → Fin 2) (D → Fin 2) ℂ} (h : t35_SR U m M) : SRank m (cutState U M) := by
  obtain ⟨P, Q, rfl⟩ := h
  refine ⟨P, Q, ?_⟩
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [cutState, Matrix.submatrix_apply, split_symm, kroneckerMap_apply, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [t35_tens, t35_restrict_glue, t35_restrict_glue, t35_rV_glue, t35_rV_glue]

/-- Disjoint boundary edges have different endpoints, and all of them lie in the vertex boundary. -/
theorem two_matching_le (G : SimpleGraph V) (L : Finset V) : 2 * bdryMatching G L ≤ (vertexBoundary G L).card := by
  classical
  have key : ∀ M ∈ (edgeBoundary G L).powerset.filter IsMatching, 2 * M.card ≤ (vertexBoundary G L).card := by
    intro M hM
    rw [mem_filter, mem_powerset] at hM
    obtain ⟨hM, hmat⟩ := hM
    have h1 : ∀ e : ↥M, ∃ u v, e.1 = s(u, v) ∧ u ∈ L ∧ v ∉ L ∧ G.Adj u v := by
      intro e
      have h2 := hM e.2
      unfold edgeBoundary at h2
      rw [mem_filter] at h2
      obtain ⟨-, h3, u, v, h4, h5, h6⟩ := h2
      refine ⟨u, v, h4, h5, h6, ?_⟩
      rw [h4] at h3
      exact h3
    choose u v h2 h3 h4 h5 using h1
    have hu : Function.Injective u := by
      intro e f h
      by_contra h6
      exact hmat e.1 e.2 f.1 f.2 (fun h7 => h6 (Subtype.ext h7)) (u e) (by rw [h2 e]; exact Sym2.mem_mk_left _ _)
        (by rw [h2 f, h]; exact Sym2.mem_mk_left _ _)
    have hv : Function.Injective v := by
      intro e f h
      by_contra h6
      exact hmat e.1 e.2 f.1 f.2 (fun h7 => h6 (Subtype.ext h7)) (v e) (by rw [h2 e]; exact Sym2.mem_mk_right _ _)
        (by rw [h2 f, h]; exact Sym2.mem_mk_right _ _)
    have h6 : Disjoint (univ.image u) (univ.image v) := by
      rw [disjoint_left]
      intro w h7 h8
      obtain ⟨e, -, rfl⟩ := mem_image.mp h7
      obtain ⟨f, -, h9⟩ := mem_image.mp h8
      exact h4 f (h9 ▸ h3 e)
    calc 2 * M.card = (univ.image u).card + (univ.image v).card := by
          rw [card_image_of_injective _ hu, card_image_of_injective _ hv, card_univ, Fintype.card_coe]
          ring
      _ = (univ.image u ∪ univ.image v).card := (card_union_of_disjoint h6).symm
      _ ≤ _ := by
        refine card_le_card (union_subset ?_ ?_)
        · intro w hw
          obtain ⟨e, -, rfl⟩ := mem_image.mp hw
          exact mem_vertexBoundary.mpr ⟨v e, h5 e, Or.inl ⟨h3 e, h4 e⟩⟩
        · intro w hw
          obtain ⟨e, -, rfl⟩ := mem_image.mp hw
          exact mem_vertexBoundary.mpr ⟨u e, (h5 e).symm, Or.inr ⟨h4 e, h3 e⟩⟩
  have h1 : bdryMatching G L ≤ (vertexBoundary G L).card / 2 := by
    unfold bdryMatching
    refine Finset.sup_le fun M hM => ?_
    have h2 := key M (by convert hM)
    omega
  omega

/-- The state of the data qubits after a hardware circuit and a Pauli correction that depends on the report. -/
noncomputable def hwCorrected {R : Type} (c : HwCircuit G pos R) (v : R → BinVec D) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  ∑ β : c.FTraj, (pauliOp (v (c.report β)) * c.K β) * ρ * (pauliOp (v (c.report β)) * c.K β)ᴴ

/-- **Growth in the hardware model.**  The data qubits start in a product state, a circuit of the model with adaptive two-qubit operations acts, the
ancilla qubits are discarded, and a Pauli correction that depends on the report follows (`v = 0` means no correction).  For every region the relative
entropy of entanglement between its data qubits and the others is at most `T₂ |∂_v L| ≤ depth · |∂_v L|`. -/
theorem hardware_growth {R : Type} (c : HwCircuit G pos R) (v : R → BinVec D) {τ : D → Matrix (Fin 2) (Fin 2) ℂ} (hτ : ∀ q, IsDensity (τ q)) :
    IsDensity (hwCorrected c v (prodOp τ)) ∧ c.T2 ≤ c.depth ∧ ∀ L : Finset V,
      entE (cutState (dataIn pos L) (hwCorrected c v (prodOp τ))) ≤ ((c.T2 * (vertexBoundary G L).card : ℕ) : ℝ) := by
  classical
  have h0 := prodOp_density hτ
  have h1 : ∑ β : c.FTraj, (pauliOp (v (c.report β)) * c.K β)ᴴ * (pauliOp (v (c.report β)) * c.K β) = 1 := by
    rw [← IntrinsicCost.Upstream.Corollary39.c39_KK c]
    refine sum_congr rfl fun β _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliOp _)ᴴ, pauli_unitary, Matrix.one_mul]
  have h2 : (hwCorrected c v (prodOp τ)).trace = 1 := by
    unfold hwCorrected
    rw [trace_channel h1, h0.2]
  refine ⟨⟨posSemidef_sum _ fun β _ => h0.1.mul_mul_conjTranspose_same _, h2⟩, two_le_depth c, fun L => ?_⟩
  have h3 : cutState (dataIn pos L) (hwCorrected c v (prodOp τ)) = ∑ β : c.FTraj, cutState (dataIn pos L) (pauliOp (v (c.report β)) * c.K β) *
      cutState (dataIn pos L) (prodOp τ) * (cutState (dataIn pos L) (pauliOp (v (c.report β)) * c.K β))ᴴ := by
    unfold hwCorrected
    ext p q
    rw [cutState, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
    refine sum_congr rfl fun β _ => ?_
    have h4 : ∀ M : Matrix (D → Fin 2) (D → Fin 2) ℂ, (cutState (dataIn pos L) M)ᴴ = cutState (dataIn pos L) Mᴴ := fun M =>
      Matrix.conjTranspose_submatrix M _ _
    rw [h4, ← cutState_mul, ← cutState_mul]
    rfl
  have h5 : ∀ β : c.FTraj, SRank (2 ^ (c.T2 * (vertexBoundary G L).card)) (cutState (dataIn pos L) (pauliOp (v (c.report β)) * c.K β)) := by
    intro β
    have h6 : SRank (2 ^ (c.T2 * (vertexBoundary G L).card)) (cutState (dataIn pos L) (c.K β)) := by
      by_cases hβ : c.K β = 0
      · refine SRank.mono (Nat.zero_le _) ⟨fun k => k.elim0, fun k => k.elim0, ?_⟩
        rw [hβ]
        ext p q
        simp [cutState]
      · have h7 : opRank (dataIn pos L) (c.K β) ≤ 4 ^ c.cross L β :=
          opRank_Phi (pos := pos) L β.2.2 (fun w => c.ancVec w (β.1 w)) (CheckP10.t35_SR_tree G L c.tree β.2.1)
        refine SRank.mono ?_ (cutState_rank _ ((opRank_le_iff _ _ _).mp h7))
        rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h8 : c.cross L β ≤ c.T2 * bdryMatching G L :=
          (cross_le_two_layers_matching L c.tree β.2.1).trans (Nat.mul_le_mul_right _ (branch_two_le_T2 c β hβ))
        calc 2 * c.cross L β ≤ 2 * (c.T2 * bdryMatching G L) := Nat.mul_le_mul_left _ h8
          _ = c.T2 * (2 * bdryMatching G L) := by ring
          _ ≤ c.T2 * (vertexBoundary G L).card := Nat.mul_le_mul_left _ (two_matching_le G L)
    rw [cutState_mul]
    have h9 := (pauliOp_rank (dataIn pos L) (v (c.report β))).mul h6
    rwa [one_mul] at h9
  have h6 := cutState_trace (dataIn pos L) (hwCorrected c v (prodOp τ))
  rw [h2, h3, prodOp_cut] at h6
  rw [h3, prodOp_cut]
  exact entE_le_exponent h5 (prodOp_psd fun i => (hτ _).1) (prodOp_psd fun i => (hτ _).1) h6

/-- **The partition method in the hardware model**: for every partition of the sites into sets with fewer than `d` data qubits,
`2k ≤ T₂(C) B_v ≤ depth(C) B_v`. -/
theorem hardware_partition {C : PauliList D} (hC : C.Commuting) (hV : C.Valid) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    {ι : Type} [Fintype ι] {Γ : ι → Finset V} (hd : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j)) (hcov : ∀ v, ∃ i, v ∈ Γ i)
    (hΓ : ∀ i, ((dataIn pos (Γ i)).card : ℕ∞) < C.distance) :
    2 * C.k ≤ c.T2 * ∑ i, (vertexBoundary G (Γ i)).card ∧ c.T2 ≤ c.depth := by
  classical
  refine ⟨?_, two_le_depth c⟩
  obtain ⟨A, hA, hI, hS, hP⟩ := Tanner.exists_indep_valid C hC hV
  obtain ⟨β, hβ⟩ : ∃ β : c.FTraj, c.K β ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := IntrinsicCost.Upstream.Corollary39.c39_KK c
    rw [sum_eq_zero fun β _ => by rw [h β, Matrix.mul_zero]] at h1
    exact zero_ne_one h1
  have h1 : ∀ i, 2 * (dataIn pos (Γ i)).card ≤ 2 * Module.finrank (ZMod 2) (supportedIn C.space (dataIn pos (Γ i) : Set D)) +
      c.T2 * (vertexBoundary G (Γ i)).card := by
    intro i
    have h2 : A.Correctable (dataIn pos (Γ i)) := by
      have h3 := correctable_of_card hC hV (hΓ i)
      unfold PauliList.Correctable PauliList.IsCodeState at h3 ⊢
      rwa [hP]
    have h3 := ((mutual_information A hA hI (dataIn pos (Γ i))).2.2.2 h2).2.1
    rw [hS] at h3
    have h4 := ((theorem_13_list C hC c hex).2 (Γ i)).1 β hβ
    have h5 : c.cross (Γ i) β ≤ c.T2 * bdryMatching G (Γ i) :=
      (cross_le_two_layers_matching (Γ i) c.tree β.2.1).trans (Nat.mul_le_mul_right _ (branch_two_le_T2 c β hβ))
    have h6 : 2 * (c.T2 * bdryMatching G (Γ i)) ≤ c.T2 * (vertexBoundary G (Γ i)).card := by
      calc 2 * (c.T2 * bdryMatching G (Γ i)) = c.T2 * (2 * bdryMatching G (Γ i)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (two_matching_le G (Γ i))
    omega
  have h2 := sum_dataIn pos hd hcov
  have h3 := IntrinsicCost.sum_finrank_supportedIn_le C.space univ (fun i => (dataIn pos (Γ i) : Set D)) fun i _ j _ hij => by
    rw [disjoint_coe, disjoint_left]
    intro q h3 h4
    exact disjoint_left.mp (hd i j hij) ((CheckP10.t35_mem_dataIn pos _ q).mp h3) ((CheckP10.t35_mem_dataIn pos _ q).mp h4)
  have h4 : Module.finrank (ZMod 2) (supportedIn C.space (⋃ i ∈ univ, (dataIn pos (Γ i) : Set D))) ≤ Module.finrank (ZMod 2) C.space :=
    Submodule.finrank_mono inf_le_left
  have h5 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
  rw [← mul_sum, h2, sum_add_distrib, ← mul_sum, ← mul_sum] at h5
  unfold PauliList.k
  omega

end C3.Clique
