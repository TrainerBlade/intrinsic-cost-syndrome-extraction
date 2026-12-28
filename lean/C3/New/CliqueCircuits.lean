import C3.New.CoherentBound
import C3.New.OperatorRank

/-!
# Circuits with cliques and a classical register

The model of Baspin, Fawzi and Shayeghi (arXiv:2302.04317v1, Definitions 10 and 12) as Appendix D describes it: besides the qubits at the sites
there is a finite-dimensional system `X` that carries the classical processing, and every layer has a Kraus representation in which each
operator is a tensor product of factors on disjoint cliques of qubits of the connectivity graph and of a separate factor on `X`.

* `vertexBoundary G L`: the endpoints, on both sides, of the edges with exactly one endpoint in `L`.
* `IsCliqueProduct`, `CliqueLayer`, `evolve`: the layers and the map of a list of layers.
* `clique_rank`: a factor on a clique with `a` qubits in `L` and `b` outside has operator Schmidt rank at most `4^{min(a,b)} ≤ 2^{a+b}`.
* `layer_rank`: a layer has operator Schmidt rank at most `2^{|∂_v L|}`.
* `product_growth`: after `t` layers on a state that is a product across `L | Lᶜ X`, with reference systems on both sides, and after any
  separable map, the relative entropy of entanglement is at most `t |∂_v L|`.
-/

set_option linter.unusedSectionVars false

namespace C3.Clique

open IntrinsicCutCost Matrix Finset C3.Sep
open CheckP10 (t35_SR t35_tens t35_rV t35_split t35_restrict_glue t35_rV_glue t35_SR_list t35_SR_mono)
open scoped ComplexOrder Kronecker

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### The model -/

/-- **The vertex boundary** of a region: the vertices on both sides that are endpoints of an edge with exactly one endpoint in the region. -/
noncomputable def vertexBoundary (G : SimpleGraph V) (L : Finset V) : Finset V := by
  classical
  exact univ.filter fun v => ∃ w, G.Adj v w ∧ ((v ∈ L ∧ w ∉ L) ∨ (v ∉ L ∧ w ∈ L))

lemma mem_vertexBoundary {G : SimpleGraph V} {L : Finset V} {v : V} :
    v ∈ vertexBoundary G L ↔ ∃ w, G.Adj v w ∧ ((v ∈ L ∧ w ∉ L) ∨ (v ∉ L ∧ w ∈ L)) := by
  classical
  unfold vertexBoundary
  rw [mem_filter, and_iff_right (mem_univ _)]

/-- **A tensor product of factors on disjoint cliques of qubits and of a separate factor on the register `X`.** -/
def IsCliqueProduct (G : SimpleGraph V) {X : Type} (K : Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ) : Prop :=
  ∃ (m : ℕ) (S : Fin m → Finset V) (M : ∀ i, Matrix (↥(S i) → Fin 2) (↥(S i) → Fin 2) ℂ) (R : Matrix X X ℂ),
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ (∀ i, G.IsClique (S i : Set V)) ∧
      K = (List.ofFn fun i => embedOp (S i) (M i)).prod ⊗ₖ R

/-- **A layer**: a trace-preserving map with a Kraus representation by such tensor products.  Different Kraus operators may use different
cliques. -/
structure CliqueLayer (G : SimpleGraph V) (X : Type) [Fintype X] [DecidableEq X] where
  /-- The number of Kraus operators. -/
  n : ℕ
  /-- The Kraus operators. -/
  op : Fin n → Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ
  /-- Each Kraus operator is a tensor product over disjoint cliques and the register. -/
  product : ∀ j, IsCliqueProduct G (op j)
  /-- The map preserves the trace. -/
  complete : ∑ j, (op j)ᴴ * op j = 1

/-- The state after a list of layers; the first element of the list acts first. -/
def evolve {G : SimpleGraph V} {X : Type} [Fintype X] [DecidableEq X] : List (CliqueLayer G X) →
    Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ → Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ
  | [], σ => σ
  | l :: ls, σ => evolve ls (∑ j, l.op j * σ * (l.op j)ᴴ)

/-! ### The Schmidt rank of one factor and of one layer -/

section Rank

/-- Every operator on a register has Schmidt rank at most `4^{min(a,b)}` across a cut with `a` qubits on one side and `b` on the other. -/
lemma full_rank {W : Type} [Fintype W] [DecidableEq W] (A : Finset W) (M : Matrix (W → Fin 2) (W → Fin 2) ℂ) :
    opRank A M ≤ 4 ^ min A.card (Fintype.card W - A.card) := by
  have h1 : opRank A M ≤ 4 ^ A.card := by
    refine (Matrix.rank_le_card_height _).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← Nat.mul_pow]
  have h2 : opRank A M ≤ 4 ^ (Fintype.card W - A.card) := by
    refine (Matrix.rank_le_card_width _).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, ← Nat.mul_pow]
  rcases min_cases A.card (Fintype.card W - A.card) with h | h
  · rw [h.1]
    exact h1
  · rw [h.1]
    exact h2

/-- **The rank of one factor.**  A factor on a set with `a` qubits in the region and `b` outside has operator Schmidt rank at most
`4^{min(a,b)} ≤ 2^{a+b}`; it has rank one if the set lies on one side. -/
theorem clique_rank (L S : Finset V) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    t35_SR L (4 ^ min (S ∩ L).card (S \ L).card) (embedOp S M) ∧ 4 ^ min (S ∩ L).card (S \ L).card ≤ 2 ^ ((S ∩ L).card + (S \ L).card) := by
  have h1 : (side S L).card = (S ∩ L).card := by
    refine card_bij (fun s _ => s.1) (fun s hs => mem_inter.mpr ⟨s.2, mem_side.mp hs⟩) (fun s _ t _ h => Subtype.ext h) fun v hv => ?_
    exact ⟨⟨v, (mem_inter.mp hv).1⟩, mem_side.mpr (mem_inter.mp hv).2, rfl⟩
  have h2 : Fintype.card ↥S - (side S L).card = (S \ L).card := by
    rw [h1, Fintype.card_coe, card_sdiff, inter_comm]
  refine ⟨SR_embed L S ((opRank_le_iff _ _ _).mp ?_), ?_⟩
  · have h3 := full_rank (side S L) M
    rwa [h2, h1] at h3
  · rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    omega

/-- A clique with vertices on both sides lies in the vertex boundary. -/
lemma clique_boundary {G : SimpleGraph V} {S : Finset V} (hS : G.IsClique (S : Set V)) (L : Finset V) :
    2 * min (S ∩ L).card (S \ L).card ≤ (S ∩ vertexBoundary G L).card := by
  rcases (S ∩ L).eq_empty_or_nonempty with h | ⟨u, hu⟩
  · rw [h, card_empty, Nat.zero_min, mul_zero]
    exact Nat.zero_le _
  rcases (S \ L).eq_empty_or_nonempty with h | ⟨w, hw⟩
  · rw [h, card_empty, Nat.min_zero, mul_zero]
    exact Nat.zero_le _
  rw [mem_inter] at hu
  rw [mem_sdiff] at hw
  have h1 : S ⊆ vertexBoundary G L := by
    intro v hv
    rw [mem_vertexBoundary]
    by_cases hL : v ∈ L
    · exact ⟨w, hS hv hw.1 fun h => hw.2 (h ▸ hL), Or.inl ⟨hL, hw.2⟩⟩
    · exact ⟨u, hS hv hu.1 fun h => hL (h ▸ hu.2), Or.inr ⟨hL, hu.2⟩⟩
  rw [inter_eq_left.mpr h1]
  have h2 := card_inter_add_card_sdiff S L
  omega

lemma prod_pow_four {m : ℕ} (e : Fin m → ℕ) : ∏ i, 4 ^ e i = 2 ^ ∑ i, 2 * e i := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i _ => by rw [pow_mul]; norm_num

/-- **The rank of one layer** is at most `2^{|∂_v L|}`. -/
theorem layer_rank {G : SimpleGraph V} (L : Finset V) {m : ℕ} (S : Fin m → Finset V) (M : ∀ i, Matrix (↥(S i) → Fin 2) (↥(S i) → Fin 2) ℂ)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hc : ∀ i, G.IsClique (S i : Set V)) :
    t35_SR L (2 ^ (vertexBoundary G L).card) (List.ofFn fun i => embedOp (S i) (M i)).prod := by
  have h1 := t35_SR_list L m (fun i => embedOp (S i) (M i)) (fun i => 4 ^ min (S i ∩ L).card (S i \ L).card) fun i => (clique_rank L (S i) (M i)).1
  refine t35_SR_mono L ?_ h1
  rw [prod_pow_four]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  calc ∑ i, 2 * min (S i ∩ L).card (S i \ L).card ≤ ∑ i, (S i ∩ vertexBoundary G L).card := sum_le_sum fun i _ => clique_boundary (hc i) L
    _ = (univ.biUnion fun i => S i ∩ vertexBoundary G L).card := by
      rw [card_biUnion fun i _ j _ h => (hd i j h).mono inter_subset_left inter_subset_left]
    _ ≤ (vertexBoundary G L).card := card_le_card (biUnion_subset.mpr fun i _ => inter_subset_right)

end Rank

/-! ### The coordinates of a cut -/

section Cut

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The coordinates of the cut `L | Lᶜ X`; the register lies on the side of the complement. -/
noncomputable def cutX (L : Finset V) (X : Type) : (V → Fin 2) × X ≃ (↥L → Fin 2) × (({v : V // v ∉ L} → Fin 2) × X) :=
  ((t35_split L).prodCongr (Equiv.refl X)).trans (Equiv.prodAssoc _ _ _)

lemma cutX_symm (L : Finset V) (a : ↥L → Fin 2) (c : {v : V // v ∉ L} → Fin 2) (ξ : X) : (cutX L X).symm (a, (c, ξ)) = (glueCfg L a c, ξ) := rfl

/-- An operator in the coordinates of the cut. -/
noncomputable def cutOp (L : Finset V) (K : Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ) :
    Matrix ((↥L → Fin 2) × (({v : V // v ∉ L} → Fin 2) × X)) ((↥L → Fin 2) × (({v : V // v ∉ L} → Fin 2) × X)) ℂ :=
  K.submatrix (cutX L X).symm (cutX L X).symm

lemma cutOp_mul (L : Finset V) (K K' : Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ) : cutOp L (K * K') = cutOp L K * cutOp L K' :=
  (Matrix.submatrix_mul_equiv K K' _ (cutX L X).symm _).symm

lemma cutOp_one (L : Finset V) : cutOp L (1 : Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ) = 1 := Matrix.submatrix_one_equiv _

lemma cutOp_star (L : Finset V) (K : Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ) : cutOp L Kᴴ = (cutOp L K)ᴴ :=
  (Matrix.conjTranspose_submatrix K _ _).symm

lemma cutOp_sum (L : Finset V) {J : Type} (s : Finset J) (K : J → Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ) :
    cutOp L (∑ j ∈ s, K j) = ∑ j ∈ s, cutOp L (K j) := by
  ext p q
  simp only [cutOp, Matrix.submatrix_apply, Matrix.sum_apply]

/-- A sum of products across `L | Lᶜ`, times an operator on the register, is a sum of products across `L | Lᶜ X`. -/
lemma cut_rank (L : Finset V) {m : ℕ} {M : Matrix (V → Fin 2) (V → Fin 2) ℂ} (h : t35_SR L m M) (R : Matrix X X ℂ) : SRank m (cutOp L (M ⊗ₖ R)) := by
  obtain ⟨P, Q, rfl⟩ := h
  refine ⟨P, fun k => Q k ⊗ₖ R, ?_⟩
  ext ⟨a, c, ξ⟩ ⟨b, d, η⟩
  simp only [cutOp, Matrix.submatrix_apply, cutX_symm, kroneckerMap_apply, Matrix.sum_apply, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [t35_tens, t35_restrict_glue, t35_restrict_glue, t35_rV_glue, t35_rV_glue, mul_assoc]

/-- **The rank of a Kraus operator of one layer** across `L | Lᶜ X`. -/
theorem product_rank {G : SimpleGraph V} {K : Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ} (h : IsCliqueProduct G K) (L : Finset V) :
    SRank (2 ^ (vertexBoundary G L).card) (cutOp L K) := by
  obtain ⟨m, S, M, R, h1, h2, rfl⟩ := h
  exact cut_rank L (layer_rank L S M h1 h2) R

/-- **The branches of a list of `t` layers** have Schmidt rank at most `2^{t |∂_v L|}` across `L | Lᶜ X`. -/
theorem evolve_kraus {G : SimpleGraph V} : ∀ ls : List (CliqueLayer G X),
    ∃ (J : Type) (_ : Fintype J) (K : J → Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ),
      (∀ L j, SRank (2 ^ (ls.length * (vertexBoundary G L).card)) (cutOp L (K j))) ∧ (∑ j, (K j)ᴴ * K j = 1) ∧
        ∀ σ, evolve ls σ = ∑ j, K j * σ * (K j)ᴴ
  | [] => by
    refine ⟨Unit, inferInstance, fun _ => 1, fun L _ => ?_, by simp, fun σ => by simp [evolve]⟩
    rw [List.length_nil, zero_mul, pow_zero, cutOp_one, ← Matrix.one_kronecker_one]
    exact SRank.product _ _
  | l :: ls => by
    obtain ⟨J, _, K, h1, h2, h3⟩ := evolve_kraus ls
    refine ⟨Fin l.n × J, inferInstance, fun p => K p.2 * l.op p.1, fun L p => ?_, ?_, fun σ => ?_⟩
    · rw [List.length_cons, add_mul, one_mul, pow_add, cutOp_mul]
      exact (h1 L p.2).mul (product_rank (l.product p.1) L)
    · rw [Fintype.sum_prod_type, ← l.complete]
      refine sum_congr rfl fun j _ => ?_
      have h4 : ∀ i, (K i * l.op j)ᴴ * (K i * l.op j) = (l.op j)ᴴ * ((K i)ᴴ * K i) * l.op j := fun i => by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      simp only [h4]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, h2, Matrix.mul_one]
    · rw [evolve, h3, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

end Cut

/-! ### Entanglement from a product input -/

section Growth

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

/-- A map with a complete family of Kraus operators preserves the trace. -/
lemma trace_channel {m n J : Type} [Fintype m] [Fintype n] [DecidableEq n] [Fintype J] {K : J → Matrix m n ℂ} (h : ∑ j, (K j)ᴴ * K j = 1)
    (σ : Matrix n n ℂ) : (∑ j, K j * σ * (K j)ᴴ).trace = σ.trace := by
  have h1 : ∀ j, (K j * σ * (K j)ᴴ).trace = ((K j)ᴴ * K j * σ).trace := fun j => by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [Matrix.trace_sum, sum_congr rfl fun j _ => h1 j, ← Matrix.trace_sum, ← Matrix.sum_mul, h, Matrix.one_mul]

variable {X RA RB : Type} [Fintype X] [DecidableEq X] [Fintype RA] [DecidableEq RA] [Fintype RB] [DecidableEq RB]

/-- An operator in the coordinates of the cut, extended by the identity on two reference systems.  `RA` lies on the side of `L` and `RB` on the
side of `Lᶜ X`. -/
noncomputable def withRefs (L : Finset V) (RA RB : Type) [DecidableEq RA] [DecidableEq RB]
    (K : Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ) :
    Matrix (((↥L → Fin 2) × RA) × ((({v : V // v ∉ L} → Fin 2) × X) × RB)) (((↥L → Fin 2) × RA) × ((({v : V // v ∉ L} → Fin 2) × X) × RB)) ℂ :=
  (cutOp L K ⊗ₖ (1 : Matrix (RA × RB) (RA × RB) ℂ)).submatrix (Equiv.prodProdProdComm _ _ _ _) (Equiv.prodProdProdComm _ _ _ _)

/-- The state after a list of layers that act on the sites and the register but not on the reference systems. -/
noncomputable def evolveRefs {G : SimpleGraph V} (L : Finset V) (RA RB : Type) [Fintype RA] [DecidableEq RA] [Fintype RB] [DecidableEq RB] :
    List (CliqueLayer G X) →
    Matrix (((↥L → Fin 2) × RA) × ((({v : V // v ∉ L} → Fin 2) × X) × RB)) (((↥L → Fin 2) × RA) × ((({v : V // v ∉ L} → Fin 2) × X) × RB)) ℂ →
    Matrix (((↥L → Fin 2) × RA) × ((({v : V // v ∉ L} → Fin 2) × X) × RB)) (((↥L → Fin 2) × RA) × ((({v : V // v ∉ L} → Fin 2) × X) × RB)) ℂ
  | [], σ => σ
  | l :: ls, σ => evolveRefs L RA RB ls (∑ j, withRefs L RA RB (l.op j) * σ * (withRefs L RA RB (l.op j))ᴴ)

lemma withRefs_mul (L : Finset V) (K K' : Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ) :
    withRefs L RA RB (K * K') = withRefs L RA RB K * withRefs L RA RB K' := by
  unfold withRefs
  rw [Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul, cutOp_mul]

lemma withRefs_one (L : Finset V) : withRefs L RA RB (1 : Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ) = 1 := by
  unfold withRefs
  rw [cutOp_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

lemma withRefs_star (L : Finset V) (K : Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ) : withRefs L RA RB Kᴴ = (withRefs L RA RB K)ᴴ := by
  unfold withRefs
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, cutOp_star]

lemma withRefs_sum (L : Finset V) {J : Type} (s : Finset J) (K : J → Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ) :
    withRefs L RA RB (∑ j ∈ s, K j) = ∑ j ∈ s, withRefs L RA RB (K j) := by
  ext p q
  simp only [withRefs, cutOp_sum, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, sum_mul]

/-- References do not change the Schmidt rank. -/
lemma withRefs_rank (L : Finset V) {r : ℕ} {K : Matrix ((V → Fin 2) × X) ((V → Fin 2) × X) ℂ} (h : SRank r (cutOp L K)) :
    SRank r (withRefs L RA RB K) := by
  obtain ⟨P, Q, hPQ⟩ := h
  refine ⟨fun k => P k ⊗ₖ 1, fun k => Q k ⊗ₖ 1, ?_⟩
  ext ⟨⟨a, r⟩, c, s⟩ ⟨⟨b, r'⟩, d, s'⟩
  simp only [withRefs, hPQ, Matrix.submatrix_apply, Equiv.prodProdProdComm_apply, kroneckerMap_apply, Matrix.sum_apply, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have h1 : (1 : Matrix (RA × RB) (RA × RB) ℂ) (r, s) (r', s') = (1 : Matrix RA RA ℂ) r r' * (1 : Matrix RB RB ℂ) s s' := by
    rw [← Matrix.one_kronecker_one]
    rfl
  rw [h1]
  ring

/-- The branches of a list of layers with reference systems. -/
lemma evolveRefs_kraus {G : SimpleGraph V} (L : Finset V) : ∀ ls : List (CliqueLayer G X),
    ∃ (J : Type) (_ : Fintype J) (K : J → Matrix (((↥L → Fin 2) × RA) × ((({v : V // v ∉ L} → Fin 2) × X) × RB))
      (((↥L → Fin 2) × RA) × ((({v : V // v ∉ L} → Fin 2) × X) × RB)) ℂ),
      (∀ j, SRank (2 ^ (ls.length * (vertexBoundary G L).card)) (K j)) ∧ (∑ j, (K j)ᴴ * K j = 1) ∧
        ∀ σ, evolveRefs L RA RB ls σ = ∑ j, K j * σ * (K j)ᴴ
  | [] => by
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => ?_, by simp, fun σ => by simp [evolveRefs]⟩
    rw [List.length_nil, zero_mul, pow_zero, ← Matrix.one_kronecker_one]
    exact SRank.product _ _
  | l :: ls => by
    obtain ⟨J, _, K, h1, h2, h3⟩ := evolveRefs_kraus L ls
    refine ⟨Fin l.n × J, inferInstance, fun p => K p.2 * withRefs L RA RB (l.op p.1), fun p => ?_, ?_, fun σ => ?_⟩
    · rw [List.length_cons, add_mul, one_mul, pow_add]
      exact (h1 p.2).mul (withRefs_rank L (product_rank (l.product p.1) L))
    · have h4 : ∀ j i, (K i * withRefs L RA RB (l.op j))ᴴ * (K i * withRefs L RA RB (l.op j)) =
          (withRefs L RA RB (l.op j))ᴴ * ((K i)ᴴ * K i) * withRefs L RA RB (l.op j) := fun j i => by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      have h5 : ∀ j, ∑ i, (withRefs L RA RB (l.op j))ᴴ * ((K i)ᴴ * K i) * withRefs L RA RB (l.op j) = withRefs L RA RB ((l.op j)ᴴ * l.op j) := fun j => by
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, h2, Matrix.mul_one, withRefs_mul, withRefs_star]
      simp only [Fintype.sum_prod_type, h4, h5]
      rw [← withRefs_sum, l.complete, withRefs_one]
    · rw [evolveRefs, h3, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-- Kraus operators of Schmidt rank at most `2^m` create at most `m` units of entanglement from a product state. -/
theorem entE_le_exponent {A B A' B' J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] [Fintype J] {m : ℕ} {K : J → Matrix (A' × B') (A × B) ℂ} (hK : ∀ j, SRank (2 ^ m) (K j)) {M : Matrix A A ℂ} {N : Matrix B B ℂ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) (h : (∑ j, K j * (M ⊗ₖ N) * (K j)ᴴ).trace = 1) :
    entE (∑ j, K j * (M ⊗ₖ N) * (K j)ᴴ) ≤ ((m : ℝ) : EReal) := by
  refine (entE_growth (Nat.two_pow_pos m) hK hM hN h).trans (le_of_eq ?_)
  congr 1
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **The growth of entanglement from a product input**, Eq. (product-input-boundary-growth).  The initial state is a product across
`L R_A | Lᶜ X R_B` with arbitrary, possibly mixed or entangled, states on the two sides; `t` layers act; then a map follows whose Kraus operators
are tensor products across the bipartition, for example a partial trace over local systems or a separable correction.  The relative entropy of
entanglement of the result is at most `t |∂_v L|`. -/
theorem product_growth {G : SimpleGraph V} (L : Finset V) (ls : List (CliqueLayer G X)) {M : Matrix ((↥L → Fin 2) × RA) ((↥L → Fin 2) × RA) ℂ}
    {N : Matrix ((({v : V // v ∉ L} → Fin 2) × X) × RB) ((({v : V // v ∉ L} → Fin 2) × X) × RB) ℂ} (hM : IsDensity M) (hN : IsDensity N)
    {A' B' I : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype I] (E : I → Matrix A' ((↥L → Fin 2) × RA) ℂ)
    (F : I → Matrix B' ((({v : V // v ∉ L} → Fin 2) × X) × RB) ℂ) (hEF : ∑ i, (E i ⊗ₖ F i)ᴴ * (E i ⊗ₖ F i) = 1) :
    entE (∑ i, (E i ⊗ₖ F i) * evolveRefs L RA RB ls (M ⊗ₖ N) * (E i ⊗ₖ F i)ᴴ) ≤ ((ls.length * (vertexBoundary G L).card : ℕ) : ℝ) := by
  obtain ⟨J, _, K, h1, h2, h3⟩ := evolveRefs_kraus (RA := RA) (RB := RB) L ls
  have h4 : ∑ i, (E i ⊗ₖ F i) * evolveRefs L RA RB ls (M ⊗ₖ N) * (E i ⊗ₖ F i)ᴴ =
      ∑ p : I × J, ((E p.1 ⊗ₖ F p.1) * K p.2) * (M ⊗ₖ N) * ((E p.1 ⊗ₖ F p.1) * K p.2)ᴴ := by
    rw [h3, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h5 : (∑ i, (E i ⊗ₖ F i) * evolveRefs L RA RB ls (M ⊗ₖ N) * (E i ⊗ₖ F i)ᴴ).trace = 1 := by
    rw [trace_channel hEF, h3, trace_channel h2, trace_kronecker, hM.2, hN.2, mul_one]
  rw [h4] at h5 ⊢
  refine entE_le_exponent (fun p => ?_) hM.1 hN.1 h5
  have h6 := (SRank.product (E p.1) (F p.1)).mul (h1 p.2)
  rwa [one_mul] at h6

end Growth

end C3.Clique
