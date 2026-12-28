import C3.New.LocalBellPairs
import C3.New.NormalForm
import C3.New.LegRank
import C3.New.MissingPairs

/-!
# Lower bound from earlier results (Appendix B)

The paper derives `m ≥ χ` in two further ways from published theorems.  Both arguments are proved here directly.

* `resource_bound`: if separable operations with the shared state `|τ⟩` implement a map, the Schmidt number of its Choi operator is at
  most the Schmidt rank of `|τ⟩`.
* `choi_schmidt_number`: the Choi operator of `ρ ↦ Π_s ρ Π_s` has Schmidt number `2 ^ χ`; `separable_lower`: hence the Schmidt rank of
  `|τ⟩` is at least `2 ^ χ`, and `separable_pairs`: `m ≥ χ` for `m` Bell pairs.
* `discrimination`: branch operators of operator Schmidt rank at most `R` can identify at most `R` maximally entangled states and leave
  them unchanged.  `C3.New.PromisedInputs` applies this to the `2 ^ χ` inputs of the paper.
* `locc_product`: without operations across the bipartition, every branch of a protocol applies a tensor product to the data and ancilla
  qubits, so these protocols are separable operations.
-/

set_option linter.unusedSectionVars false

namespace C3.Earlier

open IntrinsicCutCost Matrix Finset
open scoped Kronecker ComplexOrder

/-! ### Separable operations with a shared state -/

section Separable

variable {X Y X' Y' P Q : Type} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype P] [Fintype Q] [DecidableEq X] [DecidableEq Y]
  [DecidableEq X'] [DecidableEq Y'] [DecidableEq P] [DecidableEq Q]

/-- The input `ρ` together with the shared state `|τ⟩⟨τ|`; the first party holds the systems `X`, `P` and the second party `Y`, `Q`. -/
def withResource (τ : Matrix P Q ℂ) (ρ : Matrix (X × Y) (X × Y) ℂ) : Matrix ((X × P) × (Y × Q)) ((X × P) × (Y × Q)) ℂ :=
  fun u v => ρ (u.1.1, u.2.1) (v.1.1, v.2.1) * (τ u.1.2 u.2.2 * star (τ v.1.2 v.2.2))

/-- The operator on the input of a tensor product `a ⊗ b` applied to the input and the shared state. -/
def branchOp (τ : Matrix P Q ℂ) (a : Matrix X' (X × P) ℂ) (b : Matrix Y' (Y × Q) ℂ) : Matrix (X' × Y') (X × Y) ℂ :=
  fun o i => ∑ p, ∑ q, a o.1 (i.1, p) * b o.2 (i.2, q) * τ p q

/-- The vector of an operator of two parties, as a matrix: rows carry the output and input indices of the first party. -/
def reshuffle (M : Matrix (X' × Y') (X × Y) ℂ) : Matrix (X' × X) (Y' × Y) ℂ := fun u v => M (u.1, v.1) (u.2, v.2)

/-- The Choi operator `∑ Λ(|i⟩⟨i'|) ⊗ |i⟩⟨i'|` of a map, with the systems of every party together. -/
def choiOp (Λ : Matrix (X × Y) (X × Y) ℂ → Matrix (X' × Y') (X' × Y') ℂ) :
    Matrix ((X' × X) × (Y' × Y)) ((X' × X) × (Y' × Y)) ℂ :=
  fun u v => Λ (Matrix.single (u.1.2, u.2.2) (v.1.2, v.2.2) 1) (u.1.1, u.2.1) (v.1.1, v.2.1)

/-- `J` is a sum of terms `|v⟩⟨v|` with vectors of Schmidt rank at most `R`.  The Schmidt number is the smallest such `R`. -/
def SchmidtNumberLE {A B : Type} [Fintype A] [Fintype B] (J : Matrix (A × B) (A × B) ℂ) (R : ℕ) : Prop :=
  ∃ (n : ℕ) (v : Fin n → Matrix A B ℂ), (∀ i, (v i).rank ≤ R) ∧ ∀ p q, J p q = ∑ i, v i p.1 p.2 * star (v i q.1 q.2)

/-- The tensor product acts on the input and the shared state as `branchOp` acts on the input. -/
theorem branch_map (τ : Matrix P Q ℂ) (a : Matrix X' (X × P) ℂ) (b : Matrix Y' (Y × Q) ℂ) (ρ : Matrix (X × Y) (X × Y) ℂ) :
    (a ⊗ₖ b) * withResource τ ρ * (a ⊗ₖ b)ᴴ = branchOp τ a b * ρ * (branchOp τ a b)ᴴ := by
  have h1 : ∀ (o : X' × Y') (v : (X × P) × (Y × Q)), ((a ⊗ₖ b) * withResource τ ρ) o v =
      (branchOp τ a b * ρ) o (v.1.1, v.2.1) * star (τ v.1.2 v.2.2) := by
    intro o v
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, branchOp, withResource, Matrix.kroneckerMap_apply, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    calc ∑ p, ∑ y, ∑ q, _ = ∑ y, ∑ p, ∑ q, _ := sum_comm
      _ = _ := sum_congr rfl fun y _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  ext o o'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [h1, Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, branchOp, Matrix.kroneckerMap_apply, star_sum, star_mul', mul_sum]
  refine sum_congr rfl fun x _ => ?_
  calc ∑ p, ∑ y, ∑ q, _ = ∑ y, ∑ p, ∑ q, _ := sum_comm
    _ = _ := sum_congr rfl fun y _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

/-- **Every branch has at most the Schmidt rank of the shared state.** -/
theorem branch_rank_le (τ : Matrix P Q ℂ) (a : Matrix X' (X × P) ℂ) (b : Matrix Y' (Y × Q) ℂ) : (reshuffle (branchOp τ a b)).rank ≤ τ.rank := by
  have h : reshuffle (branchOp τ a b) = (Matrix.of fun (u : X' × X) p => a u.1 (u.2, p)) * τ * (Matrix.of fun (v : Y' × Y) q => b v.1 (v.2, q))ᵀ := by
    ext u v
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, sum_mul, reshuffle, branchOp, Matrix.of_apply, Matrix.transpose_apply]
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The Choi operator of a map given by operators. -/
lemma choi_kraus {ι : Type} [Fintype ι] (K : ι → Matrix (X' × Y') (X × Y) ℂ) (Λ : Matrix (X × Y) (X × Y) ℂ → Matrix (X' × Y') (X' × Y') ℂ)
    (h : ∀ ρ, Λ ρ = ∑ i, K i * ρ * (K i)ᴴ) (u v : (X' × X) × (Y' × Y)) :
    choiOp Λ u v = ∑ i, reshuffle (K i) u.1 u.2 * star (reshuffle (K i) v.1 v.2) := by
  unfold choiOp
  rw [h, Matrix.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, sum_eq_single (v.1.2, v.2.2)]
  · rw [Matrix.mul_apply, sum_eq_single (u.1.2, u.2.2)]
    · rw [Matrix.single_apply_same, mul_one]
      rfl
    · intro w _ hw
      rw [Matrix.single_apply_of_row_ne (Ne.symm hw), mul_zero]
    · exact fun h => absurd (mem_univ _) h
  · intro w _ hw
    rw [Matrix.mul_apply, sum_eq_zero fun w' _ => by rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hw), mul_zero], zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- **Entanglement needed by separable operations** (first statement of Theorem 3 of Akibue, Miyazaki, and Osaka).  Let `Λ` be the map
of one outcome of a measurement of two parties.  If separable operations with the shared state `|τ⟩` implement it, with any finite number
of branches `a i ⊗ b i`, then the Schmidt number of its Choi operator is at most the Schmidt rank of `|τ⟩`. -/
theorem resource_bound {ι : Type} [Fintype ι] (τ : Matrix P Q ℂ) (a : ι → Matrix X' (X × P) ℂ) (b : ι → Matrix Y' (Y × Q) ℂ)
    (Λ : Matrix (X × Y) (X × Y) ℂ → Matrix (X' × Y') (X' × Y') ℂ)
    (h : ∀ ρ, Λ ρ = ∑ i, (a i ⊗ₖ b i) * withResource τ ρ * (a i ⊗ₖ b i)ᴴ) : SchmidtNumberLE (choiOp Λ) τ.rank := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => reshuffle (branchOp τ (a (e.symm j)) (b (e.symm j))), fun j => branch_rank_le _ _ _, fun p q => ?_⟩
  rw [choi_kraus (fun i => branchOp τ (a i) (b i)) Λ (fun ρ => (h ρ).trans (sum_congr rfl fun i _ => branch_map _ _ _ _))]
  exact (Equiv.sum_comp e.symm fun i => reshuffle (branchOp τ (a i) (b i)) p.1 p.2 * star (reshuffle (branchOp τ (a i) (b i)) q.1 q.2)).symm

/-- A sum of terms `|v⟩⟨v|` equal to one such term has only multiples of its vector, and one of them is not zero. -/
lemma rank_one_terms {S : Type} [Fintype S] {n : ℕ} (v : Fin n → S → ℂ) (w : S → ℂ) (hw : w ≠ 0)
    (h : ∀ p q, w p * star (w q) = ∑ i, v i p * star (v i q)) : ∃ i, ∃ c : ℂ, c ≠ 0 ∧ v i = c • w := by
  have h1 : ∀ x : S → ℂ, (star x ⬝ᵥ w) * star (star x ⬝ᵥ w) = ∑ i, (star x ⬝ᵥ v i) * star (star x ⬝ᵥ v i) := by
    intro x
    have h2 : ∀ y : S → ℂ, (star x ⬝ᵥ y) * star (star x ⬝ᵥ y) = ∑ p, ∑ q, star (x p) * x q * (y p * star (y q)) := by
      intro y
      unfold dotProduct
      rw [star_sum, sum_mul_sum]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      rw [star_mul', Pi.star_apply, Pi.star_apply, star_star]
      ring
    rw [h2]
    simp only [h2, h, mul_sum]
    calc ∑ p, ∑ q, ∑ i, _ = ∑ p, ∑ i, ∑ q, _ := sum_congr rfl fun p _ => sum_comm
      _ = _ := sum_comm
  have h3 : ∀ x : S → ℂ, star x ⬝ᵥ w = 0 → ∀ i, star x ⬝ᵥ v i = 0 := by
    intro x hx i
    have h4 := h1 x
    rw [hx, zero_mul] at h4
    have h5 : ∑ i, Complex.normSq (star x ⬝ᵥ v i) = 0 := by
      have h6 : ((∑ i, Complex.normSq (star x ⬝ᵥ v i) : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_sum]
        refine Eq.trans (sum_congr rfl fun i _ => ?_) h4.symm
        rw [Complex.star_def, Complex.mul_conj]
      exact_mod_cast h6
    exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).mp h5 i (mem_univ i))
  have hww : star w ⬝ᵥ w ≠ 0 := fun h0 => hw (dotProduct_star_self_eq_zero.mp h0)
  have h4 : ∀ i, ∃ c : ℂ, v i = c • w := by
    intro i
    set c := (star w ⬝ᵥ v i) / (star w ⬝ᵥ w) with hc
    refine ⟨c, ?_⟩
    have h5 : star w ⬝ᵥ (v i - c • w) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, hc, smul_eq_mul, div_mul_cancel₀ _ hww, sub_self]
    have h6 : star (v i - c • w) ⬝ᵥ w = 0 := by
      have h7 := congrArg star h5
      rwa [star_zero, star_dotProduct, star_star] at h7
    have h7 := h3 _ h6 i
    have h8 : star (v i - c • w) ⬝ᵥ (v i - c • w) = 0 := by rw [dotProduct_sub, dotProduct_smul, h7, h6, smul_zero, sub_zero]
    exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp h8)
  by_contra hcon
  push Not at hcon
  have h5 : ∀ i, v i = 0 := by
    intro i
    obtain ⟨c, hc⟩ := h4 i
    by_cases h0 : c = 0
    · rw [hc, h0, zero_smul]
    · exact absurd hc (hcon i c h0)
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hw
  have h6 := h p p
  rw [sum_eq_zero fun i _ => by rw [h5 i, Pi.zero_apply, zero_mul]] at h6
  rcases mul_eq_zero.mp h6 with h7 | h7
  · exact hp h7
  · exact hp (star_eq_zero.mp h7)

/-- **The Schmidt number of `|w⟩⟨w|` is the Schmidt rank of `w`.** -/
theorem schmidt_number_pure {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (w : Matrix A B ℂ) (hw : w ≠ 0) :
    IsLeast {R | SchmidtNumberLE (fun p q : A × B => w p.1 p.2 * star (w q.1 q.2)) R} w.rank := by
  constructor
  · exact ⟨1, fun _ => w, fun _ => le_rfl, fun p q => by rw [Fin.sum_univ_one]⟩
  · rintro R ⟨n, v, hv, h⟩
    obtain ⟨i, c, hc, hi⟩ := rank_one_terms (fun i (p : A × B) => v i p.1 p.2) (fun p => w p.1 p.2)
      (fun h0 => hw (Matrix.ext fun a b => congrFun h0 (a, b))) h
    have h1 : v i = c • w := Matrix.ext fun a b => congrFun hi (a, b)
    have h2 := hv i
    rwa [h1, CheckP10.t35_rank_smul c hc] at h2

end Separable

/-! ### Discrimination of maximally entangled states -/

section Discrimination

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The state vector with the amplitudes `N x y`. -/
def stateVec (N : Matrix X Y ℂ) : X × Y → ℂ := fun p => N p.1 p.2

lemma stateVec_norm (N : Matrix X Y ℂ) : star (stateVec N) ⬝ᵥ stateVec N = (N * Nᴴ).trace := by
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact sum_congr rfl fun y _ => mul_comm _ _

/-- Local operators on a state vector. -/
lemma kron_stateVec (P : Matrix X X ℂ) (Q : Matrix Y Y ℂ) (N : Matrix X Y ℂ) : (P ⊗ₖ Q) *ᵥ stateVec N = stateVec (P * N * Qᵀ) := by
  funext p
  unfold Matrix.mulVec dotProduct stateVec
  rw [Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [Matrix.mul_apply, sum_mul, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

/-- Sums over the indices of the two parties. -/
lemma sum_reshuffle {β : Type} [AddCommMonoid β] (f : X × X → Y × Y → β) :
    ∑ u, ∑ v, f u v = ∑ p : X × Y, ∑ q : X × Y, f (p.1, q.1) (p.2, q.2) := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  exact sum_comm

lemma rank_reshuffle (K : Matrix (X × Y) (X × Y) ℂ) (P : Matrix X X ℂ) (Q : Matrix Y Y ℂ) :
    (reshuffle (K * (P ⊗ₖ Q))).rank ≤ (reshuffle K).rank := by
  have h : reshuffle (K * (P ⊗ₖ Q)) = ((1 : Matrix X X ℂ) ⊗ₖ Pᵀ) * reshuffle K * ((1 : Matrix Y Y ℂ) ⊗ₖ Q) := by
    ext u v
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, reshuffle, sum_mul, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
    rw [sum_eq_single v.1]
    · rw [sum_comm]
      refine sum_congr rfl fun y _ => Eq.trans ?_ (sum_eq_single u.1 (fun x' _ hx' => ?_) fun h => absurd (mem_univ _) h).symm
      · refine sum_congr rfl fun x _ => ?_
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
        ring
      · refine sum_eq_zero fun x _ => ?_
        rw [Matrix.one_apply_ne (Ne.symm hx')]
        ring
    · intro y' _ hy'
      refine sum_eq_zero fun y _ => sum_eq_zero fun x' _ => sum_eq_zero fun x _ => ?_
      rw [Matrix.one_apply_ne hy']
      ring
    · exact fun h => absurd (mem_univ _) h
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- **Perfect nondestructive discrimination of maximally entangled states** (Theorem 2 of Lim, Hhan, and Kwon for perfect discrimination).
Every state `N k` is maximally entangled between a subspace of dimension `d` of the first party, with projector `P`, and a subspace of
dimension `d` of the second party, with projector `Q`; for `P = 1` and `Q = 1` these are the whole systems.  If a measurement with
operators `K i` of operator Schmidt rank at most `R` identifies every state and leaves it unchanged, there are at most `R` states. -/
theorem discrimination {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (K : ι → Matrix (X × Y) (X × Y) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    {R : ℕ} (hR : ∀ i, (reshuffle (K i)).rank ≤ R) (rep : ι → κ) (N : κ → Matrix X Y ℂ) (P : Matrix X X ℂ) (Q : Matrix Y Y ℂ) {d : ℕ}
    (hd : 0 < d) (hP : Pᴴ = P) (hP2 : P * P = P) (htP : P.trace = d) (hQ : Qᴴ = Q) (hQ2 : Q * Q = Q) (htQ : Q.trace = d)
    (hN : ∀ k, N k * (N k)ᴴ = (d : ℂ)⁻¹ • P) (hNP : ∀ k, P * N k = N k) (hNQ : ∀ k, N k * Qᵀ = N k)
    (hid : ∀ k, ∑ i ∈ univ.filter (fun i => rep i = k), K i * vecMulVec (stateVec (N k)) (star (stateVec (N k))) * (K i)ᴴ =
      vecMulVec (stateVec (N k)) (star (stateVec (N k)))) : Fintype.card κ ≤ R := by
  classical
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  set ψ : κ → X × Y → ℂ := fun k => stateVec (N k) with hψ
  -- the states are normalized
  have hn : ∀ k, star (ψ k) ⬝ᵥ ψ k = 1 := by
    intro k
    rw [hψ, stateVec_norm, hN, Matrix.trace_smul, htP, smul_eq_mul, inv_mul_cancel₀ hd']
  -- the amplitude with which a branch leaves its state unchanged
  let c : ι → ℂ := fun i => star (ψ (rep i)) ⬝ᵥ (K i *ᵥ ψ (rep i))
  have h1 : ∀ k, ∑ i ∈ univ.filter (fun i => rep i = k), c i * star (c i) = 1 := by
    intro k
    have h2 : star (ψ k) ⬝ᵥ ((∑ i ∈ univ.filter (fun i => rep i = k), K i * vecMulVec (ψ k) (star (ψ k)) * (K i)ᴴ) *ᵥ ψ k) = 1 := by
      rw [hid k, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, hn, smul_eq_mul, mul_one]
    rw [← h2, Matrix.sum_mulVec, dotProduct_sum]
    refine sum_congr rfl fun i hi => ?_
    have h5 : rep i = k := (mem_filter.mp hi).2
    have h6 : star (K i *ᵥ ψ k) ⬝ᵥ ψ k = star (star (ψ k) ⬝ᵥ (K i *ᵥ ψ k)) := by
      rw [star_dotProduct]
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul,
      smul_eq_mul, mul_comm, h6]
    simp only [c, h5]
  -- the overlap of a branch with the projector on its state
  have h2 : ∀ i, ‖c i‖ ^ 2 ≤ ((d : ℝ)⁻¹ * (d : ℝ)⁻¹) * R * ∑ p : X × Y, ∑ q : X × Y, ‖(K i * (P ⊗ₖ Q)) p q‖ ^ 2 := by
    intro i
    set k := rep i with hk
    set M : Matrix (X × X) (Y × Y) ℂ := fun u v => N k u.1 v.1 * star (N k u.2 v.2) with hM
    set M' := reshuffle (K i * (P ⊗ₖ Q)) with hM'
    have h3 : M * Mᴴ = ((((d : ℝ)⁻¹ * (d : ℝ)⁻¹ : ℝ)) : ℂ) • (P ⊗ₖ P.map star) := by
      ext u u'
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have h4 : ∀ x x', ∑ y, N k x y * star (N k x' y) = (d : ℂ)⁻¹ * P x x' := by
        intro x x'
        have h5 := congrFun (congrFun (hN k) x) x'
        rw [Matrix.mul_apply] at h5
        exact h5
      have h5 : ∑ y, ∑ y', M u (y, y') * Mᴴ (y, y') u' = (∑ y, N k u.1 y * star (N k u'.1 y)) * star (∑ y', N k u.2 y' * star (N k u'.2 y')) := by
        rw [star_sum, sum_mul_sum]
        refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
        rw [Matrix.conjTranspose_apply, hM]
        simp only [star_mul', star_star]
        ring
      rw [h5, h4, h4, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.map_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_natCast]
      push_cast
      rw [smul_eq_mul]
      ring
    have h4 : (P.map star) * (P.map star) = P.map star := by
      have h5 := (Matrix.map_mul (L := P) (M := P) (f := starRingEnd ℂ)).symm
      rw [hP2] at h5
      exact h5
    have h5 : (M * Mᴴ) * (M * Mᴴ) = ((((d : ℝ)⁻¹ * (d : ℝ)⁻¹ : ℝ)) : ℂ) • (M * Mᴴ) := by
      rw [h3, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, hP2, h4]
    obtain ⟨u, v, huv⟩ := C3.exists_sum_vecMulVec M'
    have h6 := IntrinsicCost.Upstream.Corollary39.c39_GS M _ (by positivity) h5 M'.rank u v
    have h7 : ∀ a b, ∑ k, u k a * v k b = M' a b := by
      intro a b
      conv_rhs => rw [huv]
      rw [Matrix.sum_apply]
      rfl
    simp only [h7] at h6
    have h8 : c i = ∑ a, ∑ b, star (M a b) * M' a b := by
      have h9 : K i *ᵥ ψ k = (K i * (P ⊗ₖ Q)) *ᵥ ψ k := by
        rw [← Matrix.mulVec_mulVec, hψ, kron_stateVec, hNP, hNQ]
      rw [sum_reshuffle]
      show star (ψ k) ⬝ᵥ (K i *ᵥ ψ k) = _
      rw [h9]
      unfold dotProduct Matrix.mulVec dotProduct
      refine sum_congr rfl fun p _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun q _ => ?_
      show star (N k p.1 p.2) * ((K i * (P ⊗ₖ Q)) p q * N k q.1 q.2) = star (N k p.1 p.2 * star (N k q.1 q.2)) * (K i * (P ⊗ₖ Q)) p q
      rw [star_mul', star_star]
      ring
    have h9 : ∑ a, ∑ b, ‖M' a b‖ ^ 2 = ∑ p : X × Y, ∑ q : X × Y, ‖(K i * (P ⊗ₖ Q)) p q‖ ^ 2 := sum_reshuffle _
    rw [h8, ← h9]
    refine h6.trans ?_
    have h10 : (M'.rank : ℝ) ≤ R := by exact_mod_cast (rank_reshuffle _ _ _).trans (hR i)
    gcongr
  -- the total weight of the branches on the two subspaces
  have h3 : ∑ i, ∑ p : X × Y, ∑ q : X × Y, ‖(K i * (P ⊗ₖ Q)) p q‖ ^ 2 = (d : ℝ) * d := by
    have h4 : ∀ T : Matrix (X × Y) (X × Y) ℂ, ((∑ p, ∑ q, ‖T p q‖ ^ 2 : ℝ) : ℂ) = (Tᴴ * T).trace := by
      intro T
      rw [Matrix.trace_mul_comm]
      push_cast
      refine sum_congr rfl fun p _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine sum_congr rfl fun q _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    have h5 : ((∑ i, ∑ p : X × Y, ∑ q : X × Y, ‖(K i * (P ⊗ₖ Q)) p q‖ ^ 2 : ℝ) : ℂ) = (d : ℂ) * d := by
      rw [Complex.ofReal_sum]
      simp only [h4, Matrix.conjTranspose_mul]
      have h6 : ∀ i, (P ⊗ₖ Q)ᴴ * (K i)ᴴ * (K i * (P ⊗ₖ Q)) = (P ⊗ₖ Q)ᴴ * ((K i)ᴴ * K i) * (P ⊗ₖ Q) := fun i => by simp only [Matrix.mul_assoc]
      simp only [h6]
      rw [← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hK, Matrix.mul_one, Matrix.conjTranspose_kronecker, hP, hQ,
        ← Matrix.mul_kronecker_mul, hP2, hQ2, Matrix.trace_kronecker, htP, htQ]
    exact_mod_cast h5
  -- the count
  have h4 : (Fintype.card κ : ℝ) = ∑ i, ‖c i‖ ^ 2 := by
    have h5 : (Fintype.card κ : ℂ) = ∑ i, c i * star (c i) := by
      rw [← sum_fiberwise univ rep]
      simp only [h1]
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    have h6 : ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) = ∑ i, c i * star (c i) := by
      push_cast
      refine sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [← h6] at h5
    exact_mod_cast h5
  have h5 : (Fintype.card κ : ℝ) ≤ R := by
    rw [h4]
    refine (sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
    rw [← mul_sum, h3]
    field_simp
  exact_mod_cast h5

end Discrimination

/-! ### The measurement of a stabilizer code -/

section Code

variable {D : Type} [Fintype D] [DecidableEq D]

/-- An operator on the data qubits as an operator of the two parties that hold `U` and the other qubits. -/
noncomputable def sides (U : Finset D) (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    Matrix ((↥U → Fin 2) × ({q : D // q ∉ U} → Fin 2)) ((↥U → Fin 2) × ({q : D // q ∉ U} → Fin 2)) ℂ :=
  fun p q => M (glueCfg U p.1 p.2) (glueCfg U q.1 q.2)

lemma reshuffle_sides (U : Finset D) (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) : reshuffle (sides U M) = cutMatrix U (vecOp M) := rfl

/-- The map `ρ ↦ Π_s ρ Π_s` of the outcome `s`, for the two parties. -/
noncomputable def outcomeMap (C : PauliList D) (U : Finset D) (s : Fin C.r → ZMod 2)
    (ρ : Matrix ((↥U → Fin 2) × ({q : D // q ∉ U} → Fin 2)) ((↥U → Fin 2) × ({q : D // q ∉ U} → Fin 2)) ℂ) :
    Matrix ((↥U → Fin 2) × ({q : D // q ∉ U} → Fin 2)) ((↥U → Fin 2) × ({q : D // q ∉ U} → Fin 2)) ℂ :=
  sides U (C.proj s) * ρ * sides U (C.proj s)

lemma sides_herm (C : PauliList D) (hC : C.Commuting) (U : Finset D) (s : Fin C.r → ZMod 2) : (sides U (C.proj s))ᴴ = sides U (C.proj s) := by
  ext p q
  exact congrFun (congrFun (CheckP10.t35_proj_herm C hC s) (glueCfg U p.1 p.2)) (glueCfg U q.1 q.2)

/-- The Choi operator of an outcome is `|Π_s⟩⟩⟨⟨Π_s|`. -/
lemma choi_outcome (C : PauliList D) (hC : C.Commuting) (U : Finset D) (s : Fin C.r → ZMod 2) :
    choiOp (outcomeMap C U s) = fun p q => cutMatrix U (vecOp (C.proj s)) p.1 p.2 * star (cutMatrix U (vecOp (C.proj s)) q.1 q.2) := by
  funext p q
  rw [choi_kraus (fun _ : Fin 1 => sides U (C.proj s)) _ (fun ρ => by rw [Fin.sum_univ_one, sides_herm C hC]; rfl), Fin.sum_univ_one,
    reshuffle_sides]

/-- **The Choi operator of one outcome has Schmidt number `2 ^ χ`.** -/
theorem choi_schmidt_number (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) (s : Fin C.r → ZMod 2) :
    IsLeast {R | SchmidtNumberLE (choiOp (outcomeMap C U s)) R} (2 ^ chi C.space (U : Set D)) := by
  have h1 := CheckP10.t35_rank_proj C hC hI s U
  rw [choi_outcome C hC, ← h1]
  refine schmidt_number_pure _ fun h0 => ?_
  rw [h0, Matrix.rank_zero] at h1
  exact (Nat.two_pow_pos _).ne h1

/-- **Separable operations.**  If separable operations with the shared state `|τ⟩` implement the outcome `s` of the measurement, the
Schmidt rank of `|τ⟩` is at least `2 ^ χ`. -/
theorem separable_lower (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) (s : Fin C.r → ZMod 2)
    {P Q ι : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] [Fintype ι] (τ : Matrix P Q ℂ)
    (a : ι → Matrix (↥U → Fin 2) ((↥U → Fin 2) × P) ℂ) (b : ι → Matrix ({q : D // q ∉ U} → Fin 2) (({q : D // q ∉ U} → Fin 2) × Q) ℂ)
    (h : ∀ ρ, outcomeMap C U s ρ = ∑ i, (a i ⊗ₖ b i) * withResource τ ρ * (a i ⊗ₖ b i)ᴴ) :
    2 ^ chi C.space (U : Set D) ≤ τ.rank := (choi_schmidt_number C hC hI U s).2 (resource_bound τ a b _ h)

/-- `m` Bell pairs as a matrix of amplitudes. -/
noncomputable def bellPairs (m : ℕ) : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ m • 1

lemma bellPairs_rank (m : ℕ) : (bellPairs m).rank = 2 ^ m := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
  rw [bellPairs, CheckP10.t35_rank_smul _ h, Matrix.rank_one]
  simp

/-- **`m ≥ χ` for `m` shared Bell pairs**, even for separable operations. -/
theorem separable_pairs (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) (s : Fin C.r → ZMod 2) {m : ℕ}
    {ι : Type} [Fintype ι] (a : ι → Matrix (↥U → Fin 2) ((↥U → Fin 2) × (Fin m → Fin 2)) ℂ)
    (b : ι → Matrix ({q : D // q ∉ U} → Fin 2) (({q : D // q ∉ U} → Fin 2) × (Fin m → Fin 2)) ℂ)
    (h : ∀ ρ, outcomeMap C U s ρ = ∑ i, (a i ⊗ₖ b i) * withResource (bellPairs m) ρ * (a i ⊗ₖ b i)ᴴ) : chi C.space (U : Set D) ≤ m :=
  (Nat.pow_le_pow_iff_right (by norm_num)).mp ((separable_lower C hC hI U s _ a b h).trans (bellPairs_rank m).le)

/-- **Protocols without operations across the bipartition are separable operations**: every branch acts on the data and ancilla qubits
as a tensor product of one operator for each party. -/
theorem locc_product {U : Finset D} {R : Type} (π : TwoParty.Proto (bipOwn U) (some ∅) R) (β : π.tree.Traj) :
    ∃ (A : Matrix (↥(C3.Locc.zone (bipOwn U) π.anc {true}) → Fin 2) (↥(C3.Locc.zone (bipOwn U) π.anc {true}) → Fin 2) ℂ)
      (B : Matrix ({x // x ∉ C3.Locc.zone (bipOwn U) π.anc {true}} → Fin 2) ({x // x ∉ C3.Locc.zone (bipOwn U) π.anc {true}} → Fin 2) ℂ),
      π.tree.op β = cutTensor (C3.Locc.zone (bipOwn U) π.anc {true}) A B := by
  classical
  have h1 : π.tree.AllPrims fun p => ¬ p.Crosses (C3.Locc.zone (bipOwn U) π.anc {true}) := by
    have h2 : (fun p : QOp (NQ D Bool π.anc) => ¬ p.Crosses (C3.Locc.zone (bipOwn U) π.anc {true})) = fun p => ¬ NCrossing (bipOwn U) p :=
      funext fun p => propext (not_congr (TwoParty.crosses_iff p))
    rw [h2]
    exact TwoParty.no_edges π.tree
  have h3 : ∀ {R : Type} (T : GTree (NQ D Bool π.anc) (TwoParty.EdgeOk (bipOwn U) π.anc (some ∅)) R),
      T.AllPrims fun p => p.Crosses (C3.Locc.zone (bipOwn U) π.anc {true}) → 2 = 1 → p.IsRankTwo := by
    intro R T
    induction T with
    | stop _ => trivial
    | coin _ _ _ next ih => exact fun i => ih i
    | step L next ih => exact ⟨fun i _ h => absurd h (by decide), fun o => ih o⟩
  have h4 := TwoParty.count_run (fun p => TwoParty.edge_ok_net p) {true} 2 (Or.inr rfl) π.tree (h3 _) β
  rw [TwoParty.count_none π.tree h1, pow_zero] at h4
  obtain ⟨P, Q, h⟩ := h4
  rw [Fin.sum_univ_one] at h
  exact ⟨P 0, Q 0, h⟩

end Code

end C3.Earlier
