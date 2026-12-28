import C3.New.LocalChecks
import C3.New.Ramanujan

/-!
# Theorem 22: the volume law for quantum Tanner codes

* `VolumeLaw C η τ`: the four conclusions of the theorem for one stabilizer group.
* `ComponentCodes Δ ρ ε γ δ CA CB`: the parameters and the three conditions of Theorem 17 of Leverrier and Zémor (arXiv:2202.13641v3).
* `Member p`: a complex of the family, on two copies of `PSL₂(F)` with `|F| = p^j` and `j > 2`, for two Ramanujan generating sets of size
  `p + 1` that satisfy the total no-conjugacy condition.  `LR.ofOrders` derives this condition from the orders of the generators.
* `eta0`, `tau0`: the constants of the text.
* `volume_law_explicit`: the volume law with these constants for every finite group with the spectral bounds.
* `theorem_22`: the theorem, with constants that do not depend on the member of the family.
* `code_rate`, `code_distance`: the bounds `k ≥ (1 - 2ρ)² n` and `d ≥ δ n/(4 Δ^{3/2+ε})`; `below_distance`: the sets of Theorem 22 are smaller
  than the distance.
-/

set_option linter.unusedSectionVars false

namespace C3.Tanner

open Finset IntrinsicCutCost Matrix
open scoped MatrixGroups

/-- **The volume law** with the constants `η` and `τ` for one stabilizer group, given by a list `C` of commuting signed Pauli operators:
every set `U` of at most `ηn/2` data qubits satisfies `dim S_U ≤ (1 - τ)|U|` and `χ_U ≥ 2τ|U|`, it is correctable, and every pure code state
has the entropy `|U| - dim S_U ≥ τ|U|` on `U`. -/
def VolumeLaw {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (η τ : ℝ) : Prop :=
  ∀ U : Finset D, (U.card : ℝ) ≤ η * Fintype.card D / 2 →
    (Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) : ℝ) ≤ (1 - τ) * U.card ∧
    2 * τ * U.card ≤ (chi C.space (U : Set D) : ℝ) ∧
    C.Correctable U ∧
    ∀ ψ : (D → Fin 2) → ℂ, ∑ x, ‖ψ x‖ ^ 2 = 1 → C.proj 0 *ᵥ ψ = ψ →
      vnEntropy (ptrace U (Matrix.vecMulVec ψ (star ψ))) = (U.card : ℝ) - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) ∧
      τ * U.card ≤ vnEntropy (ptrace U (Matrix.vecMulVec ψ (star ψ)))

/-- **The distance of a list with relations** is the least weight of a Pauli operator that commutes with the stabilizers and is not one. -/
theorem distance_valid {D : Type} [Fintype D] [DecidableEq D] (B : PauliList D) (hB : B.Commuting) (hV : B.Valid) :
    B.distance = ⨅ (v : BinVec D) (_ : (∀ w ∈ B.space, symp v w = 0) ∧ v ∉ B.space), ((bsupp v).card : ℕ∞) := by
  obtain ⟨C, hC, hI, hS, hP⟩ := exists_indep_valid B hB hV
  have h1 : ∀ v, B.IsLogical v ↔ C.IsLogical v := fun v => by
    unfold PauliList.IsLogical
    rw [hP]
  unfold PauliList.distance
  refine iInf_congr fun v => iInf_congr_Prop ?_ fun _ => rfl
  rw [h1, IntrinsicCost.Audit.isLogical_iff hC hI, Annulus.symp_span, hS]

/-- **The component codes**: the parameters and the three conditions of Theorem 17 of Leverrier and Zémor. -/
structure ComponentCodes (Δ : ℕ) (ρ ε γ δ : ℝ) (CA CB : Submodule (ZMod 2) (Fin Δ → ZMod 2)) : Prop where
  rho_pos : 0 < ρ
  rho_lt : ρ < 1 / 2
  eps_pos : 0 < ε
  eps_lt : ε < 1 / 2
  gam_gt : 1 / 2 + ε < γ
  gam_lt : γ < 1
  del_pos : 0 < δ
  dimA_pos : 0 < Module.finrank (ZMod 2) CA
  dimA_le : (Module.finrank (ZMod 2) CA : ℝ) ≤ ρ * Δ
  dimB : Module.finrank (ZMod 2) CB = Δ - Module.finrank (ZMod 2) CA
  distA : ∀ x ∈ CA, x ≠ 0 → δ * Δ ≤ hammingNorm x
  distB : ∀ x ∈ CB, x ≠ 0 → δ * Δ ≤ hammingNorm x
  distA' : ∀ x ∈ dual CA, x ≠ 0 → δ * Δ ≤ hammingNorm x
  distB' : ∀ x ∈ dual CB, x ≠ 0 → δ * Δ ≤ hammingNorm x
  robust₁ : Resistant CA CB ((Δ : ℝ) ^ (3 / 2 - ε / 2)) ((Δ : ℝ) ^ γ)
  robust₀ : Resistant (dual CA) (dual CB) ((Δ : ℝ) ^ (3 / 2 - ε / 2)) ((Δ : ℝ) ^ γ)

/-- **A member of the family with `j > 2`**: the complex on two copies of `PSL₂(F)`, where `F` has `p^j` elements, for two generating sets with
`p + 1` elements that are closed under inversion and give Ramanujan graphs.  The total no-conjugacy condition is part of `LR`. -/
structure Member (p : ℕ) where
  j : ℕ
  two_lt : 2 < j
  F : Type
  [field : Field F]
  [fintypeF : Fintype F]
  [fintypeG : Fintype PSL(2, F)]
  [deceqG : DecidableEq PSL(2, F)]
  card_F : Fintype.card F = p ^ j
  X : LR PSL(2, F) (Fin (p + 1)) (Fin (p + 1))
  left : IsRamanujan X.a
  right : IsRamanujan X.b

attribute [instance] Member.field Member.fintypeF Member.fintypeG Member.deceqG

/-- The complex for two generating sets such that the elements of one have order two and those of the other have order greater than two. -/
def LR.ofOrders {G ι κ : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype ι] [Fintype κ] (a : ι → G) (b : κ → G) (ha : IsRamanujan a)
    (hb : IsRamanujan b)
    (h : ((∀ i, orderOf (a i) = 2) ∧ ∀ k, 2 < orderOf (b k)) ∨ ((∀ i, 2 < orderOf (a i)) ∧ ∀ k, orderOf (b k) = 2)) : LR G ι κ where
  a := a
  b := b
  a_inj := ha.inj
  b_inj := hb.inj
  a_inv := ha.inv
  b_inv := hb.inv
  tnc := tnc_of_order h

/-! ### The constants -/

/-- `h₀ = δ²Δ² - 1 - 4Δ - 2Δ^{3/2}`. -/
noncomputable def h0 (Δ : ℕ) (δ : ℝ) : ℝ := δ ^ 2 * Δ ^ 2 - 1 - 4 * Δ - 2 * (Δ : ℝ) ^ (3 / 2 : ℝ)

/-- `η₀`, half the minimum of `1`, `δ/(2Δ^{3/2+ε})`, `(4/(3Δ²))(δ² - 4/Δ)` and `h₀/Δ⁴`. -/
noncomputable def eta0 (Δ : ℕ) (δ ε : ℝ) : ℝ :=
  1 / 2 * min 1 (min (δ / (2 * (Δ : ℝ) ^ (3 / 2 + ε))) (min (4 / (3 * (Δ : ℝ) ^ 2) * (δ ^ 2 - 4 / Δ)) (h0 Δ δ / (Δ : ℝ) ^ 4)))

/-- `τ₀ = h₀/(2q + h₀)` with `q = r(Δ - r)`. -/
noncomputable def tau0 (Δ r : ℕ) (δ : ℝ) : ℝ := h0 Δ δ / (2 * (r * (Δ - r)) + h0 Δ δ)

lemma eta0_pos {Δ : ℕ} {δ ε : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) (h : 0 < h0 Δ δ) : 0 < eta0 Δ δ ε ∧ eta0 Δ δ ε ≤ 1 := by
  have hn : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1 : 0 < δ ^ 2 - 4 / Δ := by
    unfold h0 at h
    have h2 : 0 < (Δ : ℝ) ^ (3 / 2 : ℝ) := by positivity
    rw [sub_pos, div_lt_iff₀ hn]
    by_contra h3
    push Not at h3
    have h4 : δ ^ 2 * Δ ^ 2 ≤ 4 * Δ := by nlinarith
    linarith
  constructor
  · unfold eta0
    exact mul_pos (by norm_num) (lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  · unfold eta0
    have h2 := min_le_left (1 : ℝ) (min (δ / (2 * (Δ : ℝ) ^ (3 / 2 + ε))) (min (4 / (3 * (Δ : ℝ) ^ 2) * (δ ^ 2 - 4 / Δ)) (h0 Δ δ / (Δ : ℝ) ^ 4)))
    linarith

lemma tau0_pos {Δ r : ℕ} {δ : ℝ} (hr : r ≤ Δ) (h : 0 < h0 Δ δ) : 0 < tau0 Δ r δ := by
  have h1 : (r : ℝ) ≤ Δ := by exact_mod_cast hr
  have h2 : 0 ≤ (r : ℝ) * (Δ - r) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact div_pos h (by linarith)

/-! ### The volume law with explicit constants -/

section Explicit

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {Δ : ℕ} (X : LR G (Fin Δ) (Fin Δ)) {ρ ε γ δ : ℝ}
variable {CA CB : Submodule (ZMod 2) (Fin Δ → ZMod 2)}

lemma ComponentCodes.facts (hC : ComponentCodes Δ ρ ε γ δ CA CB) :
    Module.finrank (ZMod 2) CA < Δ ∧ Module.finrank (ZMod 2) (dual CA) = Δ - Module.finrank (ZMod 2) CA ∧
      Module.finrank (ZMod 2) (dual CB) = Module.finrank (ZMod 2) CA := by
  have h1 := finrank_dual CA
  have h2 := finrank_dual CB
  rw [Fintype.card_fin] at h1 h2
  have h3 : (Module.finrank (ZMod 2) CA : ℝ) < Δ := by
    have h4 := hC.dimA_le
    have h5 := hC.rho_lt
    have h6 : (0 : ℝ) < Module.finrank (ZMod 2) CA := by exact_mod_cast hC.dimA_pos
    have h7 : (0 : ℝ) < Δ := by
      by_contra h8
      have h9 : (Δ : ℝ) = 0 := le_antisymm (not_lt.mp h8) (Nat.cast_nonneg _)
      rw [h9, mul_zero] at h4
      linarith
    nlinarith
  have h4 : Module.finrank (ZMod 2) CA < Δ := by exact_mod_cast h3
  have h5 := hC.dimB
  omega

/-- Both pairs of component codes satisfy the conditions of the reduction of the weight. -/
lemma ComponentCodes.sides (hC : ComponentCodes Δ ρ ε γ δ CA CB)
    (hL : Large Δ δ ((Δ : ℝ) ^ (1 / 2 - ε)) ((Δ : ℝ) ^ (1 / 2 + ε)) ((Δ : ℝ) ^ (3 / 2 - ε / 2)) ((Δ : ℝ) ^ γ)) :
    Side Δ δ ((Δ : ℝ) ^ (1 / 2 - ε)) ((Δ : ℝ) ^ (1 / 2 + ε)) ((Δ : ℝ) ^ (3 / 2 - ε / 2)) ((Δ : ℝ) ^ γ) CA CB ∧
      Side Δ δ ((Δ : ℝ) ^ (1 / 2 - ε)) ((Δ : ℝ) ^ (1 / 2 + ε)) ((Δ : ℝ) ^ (3 / 2 - ε / 2)) ((Δ : ℝ) ^ γ) (dual CA) (dual CB) := by
  obtain ⟨h1, h2, h3⟩ := hC.facts
  have h4 := hC.dimA_pos
  have h5 := hC.dimB
  have hne : ∀ C : Submodule (ZMod 2) (Fin Δ → ZMod 2), 0 < Module.finrank (ZMod 2) C → C ≠ ⊥ := by
    rintro C h rfl
    rw [finrank_bot] at h
    exact lt_irrefl _ h
  exact ⟨⟨hne _ h4, hne _ (by omega), hC.distA, hC.distB, hC.robust₁, hL⟩,
    ⟨hne _ (by omega), hne _ (by omega), hC.distA', hC.distB', hC.robust₀, hL⟩⟩

lemma spectral_of (hΔ : 1 ≤ Δ) (hA : LeftBound X.a (2 * Real.sqrt ((Δ : ℝ) - 1))) (hB : RightBound X.b (2 * Real.sqrt ((Δ : ℝ) - 1))) :
    X.Spectral Δ (2 * Real.sqrt ((Δ : ℝ) - 1)) where
  hι := Fintype.card_fin Δ
  hκ := Fintype.card_fin Δ
  l0 := by positivity
  l1 := by
    have h1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  La := hA
  Lb := hB

/-- The lower bound for the set where the code has to correct errors: a Pauli operator that commutes with all stabilizers and is not a
stabilizer has weight more than `δ Δ^{1/2-ε} |G|/8 = δ n/(4 Δ^{3/2+ε})`. -/
lemma logical_weight (hC : ComponentCodes Δ ρ ε γ δ CA CB)
    (hL : Large Δ δ ((Δ : ℝ) ^ (1 / 2 - ε)) ((Δ : ℝ) ^ (1 / 2 + ε)) ((Δ : ℝ) ^ (3 / 2 - ε / 2)) ((Δ : ℝ) ^ γ)) (hΔ : 1 ≤ Δ)
    (hA : LeftBound X.a (2 * Real.sqrt ((Δ : ℝ) - 1))) (hB : RightBound X.b (2 * Real.sqrt ((Δ : ℝ) - 1))) {v : BinVec X.Sq}
    (hv : ∀ w ∈ X.space CA CB, symp v w = 0) (h : v ∉ X.space CA CB) :
    δ * Fintype.card G * (Δ : ℝ) ^ (1 / 2 - ε) < 8 * ((bsupp v).card : ℝ) := by
  by_contra h1
  obtain ⟨s0, s1⟩ := hC.sides hL
  exact h (X.small_commuting (spectral_of X hΔ hA hB) s0 s1 hv (not_lt.mp h1))

/-- **The volume law with the constants of the text**, for every finite group whose two Cayley graphs satisfy the spectral bound. -/
theorem volume_law_explicit (hC : ComponentCodes Δ ρ ε γ δ CA CB)
    (hL : Large Δ δ ((Δ : ℝ) ^ (1 / 2 - ε)) ((Δ : ℝ) ^ (1 / 2 + ε)) ((Δ : ℝ) ^ (3 / 2 - ε / 2)) ((Δ : ℝ) ^ γ)) (h₀ : 0 < h0 Δ δ)
    (hA : LeftBound X.a (2 * Real.sqrt ((Δ : ℝ) - 1))) (hB : RightBound X.b (2 * Real.sqrt ((Δ : ℝ) - 1)))
    (C : PauliList X.Sq) (hc : C.Commuting) (hV : C.Valid) (hS : C.space = X.space CA CB) :
    VolumeLaw C (eta0 Δ δ ε) (tau0 Δ (Module.finrank (ZMod 2) CA) δ) := by
  have hΔ : 1 ≤ Δ := by
    by_contra h
    have h1 : Δ = 0 := by omega
    have h2 := hC.dimA_pos
    have h3 := (hC.facts).1
    omega
  have h1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hn : (0 : ℝ) < Δ := by linarith
  obtain ⟨f1, f2, f3⟩ := hC.facts
  obtain ⟨s0, s1⟩ := hC.sides hL
  have hX := spectral_of X hΔ hA hB
  set r := Module.finrank (ZMod 2) CA with hr
  set lam := 2 * Real.sqrt ((Δ : ℝ) - 1) with hlam
  have hl2 : lam ^ 2 ≤ 4 * Δ := hX.l1
  have hl1 : (Δ : ℝ) * lam ≤ 2 * (Δ : ℝ) ^ (3 / 2 : ℝ) := by
    have h2 : Real.sqrt ((Δ : ℝ) - 1) ≤ Real.sqrt Δ := Real.sqrt_le_sqrt (by linarith)
    have h3 : (Δ : ℝ) ^ (3 / 2 : ℝ) = Δ * Real.sqrt Δ := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn, Real.rpow_one]
    rw [h3, hlam]
    nlinarith
  have hh : h0 Δ δ ≤ δ ^ 2 * Δ ^ 2 - 1 - lam ^ 2 - Δ * lam := by
    unfold h0
    linarith
  have hr' : ((r * (Δ - r) : ℕ) : ℝ) = r * (Δ - r) := by
    rw [Nat.cast_mul, Nat.cast_sub f1.le]
  have hq0 : (0 : ℝ) ≤ r * ((Δ : ℝ) - r) := by rw [← hr']; exact Nat.cast_nonneg _
  have hmul : (Δ : ℝ) * (Δ : ℝ) ^ (1 / 2 + ε) = (Δ : ℝ) ^ (3 / 2 + ε) := by
    rw [show (3 / 2 + ε : ℝ) = 1 + (1 / 2 + ε) by ring, Real.rpow_add hn 1 (1 / 2 + ε), Real.rpow_one]
  have hη := eta0_pos (ε := ε) (δ := δ) (Δ := Δ) (by omega) hC.del_pos h₀
  -- the four bounds for `η₀`
  have b0 : 2 * eta0 Δ δ ε = min 1 (min (δ / (2 * (Δ : ℝ) ^ (3 / 2 + ε))) (min (4 / (3 * (Δ : ℝ) ^ 2) * (δ ^ 2 - 4 / Δ)) (h0 Δ δ / (Δ : ℝ) ^ 4))) := by
    unfold eta0
    ring
  have b1 : 2 * eta0 Δ δ ε ≤ δ / (2 * (Δ : ℝ) ^ (3 / 2 + ε)) := by
    rw [b0]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have b2 : 2 * eta0 Δ δ ε ≤ 4 / (3 * (Δ : ℝ) ^ 2) * (δ ^ 2 - 4 / Δ) := by
    rw [b0]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : 2 * eta0 Δ δ ε ≤ h0 Δ δ / (Δ : ℝ) ^ 4 := by
    rw [b0]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e1 : eta0 Δ δ ε < 2 * (δ / (4 * (Δ * (Δ : ℝ) ^ (1 / 2 + ε)))) := by
    rw [hmul]
    have h2 : 2 * (δ / (4 * (Δ : ℝ) ^ (3 / 2 + ε))) = δ / (2 * (Δ : ℝ) ^ (3 / 2 + ε)) := by
      field_simp
      ring
    rw [h2]
    linarith [hη.1]
  have e2 : eta0 Δ δ ε < 4 / (3 * (Δ : ℝ) ^ 2) * ((δ ^ 2 * Δ ^ 2 - lam ^ 2) / Δ ^ 2) := by
    have h2 : δ ^ 2 - 4 / Δ ≤ (δ ^ 2 * Δ ^ 2 - lam ^ 2) / Δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : (δ ^ 2 - 4 / Δ) * (Δ : ℝ) ^ 2 = δ ^ 2 * Δ ^ 2 - 4 * Δ := by
        field_simp
      rw [h3]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 / (3 * (Δ : ℝ) ^ 2) by positivity)
    linarith [hη.1]
  have e3 : eta0 Δ δ ε < (δ ^ 2 * Δ ^ 2 - 1 - lam ^ 2 - Δ * lam) / Δ ^ 4 := by
    have h2 : h0 Δ δ / (Δ : ℝ) ^ 4 ≤ (δ ^ 2 * Δ ^ 2 - 1 - lam ^ 2 - Δ * lam) / Δ ^ 4 := div_le_div_of_nonneg_right hh (by positivity)
    linarith [hη.1]
  have b4 : eta0 Δ δ ε * (Δ : ℝ) ^ 4 ≤ h0 Δ δ / 2 := by
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (Δ : ℝ) ^ 4)).mp b3
    linarith
  have hq₀ : Module.finrank (ZMod 2) (tensor CA CB) ≤ r * (Δ - r) := by rw [finrank_tensor, hC.dimB]
  have hq₁ : Module.finrank (ZMod 2) (tensor (dual CA) (dual CB)) ≤ r * (Δ - r) := by rw [finrank_tensor, f2, f3, mul_comm]
  intro U hU
  obtain ⟨c1, c2⟩ := X.shortening hX s0 s1 hq₀ hq₁ e1 e2 e3 U hU
  rw [← hS] at c2
  set m := Module.finrank (ZMod 2) (supportedIn C.space (U : Set X.Sq)) with hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hdim : (m : ℝ) ≤ (1 - tau0 Δ r δ) * U.card := by
    have h2 : (m : ℝ) * (r * (Δ - r) + h0 Δ δ / 2) ≤ r * (Δ - r) * U.card := by
      rw [← hr']
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hm0) c2
      linarith
    have h3 : 0 < 2 * ((r : ℝ) * (Δ - r)) + h0 Δ δ := by linarith
    have h4 : 1 - tau0 Δ r δ = 2 * ((r : ℝ) * (Δ - r)) / (2 * (r * (Δ - r)) + h0 Δ δ) := by
      unfold tau0
      rw [eq_div_iff h3.ne', sub_mul, one_mul, div_mul_cancel₀ _ h3.ne']
      ring
    rw [h4, div_mul_eq_mul_div, le_div_iff₀ h3]
    linarith
  obtain ⟨d1, d2, d3⟩ := correctable_entropy C hc hV U fun v hv h => by
    rw [hS] at hv h
    have h2 := logical_weight X hC hL hΔ hA hB hv h
    have h3 : (U.card : ℝ) < (bsupp v).card := by linarith
    exact_mod_cast h3
  have hχ : (chi C.space (U : Set X.Sq) : ℝ) = 2 * ((U.card : ℝ) - m) := by exact_mod_cast d2
  refine ⟨hdim, ?_, d1, fun ψ hψ hψ' => ⟨d3 ψ hψ hψ', ?_⟩⟩
  · rw [hχ]
    linarith
  · rw [d3 ψ hψ hψ']
    linarith

/-- The number of data qubits is `|G| Δ²/2`. -/
lemma card_qubits : (Fintype.card X.Sq : ℝ) = Fintype.card G * (Δ : ℝ) ^ 2 / 2 := by
  have h1 := X.card_sq
  rw [Fintype.card_fin] at h1
  have h2 : (2 : ℝ) * Fintype.card X.Sq = Fintype.card G * (Δ * Δ) := by exact_mod_cast h1
  linarith

/-- **The rate** (Theorem 17 of Leverrier and Zémor): `k ≥ (1 - 2ρ)² n`. -/
theorem code_rate (hC : ComponentCodes Δ ρ ε γ δ CA CB) (C : PauliList X.Sq) (hS : C.space = X.space CA CB) :
    (1 - 2 * ρ) ^ 2 * Fintype.card X.Sq ≤ C.k := by
  obtain ⟨f1, f2, f3⟩ := hC.facts
  have h1 := X.checks_rank CA CB
  rw [finrank_tensor, finrank_tensor, hC.dimB, f2, f3, ← hS] at h1
  set r := Module.finrank (ZMod 2) CA with hr
  have h2 : (Module.finrank (ZMod 2) C.space : ℝ) ≤ Fintype.card G * (r * (Δ - r) + (Δ - r) * r) := by
    have h3 : (Module.finrank (ZMod 2) C.space : ℝ) ≤ ((Fintype.card G * (r * (Δ - r) + (Δ - r) * r) : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub f1.le] at h3
  have h3 : (Fintype.card X.Sq : ℝ) - Module.finrank (ZMod 2) C.space ≤ C.k := by
    unfold PauliList.k
    have h4 : Fintype.card X.Sq ≤ Fintype.card X.Sq - Module.finrank (ZMod 2) C.space + Module.finrank (ZMod 2) C.space := by omega
    have h5 : (Fintype.card X.Sq : ℝ) ≤ (Fintype.card X.Sq - Module.finrank (ZMod 2) C.space : ℕ) + Module.finrank (ZMod 2) C.space := by
      exact_mod_cast h4
    linarith
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have h5 : ((1 - 2 * ρ) * Δ) ^ 2 ≤ ((Δ : ℝ) - 2 * r) ^ 2 := by
    have h6 := hC.rho_lt
    have h7 := hC.dimA_le
    have h8 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) h8) (by linarith) 2
  rw [card_qubits] at h3 ⊢
  refine le_trans ?_ h3
  have h6 : Fintype.card G * ((1 - 2 * ρ) * Δ) ^ 2 ≤ Fintype.card G * ((Δ : ℝ) - 2 * r) ^ 2 := mul_le_mul_of_nonneg_left h5 hN.le
  nlinarith

/-- **The distance** (Theorem 17 of Leverrier and Zémor): `d ≥ δ n / (4 Δ^{3/2+ε})`. -/
theorem code_distance (hC : ComponentCodes Δ ρ ε γ δ CA CB)
    (hL : Large Δ δ ((Δ : ℝ) ^ (1 / 2 - ε)) ((Δ : ℝ) ^ (1 / 2 + ε)) ((Δ : ℝ) ^ (3 / 2 - ε / 2)) ((Δ : ℝ) ^ γ)) (hΔ : 1 ≤ Δ)
    (hA : LeftBound X.a (2 * Real.sqrt ((Δ : ℝ) - 1))) (hB : RightBound X.b (2 * Real.sqrt ((Δ : ℝ) - 1)))
    (C : PauliList X.Sq) (hc : C.Commuting) (hV : C.Valid) (hS : C.space = X.space CA CB) :
    (⌈δ / (4 * (Δ : ℝ) ^ (3 / 2 + ε)) * Fintype.card X.Sq⌉₊ : ℕ∞) ≤ C.distance := by
  rw [distance_valid C hc hV]
  refine le_iInf fun v => le_iInf fun hv => ?_
  rw [hS] at hv
  have h1 := logical_weight X hC hL hΔ hA hB hv.1 hv.2
  have hn : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h2 : δ / (4 * (Δ : ℝ) ^ (3 / 2 + ε)) * Fintype.card X.Sq ≤ (bsupp v).card := by
    rw [card_qubits]
    have h3 : (Δ : ℝ) ^ (3 / 2 + ε) * (Δ : ℝ) ^ (1 / 2 - ε) = (Δ : ℝ) ^ 2 := by
      rw [← Real.rpow_add hn, show (3 / 2 + ε + (1 / 2 - ε) : ℝ) = 2 by ring]
      exact Real.rpow_two _
    have h4 : 0 < (Δ : ℝ) ^ (3 / 2 + ε) := by positivity
    have h5 : δ / (4 * (Δ : ℝ) ^ (3 / 2 + ε)) * (Fintype.card G * (Δ : ℝ) ^ 2 / 2) = δ * Fintype.card G * (Δ : ℝ) ^ (1 / 2 - ε) / 8 := by
      rw [← h3]
      field_simp
      ring
    rw [h5]
    linarith
  exact_mod_cast Nat.ceil_le.mpr h2

end Explicit

/-! ### The family over `PSL₂` -/

namespace Member

variable {p : ℕ} (M : Member p)

/-- The spectral bounds of a member. -/
lemma bounds (hp : 2 ≤ p) : LeftBound M.X.a (2 * Real.sqrt (((p + 1 : ℕ) : ℝ) - 1)) ∧ RightBound M.X.b (2 * Real.sqrt (((p + 1 : ℕ) : ℝ) - 1)) := by
  have h1 : 4 ≤ Nat.card M.F := by
    rw [Nat.card_eq_fintype_card, M.card_F]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
      _ ≤ p ^ M.j := Nat.pow_le_pow_right (by omega) M.two_lt.le
  have h2 := M.left.leftBound (perfect_PSL h1)
  have h3 := M.right.rightBound (perfect_PSL h1)
  rw [Fintype.card_fin] at h2 h3
  exact ⟨h2, h3⟩

end Member

/-- **Theorem 22: intrinsic cost and entanglement entropy of small sets.**  Fix the parameters of Theorem 17 of Leverrier and Zémor.  There
is a degree `Δ₀` such that the following holds for every odd prime power `p` with `Δ = p + 1 ≥ Δ₀` and `δ²Δ² > 1 + 4Δ + 2Δ^{3/2}`, and for all
component codes with the three conditions of that theorem: there are constants `0 < η ≤ 1` and `τ > 0` such that every member of the family
with `j > 2`, every list `C` of generators of the stabilizer group of its code, and every set `U` of at most `ηn/2` data qubits satisfy
`dim S_U ≤ (1 - τ)|U|`, `χ_U ≥ 2τ|U|`, correctability and the bound for the entropy.  The constants do not depend on `j`. -/
theorem theorem_22 {ρ ε γ δ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hγ : 1 / 2 + ε < γ) (hδ : 0 < δ) :
    ∃ Δ₀ : ℕ, ∀ p : ℕ, IsPrimePow p → Odd p → Δ₀ ≤ p + 1 →
      1 + 4 * ((p + 1 : ℕ) : ℝ) + 2 * ((p + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) < δ ^ 2 * ((p + 1 : ℕ) : ℝ) ^ 2 →
      ∀ CA CB : Submodule (ZMod 2) (Fin (p + 1) → ZMod 2), ComponentCodes (p + 1) ρ ε γ δ CA CB →
        ∃ η τ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < τ ∧ ∀ (M : Member p) (C : PauliList M.X.Sq), C.Commuting → C.Valid → C.space = M.X.space CA CB →
          VolumeLaw C η τ := by
  obtain ⟨Δ₀, h⟩ := exists_large hδ hε hε2 hγ
  refine ⟨Δ₀, fun p hp _ hΔ hh CA CB hC => ?_⟩
  have h₀ : 0 < h0 (p + 1) δ := by
    unfold h0
    linarith
  have h1 := eta0_pos (ε := ε) (Nat.succ_pos p) hδ h₀
  refine ⟨eta0 (p + 1) δ ε, tau0 (p + 1) (Module.finrank (ZMod 2) CA) δ, h1.1, h1.2, tau0_pos hC.facts.1.le h₀, fun M C hc hV hS => ?_⟩
  obtain ⟨hA, hB⟩ := M.bounds hp.two_le
  exact volume_law_explicit M.X hC (h _ hΔ) h₀ hA hB C hc hV hS

/-- **The sets of Theorem 22 lie strictly below the code distance**, for the constants of the text. -/
theorem below_distance {G : Type} [Group G] [Fintype G] [DecidableEq G] {Δ : ℕ} (X : LR G (Fin Δ) (Fin Δ)) {ρ ε γ δ : ℝ}
    {CA CB : Submodule (ZMod 2) (Fin Δ → ZMod 2)} (hC : ComponentCodes Δ ρ ε γ δ CA CB)
    (hL : Large Δ δ ((Δ : ℝ) ^ (1 / 2 - ε)) ((Δ : ℝ) ^ (1 / 2 + ε)) ((Δ : ℝ) ^ (3 / 2 - ε / 2)) ((Δ : ℝ) ^ γ)) (hΔ : 1 ≤ Δ) (h₀ : 0 < h0 Δ δ)
    (hA : LeftBound X.a (2 * Real.sqrt ((Δ : ℝ) - 1))) (hB : RightBound X.b (2 * Real.sqrt ((Δ : ℝ) - 1)))
    (C : PauliList X.Sq) (hc : C.Commuting) (hV : C.Valid) (hS : C.space = X.space CA CB) (U : Finset X.Sq)
    (hU : (U.card : ℝ) ≤ eta0 Δ δ ε * Fintype.card X.Sq / 2) : (U.card : ℕ∞) < C.distance := by
  refine lt_of_lt_of_le ?_ (code_distance X hC hL hΔ hA hB C hc hV hS)
  have hη := eta0_pos (ε := ε) (δ := δ) (Δ := Δ) (by omega) hC.del_pos h₀
  have hn : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hN : (0 : ℝ) < Fintype.card X.Sq := by
    rw [card_qubits]
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
    positivity
  have b1 : 2 * eta0 Δ δ ε ≤ δ / (2 * (Δ : ℝ) ^ (3 / 2 + ε)) := by
    unfold eta0
    have h1 := (min_le_right (1 : ℝ) (min (δ / (2 * (Δ : ℝ) ^ (3 / 2 + ε)))
      (min (4 / (3 * (Δ : ℝ) ^ 2) * (δ ^ 2 - 4 / Δ)) (h0 Δ δ / (Δ : ℝ) ^ 4)))).trans (min_le_left _ _)
    linarith
  have h1 : (U.card : ℝ) < δ / (4 * (Δ : ℝ) ^ (3 / 2 + ε)) * Fintype.card X.Sq := by
    have h2 : δ / (2 * (Δ : ℝ) ^ (3 / 2 + ε)) = 2 * (δ / (4 * (Δ : ℝ) ^ (3 / 2 + ε))) := by
      field_simp
      ring
    rw [h2] at b1
    have h3 : eta0 Δ δ ε / 2 < δ / (4 * (Δ : ℝ) ^ (3 / 2 + ε)) := by linarith [hη.1]
    have h4 := mul_lt_mul_of_pos_right h3 hN
    linarith
  exact_mod_cast Nat.lt_ceil.mpr h1

end C3.Tanner
