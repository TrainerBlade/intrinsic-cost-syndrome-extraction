import C3.New.SquareComplex

/-!
# Words of small weight can be reduced

Theorem 1 of Leverrier and Zémor (arXiv:2202.13641v3) for the two classes of vertices at once.  A word on the squares whose local views at the
vertices of one class lie in the dual tensor code `C_A ⊗ F + F ⊗ C_B`, and whose weight is a sufficiently small fraction of the number of
squares, becomes lighter when a suitable codeword of `C_A ⊗ C_B` is added at one vertex of the other class.

* `Large`: the finitely many inequalities between the degree and the parameters that the proof uses.
* `normal`: a local view of small weight is a sum of few columns in `C_A` and few rows in `C_B`.
* `local_step`: the reduction at one vertex.
* `reduction`: the theorem.
-/

set_option linter.unusedSectionVars false

namespace C3.Tanner

open Finset

/-! ### More on restrictions -/

section Restrict

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma wt_restrict_le' (A : Finset ι) (x : ι → ZMod 2) : wt (fun i : A => x i) ≤ wt x := by
  classical
  rw [wt_eq, wt_eq, ← card_map (Function.Embedding.subtype _)]
  refine card_le_card fun i hi => ?_
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩

lemma wt_restr_le' (A : Finset ι) (B : Finset κ) (x : ι × κ → ZMod 2) : wt (restr A B x) ≤ wt x := by
  classical
  rw [wt_rows, wt_rows x]
  calc ∑ i : A, wt (fun k => restr A B x (i, k)) ≤ ∑ i : A, wt fun k => x (i, k) :=
        sum_le_sum fun i _ => wt_restrict_le' B fun k => x (i, k)
    _ = ∑ i ∈ A, wt fun k => x (i, k) := sum_coe_sort A fun i => wt fun k => x (i, k)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ A)

variable {CA : Submodule (ZMod 2) (ι → ZMod 2)} {CB : Submodule (ZMod 2) (κ → ZMod 2)}

/-- **A local view of small weight** is the sum of few columns in `C_A` and few rows in `C_B`. -/
theorem normal {wr pr d : ℝ} (hR : Resistant CA CB wr pr) (hpr : 0 ≤ pr) (hA0 : CA ≠ ⊥) (hB0 : CB ≠ ⊥) (hd : 0 < d)
    (hA : ∀ x ∈ CA, x ≠ 0 → d ≤ wt x) (hB : ∀ x ∈ CB, x ≠ 0 → d ≤ wt x) {x : ι × κ → ZMod 2} (hx : x ∈ dualTensor CA CB) {W : ℝ}
    (h1 : wt x ≤ W) (h2 : W ≤ wr) (h3 : W < d * d) :
    ∃ c ∈ colCode κ CA, ∃ r ∈ rowCode ι CB, x = c + r ∧ (∀ i, (wt (fun k => c (i, k)) : ℝ) ≤ W / d) ∧ ∀ k, (wt (fun i => r (i, k)) : ℝ) ≤ W / d := by
  classical
  have e1 : ((Fintype.card ι - (univ : Finset ι).card : ℕ) : ℝ) = 0 := by rw [card_univ, Nat.sub_self, Nat.cast_zero]
  have e2 : ((Fintype.card κ - (univ : Finset κ).card : ℕ) : ℝ) = 0 := by rw [card_univ, Nat.sub_self, Nat.cast_zero]
  have hR' := hR univ univ 0 (by rw [Nat.cast_zero]; exact hpr) (by rw [card_univ, add_zero]) (by rw [card_univ, add_zero])
  have h4 : (wt (restr univ univ x) : ℝ) ≤ W := le_trans (by exact_mod_cast wt_restr_le' univ univ x) h1
  obtain ⟨A₀, B₀, h5, h6, h7⟩ := hR' _ (restr_dualTensor univ univ hx) (h4.trans h2)
  have h8 : d ≤ minDist (punct CA univ) := le_minDist (punct_ne_bot hA hA0 univ (by rw [e1]; exact hd)) fun y hy hy0 => by
    have := punct_dist hA univ hy hy0
    rwa [e1, sub_zero] at this
  have h9 : d ≤ minDist (punct CB univ) := le_minDist (punct_ne_bot hB hB0 univ (by rw [e2]; exact hd)) fun y hy hy0 => by
    have := punct_dist hB univ hy hy0
    rwa [e2, sub_zero] at this
  set A := A₀.map (Function.Embedding.subtype _) with hAdef
  set B := B₀.map (Function.Embedding.subtype _) with hBdef
  have h10 : (A.card : ℝ) ≤ W / d := by
    rw [le_div_iff₀ hd, hAdef, card_map]
    have h11 : (A₀.card : ℝ) * minDist (punct CB univ) ≤ wt (restr univ univ x) := by exact_mod_cast h5
    have h12 : (A₀.card : ℝ) * d ≤ A₀.card * minDist (punct CB univ) := mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg _)
    linarith
  have h11 : (B.card : ℝ) ≤ W / d := by
    rw [le_div_iff₀ hd, hBdef, card_map]
    have h11 : (B₀.card : ℝ) * minDist (punct CA univ) ≤ wt (restr univ univ x) := by exact_mod_cast h6
    have h12 : (B₀.card : ℝ) * d ≤ B₀.card * minDist (punct CA univ) := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg _)
    linarith
  have h12 : W / d < d := by rwa [div_lt_iff₀ hd]
  obtain ⟨c, hc, r, hr, h13, h14, h15⟩ := split hA hB hx A B (h10.trans_lt h12) (h11.trans_lt h12) fun i hi k hk => by
    refine h7 ⟨i, mem_univ i⟩ (fun h => hi ?_) ⟨k, mem_univ k⟩ fun h => hk ?_
    · exact mem_map.mpr ⟨_, h, rfl⟩
    · exact mem_map.mpr ⟨_, h, rfl⟩
  refine ⟨c, hc, r, hr, h13, fun i => le_trans ?_ h11, fun k => le_trans ?_ h10⟩
  · exact_mod_cast wt_le_card fun k hk => h14 i k hk
  · exact_mod_cast wt_le_card fun i hi => h15 i k hi

/-- **The reduction at one vertex.**  All rows and columns outside few exceptional ones are near codewords; then a word of the tensor code is
near the array. -/
theorem local_step {wr pr d s D₁ : ℝ} {n : ℕ} (hι : Fintype.card ι = n) (hκ : Fintype.card κ = n) (hR : Resistant CA CB wr pr)
    (hA0 : CA ≠ ⊥) (hB0 : CB ≠ ⊥) (hd : 0 < d) (hs : 0 ≤ s) (hA : ∀ x ∈ CA, x ≠ 0 → d ≤ wt x) (hB : ∀ x ∈ CB, x ≠ 0 → d ≤ wt x)
    (Z : ι × κ → ZMod 2) (Ae : Finset ι) (Be : Finset κ) (h1 : (Ae.card : ℝ) ≤ D₁) (h2 : (Be.card : ℝ) ≤ D₁) (h3 : D₁ ≤ pr) (h4 : D₁ ≤ d / 2)
    (hrow : ∀ i, i ∉ Ae → ∃ r ∈ CB, (wt ((fun k => Z (i, k)) + r) : ℝ) ≤ s)
    (hcol : ∀ k, k ∉ Be → ∃ c ∈ CA, (wt ((fun i => Z (i, k)) + c) : ℝ) ≤ s)
    (h5 : 2 * s * n ≤ wr) (h6 : 2 * s * n ≤ d / 2 * (d / 2) / 2) (h7 : 3 * s * n + 2 * D₁ * n < wt Z) :
    ∃ w ∈ tensor CA CB, wt (Z + w) < wt Z := by
  classical
  set p := max Ae.card Be.card with hp
  have hpD : (p : ℝ) ≤ D₁ := by
    rw [hp, Nat.cast_max]
    exact max_le h1 h2
  have hpn : p ≤ n := max_le (hι ▸ card_le_univ Ae) (hκ ▸ card_le_univ Be)
  obtain ⟨A, hA1, hA2⟩ := exists_subset_card_eq (s := Aeᶜ) (n := n - p) (by rw [card_compl, hι]; exact Nat.sub_le_sub_left (le_max_left _ _) n)
  obtain ⟨B, hB1, hB2⟩ := exists_subset_card_eq (s := Beᶜ) (n := n - p) (by rw [card_compl, hκ]; exact Nat.sub_le_sub_left (le_max_right _ _) n)
  have hR' := hR A B p (hpD.trans h3) (by rw [hA2, hι]; omega) (by rw [hB2, hκ]; omega)
  have e1 : ((Fintype.card ι - A.card : ℕ) : ℝ) = p := by rw [hA2, hι, show n - (n - p) = p by omega]
  have e2 : ((Fintype.card κ - B.card : ℕ) : ℝ) = p := by rw [hB2, hκ, show n - (n - p) = p by omega]
  have dA : ∀ y ∈ punct CA A, y ≠ 0 → d / 2 ≤ wt y := fun y hy hy0 => by
    have := punct_dist hA A hy hy0
    rw [e1] at this
    linarith
  have dB : ∀ y ∈ punct CB B, y ≠ 0 → d / 2 ≤ wt y := fun y hy hy0 => by
    have := punct_dist hB B hy hy0
    rw [e2] at this
    linarith
  have nA : punct CA A ≠ ⊥ := punct_ne_bot hA hA0 A (by rw [e1]; linarith)
  have nB : punct CB B ≠ ⊥ := punct_ne_bot hB hB0 B (by rw [e2]; linarith)
  choose! cc hcc using hcol
  choose! rr hrr using hrow
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hBn : (B.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ B).trans_eq hκ
  have hAn : (A.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ A).trans_eq hι
  have wc : (wt (restr A B Z + fun q : A × B => cc q.2 q.1) : ℝ) ≤ s * n := by
    rw [wt_cols]
    push_cast
    calc ∑ k : B, (wt (fun i : A => (restr A B Z + fun q : A × B => cc q.2 q.1) (i, k)) : ℝ) ≤ ∑ _k : B, s := by
          refine sum_le_sum fun k _ => le_trans ?_ (hcc k (mem_compl.mp (hB1 k.2))).2
          exact_mod_cast wt_restrict_le' A ((fun i => Z (i, k)) + cc k)
      _ = B.card * s := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ _ := by nlinarith
  have wr' : (wt (restr A B Z + fun q : A × B => rr q.1 q.2) : ℝ) ≤ s * n := by
    rw [wt_rows]
    push_cast
    calc ∑ i : A, (wt (fun k : B => (restr A B Z + fun q : A × B => rr q.1 q.2) (i, k)) : ℝ) ≤ ∑ _i : A, s := by
          refine sum_le_sum fun i _ => le_trans ?_ (hrr i (mem_compl.mp (hA1 i.2))).2
          exact_mod_cast wt_restrict_le' B ((fun k => Z (i, k)) + rr i)
      _ = A.card * s := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ _ := by nlinarith
  obtain ⟨t, ht, h8⟩ := near_tensor hR' nA nB (half_pos hd) (half_pos hd) dA dB (x := restr A B Z) (c := fun q => cc q.2 q.1)
    (r := fun q => rr q.1 q.2) (fun k => restrict_mem A (hcc k (mem_compl.mp (hB1 k.2))).1)
    (fun i => restrict_mem B (hrr i (mem_compl.mp (hA1 i.2))).1) (by linarith) (by linarith)
  obtain ⟨w, hw, hwt⟩ := lift A B ht
  refine ⟨w, hw, ?_⟩
  have h9 := wt_restr_le A B (Z + w)
  have h10 : restr A B (Z + w) = restr A B Z + t := by
    rw [← hwt]
    rfl
  rw [h10] at h9
  have h11 : (wt (Z + w) : ℝ) ≤ wt (restr A B Z + t) + (p * n + n * p) := by
    have h12 : (wt (Z + w) : ℝ) ≤ wt (restr A B Z + t) +
        (((Fintype.card ι - A.card : ℕ) : ℝ) * Fintype.card κ + Fintype.card ι * ((Fintype.card κ - B.card : ℕ) : ℝ)) := by exact_mod_cast h9
    rwa [e1, e2, hι, hκ] at h12
  have h12 : (wt (restr A B Z + t) : ℝ) ≤ 2 * wt (restr A B Z + fun q : A × B => cc q.2 q.1) + wt (restr A B Z + fun q : A × B => rr q.1 q.2) := by
    exact_mod_cast h8
  have h13 : (p : ℝ) * n ≤ D₁ * n := mul_le_mul_of_nonneg_right hpD hn0
  have h14 : (wt (Z + w) : ℝ) < wt Z := by nlinarith
  exact_mod_cast h14

end Restrict

/-! ### Numerical estimates -/

/-- The inequalities between the degree `Δ` and the parameters used in the proof.  Here `ν μ = Δ`, `wr` is the robustness and `pr` the
resistance to puncturing. -/
structure Large (Δ δ ν μ wr pr : ℝ) : Prop where
  hδ : 0 < δ
  hν : 15 ≤ ν
  hμ : 1 ≤ μ
  mul : ν * μ = Δ
  n1 : Δ * ν ≤ wr
  n3 : ν / δ + ν / 2 ≤ δ * Δ / 2
  n4 : 23040 * μ / δ ^ 2 ≤ pr
  n5 : 23040 * μ / δ ^ 2 ≤ δ * Δ / 2
  n6 : 2 * (ν / δ) * Δ ≤ wr
  n7 : 2 * (ν / δ) * Δ ≤ δ * Δ / 2 * (δ * Δ / 2) / 2
  n8 : 3 * (ν / δ) * Δ + 2 * (23040 * μ / δ ^ 2) * Δ < δ ^ 3 * Δ ^ 2 / 1024

lemma num_B {n N ν e σ : ℝ} (hn : 0 < n) (hN : 0 < N) (hν : 0 < ν) (he : 0 ≤ e) (hσ : 0 ≤ σ) (hA : 4 * n * σ ≤ N * ν)
    (h : n * ν * e ≤ n * n / N * e * σ + 4 * n * Real.sqrt (e * σ)) : ν ^ 2 * e ≤ 29 * σ := by
  have h1 : n * n / N * e * σ ≤ n * e * ν / 4 := by
    have h2 : n * n / N * e * σ = n * e / (4 * N) * (4 * n * σ) := by field_simp
    have h3 : n * e / (4 * N) * (N * ν) = n * e * ν / 4 := by field_simp
    rw [h2, ← h3]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  set r := Real.sqrt (e * σ) with hr
  have h2 : 0 ≤ r := Real.sqrt_nonneg _
  have h3 : r ^ 2 = e * σ := Real.sq_sqrt (mul_nonneg he hσ)
  have h4 : 3 * ν * e ≤ 16 * r := by
    have h5 : n * (3 * ν * e) ≤ n * (16 * r) := by nlinarith
    exact le_of_mul_le_mul_left h5 hn
  rcases he.eq_or_lt with h5 | h5
  · rw [← h5]
    nlinarith
  have h6 : (3 * ν * e) ^ 2 ≤ (16 * r) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  have h7 : e * (9 * ν ^ 2 * e) ≤ e * (256 * σ) := by nlinarith
  have h8 := le_of_mul_le_mul_left h7 h5
  nlinarith

lemma num_C {n N ν δ θ σ lam : ℝ} (hn : 0 < n) (hN : 0 < N) (hδ : 0 < δ) (hθ : 0 ≤ θ) (hσ : 0 ≤ σ)
    (hl : lam ^ 2 ≤ 4 * n) (hA : 4 * n * σ ≤ N * ν) (h3 : ν / δ + ν / 2 ≤ δ * n / 2)
    (h : (δ * n - ν / δ) * θ ≤ (n + n) / N * θ * σ + 2 * lam * Real.sqrt (θ * σ)) : δ ^ 2 * n * θ ≤ 64 * σ := by
  have h1 : (n + n) / N * θ * σ ≤ ν / 2 * θ := by
    have h2 : (n + n) / N * θ * σ = θ / (2 * N) * (4 * n * σ) := by field_simp; ring
    have h4 : θ / (2 * N) * (N * ν) = ν / 2 * θ := by field_simp
    rw [h2, ← h4]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  set r := Real.sqrt (θ * σ) with hr
  have h2 : 0 ≤ r := Real.sqrt_nonneg _
  have h4 : r ^ 2 = θ * σ := Real.sq_sqrt (mul_nonneg hθ hσ)
  have h5 : δ * n * θ ≤ 4 * lam * r := by nlinarith
  rcases hθ.eq_or_lt with h6 | h6
  · rw [← h6]
    nlinarith
  have h7 : (δ * n * θ) ^ 2 ≤ (4 * lam * r) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
  have h8 : (4 * lam * r) ^ 2 ≤ 64 * n * (θ * σ) := by
    have h9 : (4 * lam * r) ^ 2 = 16 * lam ^ 2 * (θ * σ) := by rw [← h4]; ring
    rw [h9]
    have h10 : 0 ≤ θ * σ := mul_nonneg hθ hσ
    nlinarith
  have h9 : n * θ * (δ ^ 2 * n * θ) ≤ n * θ * (64 * σ) := by nlinarith
  exact le_of_mul_le_mul_left h9 (by positivity)

lemma num_F {n N ν μ θ σ e lam E : ℝ} (hn : 0 < n) (hN : 0 < N) (hν : 15 ≤ ν) (hμ : 1 ≤ μ) (hm : ν * μ = n) (hθ : 0 ≤ θ)
    (he : 0 ≤ e) (hl0 : 0 ≤ lam) (hl : lam ^ 2 ≤ 4 * n) (hA : 4 * n * σ ≤ N * ν) (hB : ν ^ 2 * e ≤ 29 * σ) (hD : σ ≤ 4 * n * θ)
    (h : E ≤ (n + n) / N * θ * e + 2 * lam * Real.sqrt (θ * e)) : E ≤ 45 * μ * θ := by
  have hν0 : 0 < ν := by linarith
  have h1 : (n + n) / N * θ * e ≤ θ := by
    have h2 : 2 * n * e ≤ N := by
      have h3 : ν ^ 2 * (2 * n * e) ≤ ν ^ 2 * N := by
        have h4 : ν ^ 2 * (2 * n * e) ≤ 29 / 2 * (N * ν) := by nlinarith
        have h5 : 29 / 2 * (N * ν) ≤ ν ^ 2 * N := by nlinarith [mul_pos hN hν0]
        linarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    have h3 : (n + n) / N * θ * e = θ * (2 * n * e / N) := by ring
    rw [h3]
    have h4 : 2 * n * e / N ≤ 1 := by rwa [div_le_one hN]
    nlinarith
  set r := Real.sqrt (θ * e) with hr
  have h2 : 0 ≤ r := Real.sqrt_nonneg _
  have h3 : r ^ 2 = θ * e := Real.sq_sqrt (mul_nonneg hθ he)
  have h4 : 2 * lam * r ≤ 44 * μ * θ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    have h5 : (2 * lam * r) ^ 2 = 4 * lam ^ 2 * (θ * e) := by rw [← h3]; ring
    rw [h5]
    have h6 : 0 ≤ θ * e := mul_nonneg hθ he
    have h7 : 4 * lam ^ 2 * (θ * e) ≤ 16 * n * (θ * e) := by nlinarith
    have h8 : ν ^ 2 * e ≤ 116 * n * θ := by nlinarith
    have h9 : ν ^ 2 * (16 * n * (θ * e)) ≤ ν ^ 2 * ((44 * μ * θ) ^ 2) := by
      have h10 : ν ^ 2 * (16 * n * (θ * e)) = 16 * n * θ * (ν ^ 2 * e) := by ring
      have h11 : ν ^ 2 * ((44 * μ * θ) ^ 2) = 1936 * n ^ 2 * θ ^ 2 := by rw [← hm]; ring
      rw [h10, h11]
      have h12 : 16 * n * θ * (ν ^ 2 * e) ≤ 16 * n * θ * (116 * n * θ) := mul_le_mul_of_nonneg_left h8 (by positivity)
      nlinarith [mul_nonneg (mul_nonneg hn.le hθ) (mul_nonneg hn.le hθ)]
    exact h7.trans (le_of_mul_le_mul_left h9 (by positivity))
  nlinarith

/-- **All conditions hold for large degree**, with the exponents of Theorem 17 of Leverrier and Zémor. -/
theorem exists_large {δ ε γ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε2 : ε < 1 / 2) (hγ : 1 / 2 + ε < γ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Large n δ ((n : ℝ) ^ (1 / 2 - ε)) ((n : ℝ) ^ (1 / 2 + ε)) ((n : ℝ) ^ (3 / 2 - ε / 2)) ((n : ℝ) ^ γ) := by
  set K : ℝ := 15 + (2 / δ ^ 2 + 1 / δ) + 46080 / δ ^ 3 + 16 / δ ^ 3 + 1024 * (3 / δ + 46080 / δ ^ 2) / δ ^ 3 with hK
  have t1 := (tendsto_rpow_atTop (show 0 < 1 / 2 - ε by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have t2 := (tendsto_rpow_atTop (show 0 < ε / 2 by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have t3 := (tendsto_rpow_atTop (show 0 < γ - (1 / 2 + ε) by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((t1.eventually_gt_atTop K).and ((t2.eventually_ge_atTop (2 / δ)).and ((t3.eventually_ge_atTop (23040 / δ ^ 2)).and (Filter.eventually_ge_atTop 1))))
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN₀ n hn
  simp only [Function.comp_apply] at h1 h2 h3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h4
  have hn0 : (0 : ℝ) < n := by linarith
  set ν := (n : ℝ) ^ (1 / 2 - ε) with hν
  set μ := (n : ℝ) ^ (1 / 2 + ε) with hμ
  have e1 : ν * μ = n := by
    rw [hν, hμ, ← Real.rpow_add hn0, show 1 / 2 - ε + (1 / 2 + ε) = 1 by ring, Real.rpow_one]
  have e2 : ν ≤ μ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have e3 : (n : ℝ) ^ (3 / 2 - ε / 2) = n * ν * (n : ℝ) ^ (ε / 2) := by
    rw [hν]
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
    congr 1
    ring
  have e4 : (n : ℝ) ^ γ = μ * (n : ℝ) ^ (γ - (1 / 2 + ε)) := by
    rw [hμ, ← Real.rpow_add hn0]
    congr 1
    ring
  have p1 : 0 < 2 / δ ^ 2 + 1 / δ := by positivity
  have p2 : 0 < 46080 / δ ^ 3 := by positivity
  have p3 : 0 < 16 / δ ^ 3 := by positivity
  have p4 : 0 < 1024 * (3 / δ + 46080 / δ ^ 2) / δ ^ 3 := by positivity
  have hν0 : 0 < ν := Real.rpow_pos_of_pos hn0 _
  have hμ0 : 0 < μ := Real.rpow_pos_of_pos hn0 _
  have hν15 : 15 ≤ ν := by linarith
  have q1 : 2 / δ ^ 2 + 1 / δ ≤ μ := by linarith
  have q2 : 46080 / δ ^ 3 ≤ ν := by linarith
  have q3 : 16 / δ ^ 3 ≤ μ := by linarith
  have q4 : 1024 * (3 / δ + 46080 / δ ^ 2) / δ ^ 3 < ν := by linarith
  have hδ3 : 0 < δ ^ 3 := by positivity
  refine ⟨hδ, hν15, Real.one_le_rpow hn1 (by linarith), e1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e3]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn1 (by linarith))
  · rw [← e1]
    have h5 : ν / δ + ν / 2 = δ / 2 * ν * (2 / δ ^ 2 + 1 / δ) := by field_simp
    have h6 : δ * (ν * μ) / 2 = δ / 2 * ν * μ := by ring
    rw [h5, h6]
    exact mul_le_mul_of_nonneg_left q1 (by positivity)
  · rw [e4]
    have h5 : 23040 * μ / δ ^ 2 = μ * (23040 / δ ^ 2) := by ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left h3 hμ0.le
  · rw [← e1]
    have h5 : 23040 * μ / δ ^ 2 = δ / 2 * μ * (46080 / δ ^ 3) := by field_simp; ring
    have h6 : δ * (ν * μ) / 2 = δ / 2 * μ * ν := by ring
    rw [h5, h6]
    exact mul_le_mul_of_nonneg_left q2 (by positivity)
  · rw [e3]
    have h5 : 2 * (ν / δ) * n = n * ν * (2 / δ) := by ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · have h5 : 2 * (ν / δ) * n = δ ^ 2 * n * ν / 8 * (16 / δ ^ 3) := by
      field_simp
      norm_num
    have h6 : δ * n / 2 * (δ * n / 2) / 2 = δ ^ 2 * n * ν / 8 * μ := by
      nth_rewrite 2 [← e1]
      ring
    rw [h5, h6]
    exact mul_le_mul_of_nonneg_left q3 (by positivity)
  · have h5 : 3 * (ν / δ) * n + 2 * (23040 * μ / δ ^ 2) * n ≤ δ ^ 3 * n * μ / 1024 * (1024 * (3 / δ + 46080 / δ ^ 2) / δ ^ 3) := by
      have h6 : δ ^ 3 * n * μ / 1024 * (1024 * (3 / δ + 46080 / δ ^ 2) / δ ^ 3) = 3 * (μ / δ) * n + 2 * (23040 * μ / δ ^ 2) * n := by
        field_simp
        ring
      rw [h6]
      have h7 : ν / δ ≤ μ / δ := div_le_div_of_nonneg_right e2 hδ.le
      nlinarith
    have h6 : δ ^ 3 * (n : ℝ) ^ 2 / 1024 = δ ^ 3 * n * μ / 1024 * ν := by
      rw [sq]
      nth_rewrite 2 [← e1]
      ring
    rw [h6]
    exact h5.trans_lt (mul_lt_mul_of_pos_left q4 (by positivity))

/-! ### The theorem -/

section Main

variable {G ι κ : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype ι] [Fintype κ] (X : LR G ι κ)
variable {CA : Submodule (ZMod 2) (ι → ZMod 2)} {CB : Submodule (ZMod 2) (κ → ZMod 2)}

set_option maxHeartbeats 2000000 in
/-- **Reduction of the weight** (Theorem 1 of Leverrier and Zémor).  Here `lam ≤ 2√Δ` is a bound for both Cayley graphs, all nonzero codewords
of `C_A` and `C_B` have weight at least `δΔ`, and the weight of `x` is at most `δ ν |G| / 8`. -/
theorem reduction {n : ℕ} (hι : Fintype.card ι = n) (hκ : Fintype.card κ = n) {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ^ 2 ≤ 4 * n)
    (hLa : LeftBound X.a lam) (hLb : RightBound X.b lam) (hA0 : CA ≠ ⊥) (hB0 : CB ≠ ⊥) {δ ν μ wr pr : ℝ}
    (hA : ∀ x ∈ CA, x ≠ 0 → δ * n ≤ wt x) (hB : ∀ x ∈ CB, x ≠ 0 → δ * n ≤ wt x) (hR : Resistant CA CB wr pr) (hL : Large n δ ν μ wr pr)
    (c : Fin 2) {x : X.Sq → ZMod 2} (hx : ∀ g, X.view (c + 1) x g ∈ dualTensor CA CB) (h0 : x ≠ 0)
    (hs : 8 * (wt x : ℝ) ≤ δ * Fintype.card G * ν) : ∃ g, ∃ w ∈ tensor CA CB, wt (X.view c x g + w) < wt (X.view c x g) := by
  classical
  obtain ⟨hδ, hν, hμ, hmul, n1, n3, n4, n5, n6, n7, n8⟩ := hL
  have hν0 : 0 < ν := by linarith
  have hμ0 : 0 < μ := by linarith
  have hn : (0 : ℝ) < n := by rw [← hmul]; positivity
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hd : 0 < δ * n := mul_pos hδ hn
  have hsν : 0 < ν / δ := div_pos hν0 hδ
  have hsd : ν / δ < δ * n := by linarith
  have hWd : (n * ν : ℝ) / (δ * n) = ν / δ := by field_simp
  have hW2 : (n * ν : ℝ) < δ * n * (δ * n) := by
    have h1 := (div_lt_iff₀ hδ).mp hsd
    nlinarith
  have hpr : 0 ≤ pr := le_trans (by positivity) n4
  set Y := X.view (c + 1) x with hY
  set Z := X.view c x with hZ
  -- the three sets of vertices of the first class
  set S := univ.filter (fun g => Y g ≠ 0) with hS
  set Se := univ.filter (fun g => (n * ν : ℝ) < wt (Y g)) with hSe
  set Nn := univ.filter (fun g => Y g ≠ 0 ∧ (wt (Y g) : ℝ) ≤ n * ν) with hNn
  have hcard : (S.card : ℝ) = Nn.card + Se.card := by
    have h1 : S = Nn ∪ Se := by
      ext g
      simp only [hS, hNn, hSe, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        rcases le_or_gt (wt (Y g) : ℝ) (n * ν) with h2 | h2
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr h2
      · rintro (h | h)
        · exact h.1
        · intro h2
          rw [h2, wt_zero, Nat.cast_zero] at h
          nlinarith
    have h2 : Disjoint Nn Se := by
      rw [disjoint_left]
      intro g h3 h4
      exact absurd (mem_filter.mp h3).2.2 (not_le.mpr (mem_filter.mp h4).2)
    rw [h1, card_union_of_disjoint h2]
    push_cast
    rfl
  -- (A) the set `S` is small
  have hAA : 4 * (n : ℝ) * S.card ≤ Fintype.card G * ν := by
    have h1 : (S.card : ℝ) * (δ * n) ≤ 2 * wt x := by
      have h2 : ∑ g ∈ S, wt (Y g) ≤ 2 * wt x := by
        rw [← X.sum_wt_view (c + 1) x]
        exact sum_le_sum_of_subset (subset_univ S)
      have h3 : (S.card : ℝ) * (δ * n) ≤ ∑ g ∈ S, (wt (Y g) : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun g hg => wt_dualTensor hA hB (hx g) (mem_filter.mp hg).2
      exact h3.trans (by exact_mod_cast h2)
    have h2 : δ * (4 * n * S.card) ≤ δ * (Fintype.card G * ν) := by nlinarith
    exact le_of_mul_le_mul_left h2 hδ
  -- (B) few exceptional vertices
  have hBB : ν ^ 2 * Se.card ≤ 29 * S.card := by
    refine num_B hn hN hν0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAA ?_
    have h1 : (n * ν : ℝ) * Se.card ≤ ∑ g ∈ Se, (wt (Y g) : ℝ) := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun g hg => (mem_filter.mp hg).2.le
    have h2 : ∑ g ∈ Se, wt (Y g) ≤ ∑ g ∈ Se, (univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∈ S).card := by
      refine sum_le_sum fun g _ => ?_
      rw [wt_eq]
      refine card_le_card fun p hp => ?_
      rw [mem_filter] at hp ⊢
      refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, Function.ne_iff.mpr ⟨(X.ia p.1, X.ib p.2), ?_⟩⟩⟩
      have h3 := X.view_opp (c + 1) x g p.1 p.2
      rw [← hY] at h3
      rw [← h3]
      exact hp.2
    have h3 := mixing_square hLa hLb Se S
    rw [hι, hκ] at h3
    have h4 : lam ^ 2 * Real.sqrt (Se.card * S.card) ≤ 4 * n * Real.sqrt (Se.card * S.card) := mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _)
    have h5 : (∑ g ∈ Se, (wt (Y g) : ℝ)) ≤ ((∑ g ∈ Se, (univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∈ S).card : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  -- decomposition of the normal vertices
  have hnorm : ∀ g, (wt (Y g) : ℝ) ≤ n * ν → ∃ c' ∈ colCode κ CA, ∃ r' ∈ rowCode ι CB, Y g = c' + r' ∧
      (∀ i, (wt (fun k => c' (i, k)) : ℝ) ≤ ν / δ) ∧ ∀ k, (wt (fun i => r' (i, k)) : ℝ) ≤ ν / δ := by
    intro g hg
    have h1 := normal hR hpr hA0 hB0 hd hA hB (hx g) hg n1 hW2
    rwa [hWd] at h1
  -- heavy sides at the vertices of the second class
  set HR : G → Finset ι := fun t => univ.filter fun i => X.a i * t ∈ Nn ∧ δ * n - ν / δ ≤ wt fun k => Z t (i, k) with hHR
  set HC : G → Finset κ := fun t => univ.filter fun k => t * X.b k ∈ Nn ∧ δ * n - ν / δ ≤ wt fun i => Z t (i, k) with hHC
  set hh : G → ℕ := fun t => (HR t).card + (HC t).card with hhh
  set T := univ.filter (fun t => 0 < hh t) with hT
  have hrowZ : ∀ t i, (fun k => Z t (i, k)) = fun k => Y (X.a i * t) (X.ia i, k) := fun t i => funext fun k => X.view_row c x t i k
  have hcolZ : ∀ t k, (fun i => Z t (i, k)) = fun i => Y (t * X.b k) (i, X.ib k) := fun t k => funext fun i => X.view_col c x t i k
  have hsum : Nn.card ≤ ∑ t ∈ T, hh t := by
    have h1 : ∑ t ∈ T, hh t = ∑ t, hh t := by
      refine sum_subset (subset_univ T) fun t _ ht => ?_
      by_contra h2
      exact ht (mem_filter.mpr ⟨mem_univ t, Nat.pos_of_ne_zero h2⟩)
    have h2 : ∑ t, (HR t).card = ∑ g, ∑ i, if g ∈ Nn ∧ δ * n - ν / δ ≤ wt (fun k => Y g (i, k)) then 1 else 0 := by
      rw [← X.sum_rows fun g i => if g ∈ Nn ∧ δ * n - ν / δ ≤ wt (fun k => Y g (i, k)) then 1 else 0]
      refine sum_congr rfl fun t _ => ?_
      rw [hHR, card_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [hrowZ]
    have h3 : ∑ t, (HC t).card = ∑ g, ∑ k, if g ∈ Nn ∧ δ * n - ν / δ ≤ wt (fun i => Y g (i, k)) then 1 else 0 := by
      rw [← X.sum_cols fun g k => if g ∈ Nn ∧ δ * n - ν / δ ≤ wt (fun i => Y g (i, k)) then 1 else 0]
      refine sum_congr rfl fun t _ => ?_
      rw [hHC, card_filter]
      refine sum_congr rfl fun k _ => ?_
      rw [hcolZ]
    rw [h1, hhh, sum_add_distrib, h2, h3, ← sum_add_distrib, card_eq_sum_ones, ← sum_filter_add_sum_filter_not univ (· ∈ Nn)]
    refine le_trans ?_ (Nat.le_add_right _ _)
    rw [filter_mem_eq_inter, univ_inter]
    refine sum_le_sum fun g hg => ?_
    obtain ⟨-, h4, h5⟩ := mem_filter.mp hg
    obtain ⟨c', hc', r', hr', h6, h7, h8⟩ := hnorm g h5
    by_cases h9 : c' = 0
    · have h10 : r' ≠ 0 := by
        rintro rfl
        exact h4 (by rw [h6, h9, add_zero])
      obtain ⟨⟨i, k⟩, h11⟩ := Function.ne_iff.mp h10
      have h12 := hB _ (hr' i) (Function.ne_iff.mpr ⟨k, h11⟩)
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
      have h13 : (fun k => Y g (i, k)) = fun k => r' (i, k) := funext fun k => by
        rw [h6, h9, zero_add]
      have h14 : δ * n - ν / δ ≤ wt fun k => Y g (i, k) := by
        rw [h13]
        linarith
      rw [if_pos ⟨hg, h14⟩]
    · obtain ⟨⟨i, k⟩, h11⟩ := Function.ne_iff.mp h9
      have h12 := hA _ (hc' k) (Function.ne_iff.mpr ⟨i, h11⟩)
      refine le_trans ?_ (Nat.le_add_left _ _)
      refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ k))
      have h13 : wt (fun i => c' (i, k)) ≤ wt (fun i => Y g (i, k)) + wt (fun i => r' (i, k)) := by
        rw [h6]
        exact wt_le_add (fun i => c' (i, k)) fun i => r' (i, k)
      have h14 : (wt (fun i => c' (i, k)) : ℝ) ≤ wt (fun i => Y g (i, k)) + wt (fun i => r' (i, k)) := by exact_mod_cast h13
      have h15 : δ * n - ν / δ ≤ wt fun i => Y g (i, k) := by linarith [h8 k]
      rw [if_pos ⟨hg, h15⟩]
  -- every vertex of `T` has many neighbors in `S`
  have hmemS : ∀ t i k, Z t (i, k) ≠ 0 → X.a i * t ∈ S ∧ t * X.b k ∈ S := by
    intro t i k h
    constructor
    · refine mem_filter.mpr ⟨mem_univ _, Function.ne_iff.mpr ⟨(X.ia i, k), ?_⟩⟩
      have h1 := X.view_row c x t i k
      rw [← hY, ← hZ] at h1
      rw [← h1]
      exact h
    · refine mem_filter.mpr ⟨mem_univ _, Function.ne_iff.mpr ⟨(i, X.ib k), ?_⟩⟩
      have h1 := X.view_col c x t i k
      rw [← hY, ← hZ] at h1
      rw [← h1]
      exact h
  have hCC : δ ^ 2 * n * T.card ≤ 64 * S.card := by
    refine num_C hn hN hδ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl hAA n3 ?_
    have h1 := mixing_cup hl0 hLa hLb T S
    rw [hι, hκ] at h1
    refine le_trans ?_ h1
    push_cast
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun t ht => ?_
    have h2 : 0 < (HR t).card + (HC t).card := (mem_filter.mp ht).2
    rcases Nat.eq_zero_or_pos (HR t).card with h3 | h3
    · obtain ⟨k, hk⟩ := card_pos.mp (by omega : 0 < (HC t).card)
      refine (mem_filter.mp hk).2.2.trans ?_
      refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _))
      rw [wt_eq]
      exact_mod_cast card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i, (hmemS t i k (mem_filter.mp hi).2).1⟩
    · obtain ⟨i, hi⟩ := card_pos.mp h3
      refine (mem_filter.mp hi).2.2.trans ?_
      refine le_trans ?_ (le_add_of_nonneg_left (Nat.cast_nonneg _))
      rw [wt_eq]
      exact_mod_cast card_le_card fun k hk => mem_filter.mpr ⟨mem_univ k, (hmemS t i k (mem_filter.mp hk).2).2⟩
  -- the averages over `T`
  have hSpos : (0 : ℝ) < S.card := by
    have h1 : S.Nonempty := by
      by_contra h2
      rw [not_nonempty_iff_eq_empty] at h2
      refine h0 (X.eq_zero_of_view (c + 1) fun g => ?_)
      by_contra h3
      have h4 : g ∈ S := mem_filter.mpr ⟨mem_univ g, h3⟩
      rw [h2] at h4
      exact absurd h4 (notMem_empty g)
    exact_mod_cast h1.card_pos
  have hSe2 : 2 * (Se.card : ℝ) ≤ S.card := by
    have h1 : (225 : ℝ) ≤ ν ^ 2 := by nlinarith
    have h2 : (0 : ℝ) ≤ Se.card := Nat.cast_nonneg _
    nlinarith
  have hsum' : (S.card : ℝ) / 2 ≤ ∑ t ∈ T, (hh t : ℝ) := by
    have h1 : (Nn.card : ℝ) ≤ ∑ t ∈ T, (hh t : ℝ) := by exact_mod_cast hsum
    linarith
  have hhle : ∀ t, (hh t : ℝ) ≤ 2 * n := by
    intro t
    have h1 : hh t ≤ n + n := Nat.add_le_add (hι ▸ card_le_univ _) (hκ ▸ card_le_univ _)
    have h2 : (hh t : ℝ) ≤ n + n := by exact_mod_cast h1
    linarith
  have hDD : (S.card : ℝ) ≤ 4 * n * T.card := by
    have h1 : ∑ t ∈ T, (hh t : ℝ) ≤ T.card * (2 * n) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun t _ => hhle t
    nlinarith
  have hTpos : (0 : ℝ) < T.card := by
    by_contra h1
    have h2 : (T.card : ℝ) = 0 := le_antisymm (not_lt.mp h1) (Nat.cast_nonneg _)
    rw [h2, mul_zero] at hDD
    linarith
  set ee : G → ℕ := fun t => (univ.filter fun i => X.a i * t ∈ Se).card + (univ.filter fun k => t * X.b k ∈ Se).card with hee
  have hFF : ∑ t ∈ T, (ee t : ℝ) ≤ 45 * μ * T.card := by
    refine num_F hn hN hν hμ hmul hTpos.le (Nat.cast_nonneg _) hl0 hl hAA hBB hDD ?_
    have h1 := mixing_cup hl0 hLa hLb T Se
    rw [hι, hκ] at h1
    refine le_trans (le_of_eq ?_) h1
    push_cast [hee]
    rfl
  -- a vertex with many heavy sides and few exceptional neighbors
  set l := δ ^ 2 * n / (11520 * μ) with hl'
  have hlpos : 0 < l := by positivity
  obtain ⟨t, htT, ht⟩ : ∃ t ∈ T, δ ^ 2 * n / 256 ≤ hh t - l * ee t := by
    refine exists_le_of_sum_le (card_pos.mp (by exact_mod_cast hTpos)) ?_
    rw [sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum]
    have h1 : l * ∑ t ∈ T, (ee t : ℝ) ≤ l * (45 * μ * T.card) := mul_le_mul_of_nonneg_left hFF hlpos.le
    have h2 : l * (45 * μ * T.card) = δ ^ 2 * n / 256 * T.card := by
      rw [hl']
      field_simp
      ring
    nlinarith
  have ht1 : δ ^ 2 * n / 256 ≤ hh t := by
    have : 0 ≤ l * ee t := mul_nonneg hlpos.le (Nat.cast_nonneg _)
    linarith
  have ht2 : (ee t : ℝ) ≤ 23040 * μ / δ ^ 2 := by
    have h1 : l * ee t ≤ 2 * n := by
      have h2 : 0 ≤ δ ^ 2 * n / 256 := by positivity
      linarith [hhle t]
    have h2 : l * (23040 * μ / δ ^ 2) = 2 * n := by
      rw [hl']
      field_simp
      ring
    rw [← h2] at h1
    exact le_of_mul_le_mul_left h1 hlpos
  have h1 : ((univ.filter fun i => X.a i * t ∈ Se).card : ℝ) ≤ 23040 * μ / δ ^ 2 := le_trans (by exact_mod_cast Nat.le_add_right _ _) ht2
  have h2 : ((univ.filter fun k => t * X.b k ∈ Se).card : ℝ) ≤ 23040 * μ / δ ^ 2 := le_trans (by exact_mod_cast Nat.le_add_left _ _) ht2
  refine ⟨t, local_step hι hκ hR hA0 hB0 hd hsν.le hA hB (Z t) _ _ h1 h2 n4 n5 ?_ ?_ n6 n7 ?_⟩
  · intro i hi
    have h3 : (wt (Y (X.a i * t)) : ℝ) ≤ n * ν := by
      by_contra h4
      exact hi (mem_filter.mpr ⟨mem_univ i, mem_filter.mpr ⟨mem_univ _, not_le.mp h4⟩⟩)
    obtain ⟨c', hc', r', hr', h6, h7, h8⟩ := hnorm _ h3
    refine ⟨_, hr' (X.ia i), ?_⟩
    have h9 : ((fun k => Z t (i, k)) + fun k => r' (X.ia i, k)) = fun k => c' (X.ia i, k) := by
      rw [hrowZ, h6]
      exact word_add_cancel (fun k => c' (X.ia i, k)) fun k => r' (X.ia i, k)
    rw [h9]
    exact h7 _
  · intro k hk
    have h3 : (wt (Y (t * X.b k)) : ℝ) ≤ n * ν := by
      by_contra h4
      exact hk (mem_filter.mpr ⟨mem_univ k, mem_filter.mpr ⟨mem_univ _, not_le.mp h4⟩⟩)
    obtain ⟨c', hc', r', hr', h6, h7, h8⟩ := hnorm _ h3
    refine ⟨_, hc' (X.ib k), ?_⟩
    have h9 : ((fun i => Z t (i, k)) + fun i => c' (i, X.ib k)) = fun i => r' (i, X.ib k) := by
      rw [hcolZ, h6, add_comm c' r']
      exact word_add_cancel (fun i => r' (i, X.ib k)) fun i => c' (i, X.ib k)
    rw [h9]
    exact h8 _
  · refine n8.trans_le ?_
    have h3 : ((HR t).card : ℝ) * (δ * n - ν / δ) ≤ wt (Z t) := by
      rw [wt_rows (Z t), ← nsmul_eq_mul, ← sum_const]
      push_cast
      refine (sum_le_sum fun i hi => (mem_filter.mp hi).2.2).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    have h4 : ((HC t).card : ℝ) * (δ * n - ν / δ) ≤ wt (Z t) := by
      rw [wt_cols (Z t), ← nsmul_eq_mul, ← sum_const]
      push_cast
      refine (sum_le_sum fun k hk => (mem_filter.mp hk).2.2).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    have h5 : (hh t : ℝ) = (HR t).card + (HC t).card := by
      rw [hhh]
      push_cast
      rfl
    have h6 : δ * n / 2 ≤ δ * n - ν / δ := by linarith
    have h7 : δ ^ 2 * n / 256 * (δ * n / 2) ≤ hh t * (δ * n - ν / δ) := mul_le_mul ht1 h6 (by positivity) (Nat.cast_nonneg _)
    rw [h5] at h7
    nlinarith

end Main

end C3.Tanner
