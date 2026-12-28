import C3.New.Reduction
import C3.New.SmallSets
import C3.New.CutFormulas
import C3.New.SignedLists
import C3.New.AnnulusTheorem

/-!
# Quantum Tanner codes and the volume law

The data qubits are the squares of a left-right Cayley complex `X` on two copies of a finite group.  The stabilizer space is the direct sum of
the words represented by codewords of `C_A ⊗ C_B` at the vertices of the class `0` (X parts) and of the words represented by codewords of
`C_A^⊥ ⊗ C_B^⊥` at the vertices of the class `1` (Z parts).

* `space CA CB`, `space_isotropic`; `mem_dual_gen`: the dual of a space of represented words is a Tanner code.
* `Spectral`, `Side`: the conditions on the two Cayley graphs and on the component codes that the proof uses.
* `represent`: a word of small weight of the classical Tanner code is represented by local codewords at no more vertices than its weight.
* `small_commuting`: a Pauli operator of small weight that commutes with all stabilizers is a stabilizer.
* `finrank_supportedIn`: the dimension of the stabilizers supported on `U` is the sum of both parts.
* `shortening`: the bound `dim S_U ≤ q/(q + g) |U|` for every `η` below the three bounds of the text.
* `volume_law`: correctability, dimension, intrinsic cost and entropy for every list of generators.
-/

set_option linter.unusedSectionVars false

namespace C3.Tanner

open Finset IntrinsicCutCost Matrix

lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

namespace LR

variable {G ι κ : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype ι] [Fintype κ] (X : LR G ι κ)

/-! ### The stabilizer space -/

/-- The stabilizer space: X parts from `C_A ⊗ C_B` at the class `0`, Z parts from `C_A^⊥ ⊗ C_B^⊥` at the class `1`. -/
noncomputable def space (CA : Submodule (ZMod 2) (ι → ZMod 2)) (CB : Submodule (ZMod 2) (κ → ZMod 2)) : Submodule (ZMod 2) (BinVec X.Sq) where
  carrier := {v | (fun q => v (q, 0)) ∈ X.gen 0 (tensor CA CB) ∧ (fun q => v (q, 1)) ∈ X.gen 1 (tensor (dual CA) (dual CB))}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' := fun hv hw => ⟨Submodule.add_mem _ hv.1 hw.1, Submodule.add_mem _ hv.2 hw.2⟩
  smul_mem' := fun a _ hv => ⟨Submodule.smul_mem _ a hv.1, Submodule.smul_mem _ a hv.2⟩

variable {CA : Submodule (ZMod 2) (ι → ZMod 2)} {CB : Submodule (ZMod 2) (κ → ZMod 2)}

lemma mem_space {v : BinVec X.Sq} :
    v ∈ X.space CA CB ↔ (fun q => v (q, 0)) ∈ X.gen 0 (tensor CA CB) ∧ (fun q => v (q, 1)) ∈ X.gen 1 (tensor (dual CA) (dual CB)) := Iff.rfl

/-- **The dual of a space of represented words is the classical Tanner code** of the dual local code. -/
theorem mem_dual_gen (c : Fin 2) {L : Submodule (ZMod 2) (ι × κ → ZMod 2)} {x : X.Sq → ZMod 2} :
    x ∈ dual (X.gen c L) ↔ ∀ g, X.view c x g ∈ dual L := by
  constructor
  · intro h g w hw
    have h1 := h (X.syn c (Pi.single g w)) ⟨_, fun g' => by
      by_cases hg : g' = g
      · subst hg
        rw [Pi.single_eq_same]
        exact hw
      · rw [Pi.single_eq_of_ne hg]
        exact L.zero_mem, rfl⟩
    have h2 := X.sum_mul_syn c x (Pi.single g w)
    rw [sum_eq_single g (fun g' _ hg => by
      rw [Pi.single_eq_of_ne hg]
      exact sum_eq_zero fun p _ => mul_zero _) fun h => absurd (mem_univ g) h, Pi.single_eq_same] at h2
    have h3 : ∑ q, x q * X.syn c (Pi.single g w) q = 0 := by
      rw [← h1]
      exact sum_congr rfl fun q _ => mul_comm _ _
    rw [h3] at h2
    rw [h2]
    exact sum_congr rfl fun p _ => mul_comm _ _
  · rintro h y ⟨s, hs, rfl⟩
    have h1 := X.sum_mul_syn c x s
    have h2 : ∑ g, ∑ p, X.view c x g p * s g p = 0 := sum_eq_zero fun g _ => by
      rw [← h g (s g) (hs g)]
      exact sum_congr rfl fun p _ => mul_comm _ _
    rw [h2] at h1
    rw [← h1]
    exact sum_congr rfl fun q _ => mul_comm _ _

/-- The words represented at one class are orthogonal to those represented at the other class by the dual component codes. -/
lemma gen_le_dual : X.gen 0 (tensor CA CB) ≤ dual (X.gen 1 (tensor (dual CA) (dual CB))) := by
  rintro x ⟨s, hs, rfl⟩
  rw [mem_dual_gen, dual_tensor]
  exact X.view_mem_dualTensor 0 hs

/-- **The stabilizer space is isotropic**, so it defines a CSS code. -/
theorem space_isotropic : IsIsotropic (X.space CA CB) := by
  intro v hv w hw
  unfold symp
  rw [sum_add_distrib]
  have h1 : ∑ q, v (q, 0) * w (q, 1) = 0 := by
    rw [← X.gen_le_dual hv.1 _ hw.2]
    exact sum_congr rfl fun q _ => mul_comm _ _
  have h2 : ∑ q, v (q, 1) * w (q, 0) = 0 := X.gen_le_dual hw.1 _ hv.2
  rw [h1, h2, add_zero]

/-- **The stabilizers supported on `U`** split into both parts. -/
theorem finrank_supportedIn (U : Finset X.Sq) : Module.finrank (ZMod 2) (supportedIn (X.space CA CB) (U : Set X.Sq)) =
    Module.finrank (ZMod 2) (inU (X.gen 0 (tensor CA CB)) U) + Module.finrank (ZMod 2) (inU (X.gen 1 (tensor (dual CA) (dual CB))) U) := by
  let f : supportedIn (X.space CA CB) (U : Set X.Sq) →ₗ[ZMod 2] inU (X.gen 0 (tensor CA CB)) U × inU (X.gen 1 (tensor (dual CA) (dual CB))) U :=
    { toFun := fun v => (⟨fun q => v.1 (q, 0), v.2.1.1, fun q hq => v.2.2 q (fun h => hq (mem_coe.mp h)) 0⟩,
        ⟨fun q => v.1 (q, 1), v.2.1.2, fun q hq => v.2.2 q (fun h => hq (mem_coe.mp h)) 1⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
      refine Subtype.ext (funext fun p => ?_)
      obtain ⟨q, i⟩ := p
      have h1 := congrFun (congrArg Subtype.val (congrArg Prod.fst h)) q
      have h2 := congrFun (congrArg Subtype.val (congrArg Prod.snd h)) q
      rcases fin2_cases i with rfl | rfl
      · exact h1
      · exact h2
    · rintro ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
      exact ⟨⟨fun p => if p.2 = 0 then x p.1 else z p.1, ⟨hx.1, hz.1⟩, fun q hq i => by
        rcases fin2_cases i with rfl | rfl
        · exact hx.2 q fun h => hq (mem_coe.mpr h)
        · exact hz.2 q fun h => hq (mem_coe.mpr h)⟩, rfl⟩
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_prod]

/-! ### Representations of words of small weight -/

/-- The conditions on the complex: both sides have the degree `n`, and both Cayley graphs have the spectral bound `lam ≤ 2√n`. -/
structure Spectral (n : ℕ) (lam : ℝ) : Prop where
  hι : Fintype.card ι = n
  hκ : Fintype.card κ = n
  l0 : 0 ≤ lam
  l1 : lam ^ 2 ≤ 4 * n
  La : LeftBound X.a lam
  Lb : RightBound X.b lam

end LR

/-- The conditions on one pair of component codes: distances at least `δ n`, robustness `wr` with resistance `pr` to puncturing, and the
inequalities between the parameters. -/
structure Side {ι κ : Type} [Fintype ι] [Fintype κ] (n : ℕ) (δ ν μ wr pr : ℝ) (CA : Submodule (ZMod 2) (ι → ZMod 2))
    (CB : Submodule (ZMod 2) (κ → ZMod 2)) : Prop where
  A0 : CA ≠ ⊥
  B0 : CB ≠ ⊥
  dA : ∀ x ∈ CA, x ≠ 0 → δ * n ≤ wt x
  dB : ∀ x ∈ CB, x ≠ 0 → δ * n ≤ wt x
  res : Resistant CA CB wr pr
  large : Large n δ ν μ wr pr

namespace LR

variable {G ι κ : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype ι] [Fintype κ] (X : LR G ι κ)
variable {CA : Submodule (ZMod 2) (ι → ZMod 2)} {CB : Submodule (ZMod 2) (κ → ZMod 2)} {n : ℕ} {lam δ ν μ wr pr : ℝ}

/-- **Representations with few vertices.**  A word of small weight whose local views at one class lie in the dual tensor code is represented by
codewords of `C_A ⊗ C_B` at no more vertices of the other class than its weight. -/
theorem represent (hX : X.Spectral n lam) (hD : Side n δ ν μ wr pr CA CB) (c : Fin 2) : ∀ (m : ℕ) (x : X.Sq → ZMod 2), wt x = m →
    (∀ g, X.view (c + 1) x g ∈ dualTensor CA CB) → 8 * (wt x : ℝ) ≤ δ * Fintype.card G * ν →
      ∃ s : G → ι × κ → ZMod 2, (∀ g, s g ∈ tensor CA CB) ∧ X.syn c s = x ∧ (used s).card ≤ wt x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hm hx hs
    by_cases h0 : x = 0
    · refine ⟨0, fun _ => Submodule.zero_mem _, by rw [map_zero, h0], ?_⟩
      have h1 : used (0 : G → ι × κ → ZMod 2) = ∅ := by
        ext g
        rw [mem_used]
        simp
      rw [h1]
      exact Nat.zero_le _
    obtain ⟨g, w, hw, h1⟩ := reduction X hX.hι hX.hκ hX.l0 hX.l1 hX.La hX.Lb hD.A0 hD.B0 hD.dA hD.dB hD.res hD.large c hx h0 hs
    have h2 := X.wt_spread c x g w
    have h3 : wt (x + X.spread c g w) < wt x := by omega
    have hsing : ∀ g', (Pi.single g w : G → ι × κ → ZMod 2) g' ∈ tensor CA CB := by
      intro g'
      by_cases hg : g' = g
      · subst hg
        rw [Pi.single_eq_same]
        exact hw
      · rw [Pi.single_eq_of_ne hg]
        exact Submodule.zero_mem _
    obtain ⟨s, h4, h5, h6⟩ := ih _ (hm ▸ h3) (x + X.spread c g w) rfl
      (fun g' => by
        rw [view_add]
        exact Submodule.add_mem _ (hx g') (X.view_mem_dualTensor c hsing g'))
      (le_trans (by
        have h7 : (wt (x + X.spread c g w) : ℝ) ≤ wt x := by exact_mod_cast h3.le
        linarith) hs)
    refine ⟨s + Pi.single g w, fun g' => Submodule.add_mem _ (h4 g') (hsing g'), ?_, ?_⟩
    · rw [map_add, h5]
      exact word_add_cancel x _
    · refine (card_le_card (used_add _ _)).trans ((card_union_le _ _).trans ?_)
      have h7 : (used (Pi.single g w : G → ι × κ → ZMod 2)).card ≤ 1 := by
        refine (card_le_card (t := {g}) fun g' hg' => ?_).trans (card_singleton g).le
        rw [mem_singleton]
        by_contra h8
        exact mem_used.mp hg' (Pi.single_eq_of_ne h8 _)
      omega

/-- Represented words supported on a small set have a representation with few vertices. -/
lemma hasRep (hX : X.Spectral n lam) (hD : Side n δ ν μ wr pr CA CB) (c : Fin 2) (U : Finset X.Sq)
    (hU : 8 * (U.card : ℝ) ≤ δ * Fintype.card G * ν) : X.HasRep c (tensor CA CB) U := by
  rintro x ⟨⟨s, hs, rfl⟩, h1⟩
  have h2 : wt (X.syn c s) ≤ U.card := wt_le_card h1
  have h3 : (wt (X.syn c s) : ℝ) ≤ U.card := by exact_mod_cast h2
  obtain ⟨t, h4, h5, h6⟩ := X.represent hX hD c _ _ rfl (X.view_mem_dualTensor c hs) (by linarith)
  exact ⟨t, h4, h5, h6.trans h2⟩

/-- **The distance.**  A Pauli operator of small weight that commutes with all stabilizers is a stabilizer. -/
theorem small_commuting (hX : X.Spectral n lam) (h₀ : Side n δ ν μ wr pr CA CB) (h₁ : Side n δ ν μ wr pr (dual CA) (dual CB))
    {v : BinVec X.Sq} (hv : ∀ w ∈ X.space CA CB, symp v w = 0) (hs : 8 * ((bsupp v).card : ℝ) ≤ δ * Fintype.card G * ν) :
    v ∈ X.space CA CB := by
  have hwt : ∀ i : Fin 2, 8 * (wt (fun q => v (q, i)) : ℝ) ≤ δ * Fintype.card G * ν := by
    intro i
    have h1 : wt (fun q => v (q, i)) ≤ (bsupp v).card := wt_le_card fun q hq => by
      by_contra h2
      refine hq (mem_filter.mpr ⟨mem_univ q, ?_⟩)
      rcases fin2_cases i with rfl | rfl
      · exact Or.inl h2
      · exact Or.inr h2
    have h2 : (wt (fun q => v (q, i)) : ℝ) ≤ (bsupp v).card := by exact_mod_cast h1
    linarith
  constructor
  · have h1 : (fun q => v (q, 0)) ∈ dual (X.gen 1 (tensor (dual CA) (dual CB))) := by
      intro z hz
      have h2 := hv (fun p => if p.2 = 1 then z p.1 else 0) ⟨Submodule.zero_mem _, hz⟩
      rw [← h2]
      refine sum_congr rfl fun q _ => ?_
      change z q * v (q, 0) = v (q, 0) * z q + v (q, 1) * 0
      ring
    rw [mem_dual_gen, dual_tensor] at h1
    obtain ⟨s, h2, h3, -⟩ := X.represent hX h₀ 0 _ _ rfl h1 (hwt 0)
    exact ⟨s, h2, h3⟩
  · have h1 : (fun q => v (q, 1)) ∈ dual (X.gen 0 (tensor CA CB)) := by
      intro z hz
      have h2 := hv (fun p => if p.2 = 0 then z p.1 else 0) ⟨hz, Submodule.zero_mem _⟩
      rw [← h2]
      refine sum_congr rfl fun q _ => ?_
      change z q * v (q, 1) = v (q, 0) * 0 + v (q, 1) * z q
      ring
    have h2 : dual (tensor CA CB) = dualTensor (dual CA) (dual CB) := by rw [← dual_tensor, dual_dual, dual_dual]
    rw [mem_dual_gen, h2] at h1
    obtain ⟨s, h3, h4, -⟩ := X.represent hX h₁ 1 _ _ rfl h1 (hwt 1)
    exact ⟨s, h3, h4⟩

/-! ### The dimension bound -/

/-- **The bound on the dimension** for a general fraction `η` (Eq. (D.14)).  The three conditions on `η` are those of the text:
`η < 2κ` with `κ = δ/(4 n μ)`, `η < 4 (ℓ - lam²)/(3 n⁴)` and `η < h/n⁴` with `ℓ = δ² n²` and `h = ℓ - 1 - lam² - n lam`. -/
theorem shortening (hX : X.Spectral n lam) (h₀ : Side n δ ν μ wr pr CA CB) (h₁ : Side n δ ν μ wr pr (dual CA) (dual CB)) {q : ℕ}
    (hq₀ : Module.finrank (ZMod 2) (tensor CA CB) ≤ q) (hq₁ : Module.finrank (ZMod 2) (tensor (dual CA) (dual CB)) ≤ q) {η : ℝ}
    (e1 : η < 2 * (δ / (4 * (n * μ)))) (e2 : η < 4 / (3 * (n : ℝ) ^ 2) * ((δ ^ 2 * n ^ 2 - lam ^ 2) / n ^ 2))
    (e3 : η < (δ ^ 2 * n ^ 2 - 1 - lam ^ 2 - n * lam) / n ^ 4) (U : Finset X.Sq) (hU : (U.card : ℝ) ≤ η * Fintype.card X.Sq / 2) :
    8 * (U.card : ℝ) ≤ δ * Fintype.card G * ν ∧
      (Module.finrank (ZMod 2) (supportedIn (X.space CA CB) (U : Set X.Sq)) : ℝ) *
        (q + (δ ^ 2 * n ^ 2 - 1 - lam ^ 2 - n * lam - η * n ^ 4)) ≤ q * U.card := by
  obtain ⟨hδ, hν, hμ, hmul, -, -, -, -, -, -, -⟩ := h₀.large
  have hν0 : 0 < ν := by linarith
  have hμ0 : 0 < μ := by linarith
  have hn : (0 : ℝ) < n := by rw [← hmul]; positivity
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hsq : (Fintype.card X.Sq : ℝ) = Fintype.card G * n ^ 2 / 2 := by
    have h1 := X.card_sq
    rw [hX.hι, hX.hκ] at h1
    have h2 : (2 : ℝ) * Fintype.card X.Sq = Fintype.card G * (n * n) := by exact_mod_cast h1
    linarith
  rw [hsq] at hU
  have hN2 : 0 < (Fintype.card G : ℝ) * n ^ 2 := by positivity
  have a1 : 8 * (U.card : ℝ) ≤ δ * Fintype.card G * ν := by
    have h1 : η * (Fintype.card G * n ^ 2) ≤ 2 * (δ / (4 * (n * μ))) * (Fintype.card G * n ^ 2) := mul_le_mul_of_nonneg_right e1.le hN2.le
    have h2 : 2 * (δ / (4 * (n * μ))) * (Fintype.card G * n ^ 2) = δ * Fintype.card G * ν / 2 := by
      have h3 : (n : ℝ) ^ 2 = n * (ν * μ) := by rw [hmul]; ring
      rw [h3]
      field_simp
      ring
    linarith
  have a2 : 3 * (n * n : ℝ) * U.card < (δ ^ 2 * n ^ 2 - lam ^ 2) * Fintype.card G := by
    have h1 : η * (3 / 4 * (n : ℝ) ^ 4 * Fintype.card G) <
        4 / (3 * (n : ℝ) ^ 2) * ((δ ^ 2 * n ^ 2 - lam ^ 2) / n ^ 2) * (3 / 4 * (n : ℝ) ^ 4 * Fintype.card G) :=
      mul_lt_mul_of_pos_right e2 (by positivity)
    have h2 : 4 / (3 * (n : ℝ) ^ 2) * ((δ ^ 2 * n ^ 2 - lam ^ 2) / n ^ 2) * (3 / 4 * (n : ℝ) ^ 4 * Fintype.card G) =
        (δ ^ 2 * n ^ 2 - lam ^ 2) * Fintype.card G := by
      field_simp
    have h3 : 3 * (n * n : ℝ) * U.card ≤ 3 * (n * n : ℝ) * (η * (Fintype.card G * n ^ 2 / 2) / 2) := mul_le_mul_of_nonneg_left hU (by positivity)
    have h4 : 3 * (n * n : ℝ) * (η * (Fintype.card G * n ^ 2 / 2) / 2) = η * (3 / 4 * (n : ℝ) ^ 4 * Fintype.card G) := by ring
    linarith
  have a3 : (n * n : ℝ) / Fintype.card G * (4 * U.card) ≤ η * n ^ 4 := by
    have h1 : (n * n : ℝ) / Fintype.card G * (4 * U.card) ≤ (n * n : ℝ) / Fintype.card G * (4 * (η * (Fintype.card G * n ^ 2 / 2) / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine h1.trans (le_of_eq ?_)
    field_simp
    ring
  have a4 : 0 ≤ δ ^ 2 * (n : ℝ) ^ 2 - 1 - lam ^ 2 - n * lam - η * n ^ 4 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 4)).mp e3
    linarith
  refine ⟨a1, ?_⟩
  have hdn : 0 ≤ δ * (n : ℝ) := by positivity
  have hℓ : δ * (n : ℝ) * (δ * n) = δ ^ 2 * n ^ 2 := by ring
  have h1 := X.dim_bound hX.hι hX.hκ hX.l0 hX.La hX.Lb (L₀ := tensor CA CB) (L₁ := tensor (dual CA) (dual CB)) (ℓ := δ ^ 2 * n ^ 2)
    (fun x hx h0 => by rw [← hℓ]; exact wt_tensor hdn h₀.dA h₀.dB hx h0) (fun x hx h0 => by rw [← hℓ]; exact wt_tensor hdn h₁.dA h₁.dB hx h0)
    hq₀ hq₁ U (X.hasRep hX h₀ 0 U a1) (X.hasRep hX h₁ 1 U a1) a2 a4 (by linarith)
  rw [finrank_supportedIn]
  push_cast
  exact h1

end LR

/-! ### Lists with relations -/

section Lists

variable {D : Type} [Fintype D] [DecidableEq D]

/-- A valid list has the same code space as some list of independent generators of the same binary space. -/
lemma exists_indep_valid (B : PauliList D) (hB : B.Commuting) (hV : B.Valid) :
    ∃ C : PauliList D, C.Commuting ∧ C.Indep ∧ C.space = B.space ∧ C.proj 0 = B.proj 0 := by
  obtain ⟨C, hI, hS⟩ := exists_indep_list B
  have hC : C.Commuting := commuting_of_space hB hS
  obtain ⟨M, d, -, -, h1, h2, -⟩ := list_change C hC hI B hS.symm
  have h3 : ∃ s, affine M d s = 0 := by
    by_contra h4
    push Not at h4
    exact hV (h2 0 h4)
  obtain ⟨s, hs⟩ := h3
  refine ⟨shiftSign C s, hC, hI, hS, ?_⟩
  have h5 := shiftSign_proj C s 0
  rw [zero_add, ← h1 s, hs] at h5
  exact h5

/-- The conclusions of Lemma 6 for a correctable set and a list with relations. -/
theorem correctable_entropy (B : PauliList D) (hB : B.Commuting) (hV : B.Valid) (U : Finset D)
    (h : ∀ v : BinVec D, (∀ w ∈ B.space, symp v w = 0) → v ∉ B.space → U.card < (bsupp v).card) :
    B.Correctable U ∧ (chi B.space (U : Set D) : ℤ) = 2 * ((U.card : ℤ) - Module.finrank (ZMod 2) (supportedIn B.space (U : Set D))) ∧
      ∀ ψ : (D → Fin 2) → ℂ, ∑ x, ‖ψ x‖ ^ 2 = 1 → B.proj 0 *ᵥ ψ = ψ →
        vnEntropy (ptrace U (Matrix.vecMulVec ψ (star ψ))) = (U.card : ℝ) - Module.finrank (ZMod 2) (supportedIn B.space (U : Set D)) := by
  obtain ⟨C, hC, hI, hS, hP⟩ := exists_indep_valid B hB hV
  have h1 : ((U.card : ℕ∞)) < C.distance := by
    rw [IntrinsicCost.Audit.distance_eq_symplectic hC hI]
    have h2 : ((U.card + 1 : ℕ) : ℕ∞) ≤ ⨅ (v : BinVec D) (_ : (∀ j, symp v (C.bin j) = 0) ∧ v ∉ C.space), ((bsupp v).card : ℕ∞) := by
      refine le_iInf fun v => le_iInf fun hv => ?_
      rw [Annulus.symp_span, hS] at hv
      exact_mod_cast h v hv.1 hv.2
    refine lt_of_lt_of_le ?_ h2
    exact_mod_cast Nat.lt_succ_self _
  obtain ⟨-, h2, -, h3⟩ := mutual_information C hC hI U
  have h4 := h2 h1
  obtain ⟨-, h5, h6⟩ := h3 h4
  rw [hS] at h5
  refine ⟨fun ρ σ hρ hσ => h4 ρ σ ?_ ?_, h5, fun ψ hψ hψ' => ?_⟩
  · exact ⟨hρ.1, by rw [hP]; exact hρ.2⟩
  · exact ⟨hσ.1, by rw [hP]; exact hσ.2⟩
  · rw [(h6 ψ hψ (by rw [hP]; exact hψ')).2, hS]
    have h7 : (chi B.space (U : Set D) : ℝ) = 2 * ((U.card : ℝ) - Module.finrank (ZMod 2) (supportedIn B.space (U : Set D))) := by exact_mod_cast h5
    rw [h7]
    ring

end Lists

end C3.Tanner
