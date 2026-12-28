import C3.New.InterleavedCounts
import C3.New.Postprocess
import C3.New.EdgeCover

/-!
# Another generating set can need fewer layers

Six pairs of data qubits carry the operators `P_i`, the product of `Z` on the pair `i`.  The given checks are
`G_1 = (-1)^{ε_1} P_1` and `G_i = (-1)^{ε_i} P_1 P_i` for `i > 1`.  All six checks act on both data qubits of
the first pair, so every circuit with a CNOT gate on every edge of the Tanner graph has at least six layers of
CNOT gates.  On the same Tanner graph a circuit measures the six operators `P_i` instead, with two layers of
CNOT gates, one layer of preparations and one layer of measurements.  From the outcomes `t_i` it returns
`m_1 = ε_1 + t_1` and `m_i = ε_i + t_1 + t_i`.  It is an exact circuit for the given checks.

`pair_example` proves this for any number `n + 1` of pairs, and `six_checks` is the case of six pairs.
The pairs are numbered from zero.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

section Pairs

variable (n : ℕ)

/-- The support of `P_i`. -/
def pairRow (i : Fin (n + 1)) (q : Fin (n + 1) × Fin 2) : ZMod 2 := if q.1 = i then 1 else 0

/-- The support of `G_i`. -/
def givenRow (i : Fin (n + 1)) (q : Fin (n + 1) × Fin 2) : ZMod 2 :=
  if i = 0 then pairRow n 0 q else pairRow n 0 q + pairRow n i q

/-- **The given checks** `G_i` with the signs `ε`. -/
def givenChecks (ε : Fin (n + 1) → ZMod 2) : PauliList (Fin (n + 1) × Fin 2) :=
  cssCode (fun _ => true) (givenRow n) ε

/-- The operators `P_i`. -/
def pairChecks : PauliList (Fin (n + 1) × Fin 2) := cssCode (fun _ => true) (pairRow n) 0

/-- **The returned syndrome** in terms of the outcomes `t`. -/
def syndromeMap (ε t : Fin (n + 1) → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  fun i => if i = 0 then ε 0 + t 0 else ε i + t 0 + t i

lemma zcode_commuting {D : Type} [Fintype D] [DecidableEq D] {r : ℕ} (H : Fin r → D → ZMod 2)
    (σ : Fin r → ZMod 2) : (cssCode (fun _ => true) H σ).Commuting :=
  css_commuting _ _ _ fun _ _ h => absurd h (by simp)

/-- The syndrome map is a bijection. -/
lemma syndromeMap_bijective (ε : Fin (n + 1) → ZMod 2) : Function.Bijective (syndromeMap n ε) := by
  refine (Finite.injective_iff_bijective).mp fun t t' h => ?_
  have h0 : t 0 = t' 0 := by
    have := congrFun h 0
    simpa [syndromeMap] using this
  funext i
  by_cases hi : i = 0
  · rw [hi, h0]
  · have := congrFun h i
    simpa [syndromeMap, hi, h0] using this

/-- The two layers: the first data qubit of every pair, then the second. -/
def pairSchedule : Schedule (pairRow n) 2 where
  time _ q := q.2
  check_inj := fun j q q' h h' ht => by
    unfold pairRow at h h'
    have h1 : q.1 = j := by by_contra hc; exact h (if_neg hc)
    have h2 : q'.1 = j := by by_contra hc; exact h' (if_neg hc)
    exact Prod.ext (h1.trans h2.symm) ht
  data_inj := fun q j j' h h' _ => by
    unfold pairRow at h h'
    have h1 : q.1 = j := by by_contra hc; exact h (if_neg hc)
    have h2 : q.1 = j' := by by_contra hc; exact h' (if_neg hc)
    exact h1.symm.trans h2

/-- The check qubit of `G_i` is adjacent to both data qubits of the pair `i`. -/
def pairSites (ε : Fin (n + 1) → ZMod 2) :
    CheckSites (tanner (givenChecks n ε)) (tannerPos (givenChecks n ε)) (pairRow n) where
  anc := ⟨Sum.inr, Sum.inr_injective⟩
  anc_ne _ _ := fun h => by cases h
  adj j q h := ⟨1, by
    unfold pairRow at h
    have h1 : q.1 = j := by by_contra hc; exact h (if_neg hc)
    change (if (1 : Fin 2) = 1 then givenRow n j q else 0) ≠ 0
    rw [if_pos rfl]
    unfold givenRow pairRow
    by_cases hj : j = 0
    · simp [hj, h1]
    · simp [hj, h1]⟩

/-- **Two layers of CNOT gates instead of one for each check.** -/
structure PairExample (ε : Fin (n + 1) → ZMod 2) : Prop where
  /-- All given checks act on both data qubits of the first pair. -/
  all_act : ∀ (i : Fin (n + 1)) (b : Fin 2), givenRow n i (0, b) ≠ 0
  /-- Every circuit with a CNOT gate on every edge of the Tanner graph needs one layer for each check. -/
  lower : ∀ {R : Type} (c : HwCircuit (tanner (givenChecks n ε)) (tannerPos (givenChecks n ε)) R),
    EveryEdge (tanner (givenChecks n ε)) c → n + 1 ≤ c.worstLayersWith QOp.IsCNOT
  /-- A circuit that measures the operators `P_i` returns the given syndrome after two layers. -/
  circuit : ∃ (c₀ c : HwCircuit (tanner (givenChecks n ε)) (tannerPos (givenChecks n ε))
      (Fin (n + 1) → ZMod 2)),
    c₀.IsExact (pairChecks n) ∧ c = recast (syndromeMap n ε) c₀ ∧ c.IsExact (givenChecks n ε) ∧
    c.AllPrims ProgramGate ∧ CountsPreparation c ∧
    c.worstLayersWith QOp.IsCNOT = 2 ∧ c.T2 = 2 ∧ c.depth = 4

theorem pair_example (ε : Fin (n + 1) → ZMod 2) : PairExample n ε := by
  classical
  have hact : ∀ (i : Fin (n + 1)) (b : Fin 2), givenRow n i (0, b) ≠ 0 := by
    intro i b
    unfold givenRow pairRow
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, Ne.symm hi]
  refine ⟨hact, fun c hc => ?_, ?_⟩
  · have h1 := degree_le_cnot_layers (tanner (givenChecks n ε)) c hc (Sum.inl (0, 0))
    refine le_trans ?_ h1
    have h2 : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
    refine h2.ge.trans ?_
    refine Finset.card_le_card_of_injOn (fun i => Sum.inr i) (fun i _ => ?_)
      fun i _ i' _ h => Sum.inr_injective h
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, 1, ?_⟩
    change (if (1 : Fin 2) = 1 then givenRow n i (0, 0) else 0) ≠ 0
    rw [if_pos rfl]
    exact hact i 0
  · set S := pairSchedule n
    let kind : Fin (n + 1) → Bool := fun _ => true
    let c₀ := S.circuit kind (pairSites n ε) (codingOf _) 0
    have hB : (pairChecks n).Commuting := zcode_commuting _ _
    have hC : (givenChecks n ε).Commuting := zcode_commuting _ _
    have hbal : S.Balanced kind := fun g _ hg _ => absurd hg (by simp [kind])
    have hex₀ : c₀.IsExact (pairChecks n) := S.exact_of_balanced kind (pairSites n ε) (codingOf _) 0 hB hbal
    obtain ⟨a1, a2, -⟩ := S.counts kind (pairSites n ε) (codingOf _) 0 (Nat.succ_pos n)
    obtain ⟨a3, a4, a5⟩ := S.counts_eq kind (pairSites n ε) (codingOf _) 0 (Nat.succ_pos n)
      fun t => ⟨0, (0, t), by simp [pairRow], rfl⟩
    obtain ⟨b1, b2, b3⟩ := recast_counts (syndromeMap n ε) c₀
    obtain ⟨b4, b5⟩ := recast_ops (syndromeMap n ε) c₀
    refine ⟨c₀, _, hex₀, rfl, ?_, b4 _ a1, b5 a2, (b3 _).trans a3, b2.trans a4, b1.trans a5⟩
    refine exact_of_prop _ hC _ fun β' => ?_
    obtain ⟨β, rfl⟩ := (recastTraj (syndromeMap n ε) c₀).surjective β'
    obtain ⟨z, hz⟩ := CheckP10.t35_K_prop _ hB c₀ hex₀ β
    obtain ⟨K, hK⟩ : ∃ K : Matrix (Fin (n + 1) × Fin 2 → Fin 2) (Fin (n + 1) × Fin 2 → Fin 2) ℂ,
      K = c₀.K β := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1) → ZMod 2, t = c₀.report β := ⟨_, rfl⟩
    have hrep : (recast (syndromeMap n ε) c₀).report (recastTraj (syndromeMap n ε) c₀ β) =
        syndromeMap n ε t := by rw [ht]; exact recast_report _ c₀ β
    have hKz : K = z • (cssCode kind (pairRow n) 0).proj t := by rw [hK, ht]; exact hz
    suffices h : ∃ z : ℂ, K = z • (cssCode kind (givenRow n) ε).proj (syndromeMap n ε t) by
      obtain ⟨z', hz'⟩ := h
      exact ⟨z', (recast_K (syndromeMap n ε) c₀ β).trans (hK.symm.trans (hz'.trans
        (congrArg (fun s => z' • (givenChecks n ε).proj s) hrep.symm)))⟩
    have hne : ∀ x y, K x y ≠ 0 → (cssCode kind (pairRow n) 0).proj t x y ≠ 0 := fun x y h h' => h (by
      rw [hKz, Matrix.smul_apply, h', smul_zero])
    have hsupp : ∀ i x y, K x y ≠ 0 → dt (mb (pairRow n i)) x = t i := fun i x y h => by
      have h1 := proj_supp kind (pairRow n) 0 hB t i rfl x y (hne x y h)
      rwa [Pi.zero_apply, add_zero] at h1
    refine eq_smul_proj kind (givenRow n) ε hC _ K (fun j hj => absurd hj (by simp [kind]))
      (fun j _ x y h => ?_) (fun g hg x y => ?_) fun g _ x y h => ?_
    · have h0 := hsupp 0 x y h
      have hj := hsupp j x y h
      have e1 := CharTwo.add_self_eq_zero (ε j)
      by_cases hj0 : j = 0
      · subst hj0
        have h2 : givenRow n 0 = pairRow n 0 := by funext q; simp [givenRow]
        rw [h2, h0]
        simp only [syndromeMap, if_pos]
        linear_combination -e1
      · have h2 : givenRow n j = pairRow n 0 + pairRow n j := by
          funext q; simp [givenRow, hj0]
        rw [h2]
        have h3 : dt (mb (pairRow n 0 + pairRow n j)) x = dt (mb (pairRow n 0)) x +
            dt (mb (pairRow n j)) x := by
          rw [dt_mb, dt_mb, dt_mb, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q _ => by rw [Pi.add_apply]; ring
        rw [h3, h0, hj]
        simp only [syndromeMap, if_neg hj0]
        linear_combination -e1
    · have hp : ∀ i, ∑ q, pairRow n i q * g q = 0 := by
        have h0 : ∑ q, pairRow n 0 q * g q = 0 := by
          have := hg 0 rfl
          simpa [givenRow] using this
        intro i
        by_cases hi : i = 0
        · rw [hi]; exact h0
        · have h1 := hg i rfl
          simp only [givenRow, if_neg hi, add_mul, Finset.sum_add_distrib] at h1
          rwa [h0, zero_add] at h1
      rw [hKz, Matrix.smul_apply, Matrix.smul_apply,
        proj_flip kind (pairRow n) 0 t g (fun i _ => hp i) x y]
    · exact proj_diag kind (pairRow n) 0 t g (fun j hj => absurd hj (by simp [kind])) x y (hne x y h)

/-- **The example with six checks**: six pairs of data qubits, at least six layers of CNOT gates for a
circuit with a CNOT gate on every edge, and an exact circuit on the same Tanner graph with two layers of CNOT
gates, one layer of preparations and one layer of measurements. -/
theorem six_checks (ε : Fin 6 → ZMod 2) : PairExample 5 ε := pair_example 5 ε

end Pairs

end C3
