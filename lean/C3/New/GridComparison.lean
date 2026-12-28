import C3.New.RowHgp45
import C3.New.RowHgp58
import C3.New.RowGrid45
import C3.New.RowGrid58
import C3.New.Theorem18

/-!
# The two hypergraph product codes on the grid and on their Tanner graphs

`GridComparison ℓ σ tT dT tG dG` collects the comparison of the text after Theorem 18 and the intervals of the
Supplemental Material for the code with `ℓ = 6` or `ℓ = 7`:

* an exact circuit on the Tanner graph has `T₂ = tT` and depth `dT`,
* an exact circuit on the grid with attached qubits has `T₂ = tG` and depth `dG`,
* the least `T₂` on the grid for two-qubit Kraus operators of operator Schmidt rank at most two lies between
  `11` and `tG`, and the least depth for CNOT gates, CZ gates and two-qubit Pauli measurements, with ancilla
  preparation counted, lies between `13` and `dG`.

`comparison_45` and `comparison_58` are the two cases.  `strict_45` compares the 45-qubit code for arbitrary
two-qubit operations: `T₂ ≤ 6` on the 81-site Tanner graph and `T₂ ≥ 7` on the 162-site grid.  For the depth
the bound on the grid is eight, which equals the depth of the circuit on the Tanner graph.  For the 58-qubit
code the bound `T₂ ≥ 7` on the grid does not exceed the value eight of the circuit on the Tanner graph, so this
file makes no such comparison for it.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

section Minimum

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (G : SimpleGraph V) (pos : D ↪ V)
  (C : PauliList D)

/-- The least number of layers with a two-qubit operation of the exact circuits with the property `P`. -/
noncomputable def leastT2 (P : HwCircuit G pos (Fin C.r → ZMod 2) → Prop) : ℕ :=
  sInf {t | ∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C ∧ P c ∧ c.T2 = t}

/-- The least depth of the exact circuits with the property `P`. -/
noncomputable def leastDepth (P : HwCircuit G pos (Fin C.r → ZMod 2) → Prop) : ℕ :=
  sInf {t | ∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C ∧ P c ∧ c.depth = t}

variable {G pos C}

lemma leastT2_mem {P : HwCircuit G pos (Fin C.r → ZMod 2) → Prop} {a b : ℕ}
    (h : ∀ c, c.IsExact C → P c → a ≤ c.T2) (hb : ∃ c, c.IsExact C ∧ P c ∧ c.T2 = b) :
    leastT2 G pos C P ∈ Set.Icc a b := by
  have hne : {t | ∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C ∧ P c ∧ c.T2 = t}.Nonempty := ⟨b, hb⟩
  obtain ⟨c, h1, h2, h3⟩ := Nat.sInf_mem hne
  refine ⟨?_, Nat.sInf_le hb⟩
  unfold leastT2
  rw [← h3]
  exact h c h1 h2

lemma leastDepth_mem {P : HwCircuit G pos (Fin C.r → ZMod 2) → Prop} {a b : ℕ}
    (h : ∀ c, c.IsExact C → P c → a ≤ c.depth) (hb : ∃ c, c.IsExact C ∧ P c ∧ c.depth = b) :
    leastDepth G pos C P ∈ Set.Icc a b := by
  have hne : {t | ∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C ∧ P c ∧ c.depth = t}.Nonempty := ⟨b, hb⟩
  obtain ⟨c, h1, h2, h3⟩ := Nat.sInf_mem hne
  refine ⟨?_, Nat.sInf_le hb⟩
  unfold leastDepth
  rw [← h3]
  exact h c h1 h2

end Minimum

/-- Every two-qubit operation has Kraus operators of operator Schmidt rank at most two. -/
def RankTwoKraus {V D R : Type} [Fintype V] [DecidableEq V] [Fintype D] {G : SimpleGraph V} {pos : D ↪ V}
    (c : HwCircuit G pos R) : Prop := c.AllPrims fun p => p.IsTwoQubit → RankLE 2 p

/-- The two-qubit operations are CNOT gates, CZ gates and projective measurements of single two-qubit Pauli
operators, and every ancilla qubit is prepared before its first two-qubit operation. -/
def NamedPrepared {V D R : Type} [Fintype V] [DecidableEq V] [Fintype D] {G : SimpleGraph V} {pos : D ↪ V}
    (c : HwCircuit G pos R) : Prop := (c.AllPrims fun p => p.IsTwoQubit → p.IsRankTwo) ∧ CountsPreparation c

/-- **The comparison of the two layouts.** -/
structure GridComparison (ℓ : ℕ) (σ : Fin (3 * ℓ + ℓ * 3) → ZMod 2) (tT dT tG dG : ℕ) : Prop where
  /-- A circuit on the Tanner graph. -/
  tanner : ∃ c : HwCircuit (tanner (hgpS ℓ σ)) (tannerPos (hgpS ℓ σ)) (Fin (hgpS ℓ σ).r → ZMod 2),
    c.IsExact (hgpS ℓ σ) ∧ RankTwoKraus c ∧ NamedPrepared c ∧ c.T2 = tT ∧ c.depth = dT
  /-- A circuit on the grid with attached qubits. -/
  grid : ∃ c : HwCircuit (attachedGrid (ℓ + 3)) (hgpPos ℓ) (Fin (hgpS ℓ σ).r → ZMod 2),
    c.IsExact (hgpS ℓ σ) ∧ RankTwoKraus c ∧ NamedPrepared c ∧ c.T2 = tG ∧ c.depth = dG
  /-- The least number of two-qubit layers on the grid. -/
  least_T2 : leastT2 (attachedGrid (ℓ + 3)) (hgpPos ℓ) (hgpS ℓ σ) RankTwoKraus ∈ Set.Icc 11 tG
  /-- The least depth on the grid. -/
  least_depth : leastDepth (attachedGrid (ℓ + 3)) (hgpPos ℓ) (hgpS ℓ σ) NamedPrepared ∈ Set.Icc 13 dG
  /-- The bounds on the grid exceed the values of the circuit on the Tanner graph. -/
  separated : tT < 11 ∧ dT < 13

lemma comparison_of {ℓ : ℕ} (hℓ : ℓ = 6 ∨ ℓ = 7) (σ : Fin (3 * ℓ + ℓ * 3) → ZMod 2)
    (hI : (hgpS ℓ σ).Indep) {n k N n' k' N' g₁ t₁ c₁ tT dT g₂ t₂ c₂ tG dG : ℕ}
    (h1 : TableRow (tanner (hgpS ℓ σ)) (tannerPos (hgpS ℓ σ)) (hgpS ℓ σ) n k N g₁ t₁ c₁ tT dT)
    (h2 : TableRow (attachedGrid (ℓ + 3)) (hgpPos ℓ) (hgpS ℓ σ) n' k' N' g₂ t₂ c₂ tG dG)
    (h3 : tT < 11 ∧ dT < 13) : GridComparison ℓ σ tT dT tG dG := by
  obtain ⟨c, a1, a2, a3, -, a5, a6⟩ := h1.circuit
  obtain ⟨c', b1, b2, b3, -, b5, b6⟩ := h2.circuit
  have key : ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pos : HD ℓ ↪ V} {R : Type}
      (c : HwCircuit G pos R), c.AllPrims ProgramGate → CountsPreparation c →
        RankTwoKraus c ∧ NamedPrepared c := by
    intro V _ _ G pos R c h h'
    have h1 : c.tree.AllPrims ProgramGate := h
    exact ⟨allPrims_mono (Q := fun p => p.IsTwoQubit → RankLE 2 p)
        (fun p hp h2 => RankLE.of_isRankTwo (ProgramGate.isRankTwo hp h2)) h1,
      allPrims_mono (Q := fun p => p.IsTwoQubit → p.IsRankTwo)
        (fun p hp h2 => ProgramGate.isRankTwo hp h2) h1, h'⟩
  obtain ⟨a7, a8⟩ := key c a2 a3
  obtain ⟨b7, b8⟩ := key c' b2 b3
  have hT := fun c' hex => theorem_18 ℓ hℓ (hgpS ℓ σ) h1.commuting hI (hgpS_space ℓ σ) c' hex
  refine ⟨⟨c, a1, a7, a8, a5, a6⟩, ⟨c', b1, b7, b8, b5, b6⟩, ?_, ?_, h3⟩
  · exact leastT2_mem (fun c' hex hr => (hT c' hex).1 hr) ⟨c', b1, b7, b5⟩
  · exact leastDepth_mem (fun c' hex hr => ((hT c' hex).2.1 hr.1).1 hr.2) ⟨c', b1, b8, b6⟩

/-- **The 45-qubit code**: `T₂ = 6` and depth `8` on the Tanner graph, `T₂` between `11` and `54` and depth
between `13` and `148` on the grid. -/
theorem comparison_45 (σ : Fin (3 * 6 + 6 * 3) → ZMod 2) : GridComparison 6 σ 6 8 54 148 :=
  comparison_of (Or.inl rfl) σ hgp_six_indep.2 (Hgp45.row σ) (Grid45.row σ) (by norm_num)

/-- **The 58-qubit code**: `T₂ = 8` and depth `10` on the Tanner graph, `T₂` between `11` and `60` and depth
between `13` and `164` on the grid. -/
theorem comparison_58 (σ : Fin (3 * 7 + 7 * 3) → ZMod 2) : GridComparison 7 σ 8 10 60 164 :=
  comparison_of (Or.inr rfl) σ hgp_seven_indep.2 (Hgp58.row σ) (Grid58.row σ) (by norm_num)

/-- **The strict comparison for the 45-qubit code and arbitrary two-qubit operations.**  The least `T₂` is at
most six on the Tanner graph with 81 sites and at least seven on the grid with 162 sites.  With ancilla
preparation counted, the bound for the depth on the grid is eight, and the circuit on the Tanner graph has depth
eight. -/
theorem strict_45 (σ : Fin (3 * 6 + 6 * 3) → ZMod 2) :
    Fintype.card (HD 6 ⊕ Fin (hgpS 6 σ).r) = 81 ∧ Fintype.card (GridSite 9) = 162 ∧
    leastT2 (tanner (hgpS 6 σ)) (tannerPos (hgpS 6 σ)) (hgpS 6 σ) (fun _ => True) ≤ 6 ∧
    7 ≤ leastT2 (attachedGrid 9) (hgpPos 6) (hgpS 6 σ) (fun _ => True) ∧
    (∃ c : HwCircuit (tanner (hgpS 6 σ)) (tannerPos (hgpS 6 σ)) (Fin (hgpS 6 σ).r → ZMod 2),
      c.IsExact (hgpS 6 σ) ∧ CountsPreparation c ∧ c.depth = 8) ∧
    ∀ c : HwCircuit (attachedGrid 9) (hgpPos 6) (Fin (hgpS 6 σ).r → ZMod 2), c.IsExact (hgpS 6 σ) →
      CountsPreparation c → 8 ≤ c.depth := by
  have h1 := Hgp45.row σ
  have h2 := Grid45.row σ
  obtain ⟨c, a1, a2, a3, -, a5, a6⟩ := h1.circuit
  obtain ⟨c', b1, b2, b3, -, b5, b6⟩ := h2.circuit
  have hT := fun c' hex => (theorem_18 6 (Or.inl rfl) (hgpS 6 σ) h1.commuting hgp_six_indep.2
    (hgpS_space 6 σ) c' hex).2.2
  refine ⟨h1.sites, h2.sites, (leastT2_mem (a := 0) (fun _ _ _ => Nat.zero_le _) ⟨c, a1, trivial, a5⟩).2,
    (leastT2_mem (fun c' hex _ => (hT c' hex).1) ⟨c', b1, trivial, b5⟩).1, ⟨c, a1, a3, a6⟩,
    fun c' hex h => (hT c' hex).2 h⟩

end C3
