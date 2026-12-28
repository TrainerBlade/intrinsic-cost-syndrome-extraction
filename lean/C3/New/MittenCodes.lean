import C3.New.OneType
import C3.New.TorusCodes
import C3.New.MittenRows

/-!
# The eight mitten codes

For the eight archived pairs of check matrices with `5 g` data qubits: independence, the number of logical qubits, the weights of the
checks, the ranks, the three circuits of the cut between the last block and the other four, and the stabilizers on both sides.
-/

set_option linter.unusedSectionVars false

namespace C3.Mitten

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.CutTable

/-- The support vector of a check. -/
abbrev checkRows (g : ℕ) [NeZero (5 * g)] (L : List (List ℕ)) : Fin (4 * g) → Fin (5 * g) → ZMod 2 := rowsOf (finCoding (5 * g)) L (4 * g)

/-- The Pauli type of a check: the first `2 g` checks have type `X`, the others type `Z`. -/
abbrev typeOf (g : ℕ) : Fin (4 * g) → Bool := kindOf (2 * g) (4 * g)

/-- The last block. -/
abbrev lastBlock (g : ℕ) [NeZero (5 * g)] : Finset (Fin (5 * g)) := region (finCoding (5 * g)) fun q => Nat.ble (4 * g) q

lemma mem_lastBlock (g : ℕ) [NeZero (5 * g)] (q : Fin (5 * g)) : q ∈ lastBlock g ↔ 4 * g ≤ q.1 := by
  unfold lastBlock region
  rw [mem_filter, and_iff_right (mem_univ q)]
  exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

/-- **The statements on one mitten code** with `5 g` data qubits. -/
structure Facts (g : ℕ) [NeZero (5 * g)] (L : List (List ℕ)) : Prop where
  /-- The `4 g` checks are independent, so there are `g` logical qubits. -/
  independent : ∀ σ, (cssCode (typeOf g) (checkRows g L) σ).Indep
  dimension : ∀ σ, Module.finrank (ZMod 2) (cssCode (typeOf g) (checkRows g L) σ).space = 4 * g
  logical : ∀ σ, (cssCode (typeOf g) (checkRows g L) σ).k = g
  /-- Every check has weight nine and acts on exactly three data qubits of the last block. -/
  weight : ∀ j, (suppOf (checkRows g L) j).card = 9
  three : ∀ j, (suppOf (checkRows g L) j ∩ lastBlock g).card = 3
  /-- The ranks: `2 g` for both check matrices, `g` on the last block, `2 g` on the other four. -/
  ranks : Ranks (typeOf g) (checkRows g L) (lastBlock g) (2 * g) g (2 * g) (2 * g) g (2 * g)
  /-- The three circuits need `12 g`, `4 g` and `2 g` Bell pairs. -/
  circuits : ThreeCircuits (typeOf g) (checkRows g L) (lastBlock g) (12 * g) (4 * g) (2 * g)
  /-- In the first circuit, all check qubits are on the side of the first four blocks. -/
  side : ∀ j, (suppOf (checkRows g L) j ∩ lastBlock g).card ≤ (suppOf (checkRows g L) j \ lastBlock g).card
  /-- There are `g` independent stabilizers of each type on the first four blocks, and only the identity on the last block. -/
  first : ∀ z, Module.finrank (ZMod 2) (typeIn (typeOf g) (checkRows g L) z (lastBlock g)ᶜ) = g
  last : ∀ σ, supportedIn (cssCode (typeOf g) (checkRows g L) σ).space (lastBlock g : Set (Fin (5 * g))) = ⊥
  /-- No region with `g` data qubits costs more. -/
  largest : ∀ (σ : Fin (4 * g) → ZMod 2) (V : Finset (Fin (5 * g))), V.card = g →
    chi (cssCode (typeOf g) (checkRows g L) σ).space (V : Set (Fin (5 * g))) ≤ 2 * g

lemma compl_last (g : ℕ) [NeZero (5 * g)] : (lastBlock g)ᶜᶜ = lastBlock g := compl_compl _

/-- The test that a row has nine entries, three of them in the last block. -/
def nineOk (g : ℕ) (l : List ℕ) : Bool := Nat.beq l.length 9 && Nat.beq (cnt (fun q => Nat.ble (4 * g) q) l) 3

/-- The statements follow from evaluations of the rows. -/
theorem facts_of_lists (g : ℕ) [NeZero (5 * g)] (hg : 0 < g) (L : List (List ℕ)) (hr : L.length = 4 * g)
    (h : rowsOk (5 * g) (2 * g) (columns (2 * g) (2 * g) 0 L) 0 L = true) (hρ : rankN (5 * g + 5 * g) (joint (5 * g) (2 * g) 0 L) = 4 * g)
    (ha : sumMin (fun q => Nat.ble (4 * g) q) L 0 = 12 * g) (hb : sumBoth (fun q => Nat.ble (4 * g) q) L 0 = 4 * g)
    (hc : cutOf (5 * g) (2 * g) (4 * g) L (fun q => Nat.ble (4 * g) q) = 2 * g) (h9 : allIf (fun _ l => nineOk g l) 0 L = true)
    (h1 : rankIn (5 * g) (fun _ => true) (partL (2 * g) L false) = 2 * g)
    (h2 : rankIn (5 * g) (fun q => Nat.ble (4 * g) q) (partL (2 * g) L false) = g)
    (h3 : rankIn (5 * g) (fun q => !Nat.ble (4 * g) q) (partL (2 * g) L false) = 2 * g)
    (h1' : rankIn (5 * g) (fun _ => true) (partL (2 * g) L true) = 2 * g)
    (h2' : rankIn (5 * g) (fun q => Nat.ble (4 * g) q) (partL (2 * g) L true) = g)
    (h3' : rankIn (5 * g) (fun q => !Nat.ble (4 * g) q) (partL (2 * g) L true) = 2 * g) : Facts g L := by
  have hn : 0 < 5 * g := by omega
  have hok := rowsOk_iff (5 * g) (2 * g) _ L 0 h
  have hlt : ∀ i < L.length, ∀ q ∈ L.getD i [], q < 5 * g := fun i hi => (hok i hi).1.1
  have hnine : ∀ j : Fin (4 * g), (L.getD j.1 []).length = 9 ∧ cnt (fun q => Nat.ble (4 * g) q) (L.getD j.1 []) = 3 := fun j => by
    have h4 := forall_allIf hr _ h9 j
    unfold nineOk at h4
    rw [Bool.and_eq_true] at h4
    exact ⟨Nat.eq_of_beq_eq_true h4.1, Nat.eq_of_beq_eq_true h4.2⟩
  have hj : ∀ j : Fin (4 * g), j.1 < L.length := fun j => by rw [hr]; exact j.2
  have hin : ∀ j, (suppOf (checkRows g L) j ∩ lastBlock g).card = 3 := fun j =>
    (card_in (finCoding (5 * g)) (hok j.1 (hj j)).1 _).trans (hnine j).2
  have hout : ∀ j, (suppOf (checkRows g L) j \ lastBlock g).card = 6 := fun j => by
    refine (card_out (finCoding (5 * g)) (hok j.1 (hj j)).1 _).trans ?_
    rw [(hnine j).1, (hnine j).2]
  have hR := ranks_of_lists (finCoding (5 * g)) hn hr (fun q => Nat.ble (4 * g) q) h1 h2 h3 h1' h2' h3'
  have hrank := fun σ => lists_rank (finCoding (5 * g)) hn hr hlt hρ σ
  refine
    { independent := fun σ => (hrank σ).2.2 rfl
      dimension := fun σ => (hrank σ).1
      logical := fun σ => (hrank σ).2.1.trans (by omega)
      weight := fun j => ?_
      three := hin
      ranks := hR
      circuits := three_circuits (finCoding (5 * g)) hn hr (by omega) h hρ _ ha hb hc
      side := fun j => by rw [hin, hout]; decide
      first := fun z => ?_
      last := fun σ => no_support σ _ fun z => ?_
      largest := fun σ V hV => (chi_le_two _ V).trans (le_of_eq (by rw [hV])) }
  · rw [← card_inter_add_card_sdiff (suppOf (checkRows g L) j) (lastBlock g), hin, hout]
  · have h4 := typeIn_finrank (kind := typeOf g) (H := checkRows g L) z (lastBlock g)ᶜ
    rw [compl_last] at h4
    cases z
    · rw [hR.rankX, hR.rankXU] at h4
      omega
    · rw [hR.rankZ, hR.rankZU] at h4
      omega
  · have h4 := typeIn_finrank (kind := typeOf g) (H := checkRows g L) z (lastBlock g)
    cases z
    · rw [hR.rankX, hR.rankXV] at h4
      omega
    · rw [hR.rankZ, hR.rankZV] at h4
      omega

set_option maxRecDepth 100000

/-- The code with 150 data qubits and 30 logical qubits. -/
theorem facts30 : Facts 30 rows30 := facts_of_lists 30 (by decide) rows30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The code with 200 data qubits and 40 logical qubits. -/
theorem facts40 : Facts 40 rows40 := facts_of_lists 40 (by decide) rows40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The code with 300 data qubits and 60 logical qubits. -/
theorem facts60 : Facts 60 rows60 := facts_of_lists 60 (by decide) rows60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The code with 500 data qubits and 100 logical qubits. -/
theorem facts100 : Facts 100 rows100 := facts_of_lists 100 (by decide) rows100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

end C3.Mitten
