import C3.New.InterleavedExact
import C3.New.TannerRow

/-!
# Layer counts of interleaved schedules

The circuit of a schedule with `T` layers of CNOT gates has only named primitives, prepares every check
qubit first and has at most `T + 2` nonempty layers, of which at most `T` contain a two-qubit gate.
There is equality if every layer of the schedule has a gate (`Schedule.counts`).
`Schedule.degree_le` says that a schedule has at least as many layers as the largest number of data
qubits of a check and the largest number of checks on a data qubit.
`tannerSites` places the circuit on the Tanner graph of the checks.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

section Counts

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {r T : ℕ} {H : Fin r → D → ZMod 2}
  (S : Schedule H T) (kind : Fin r → Bool) (E : CheckSites G pos H) {N : ℕ} (cd : Coding V N)

/-- A numbering of a nonempty finite set. -/
noncomputable def codingOf (V : Type) [Fintype V] [Nonempty V] : Coding V (Fintype.card V) where
  enc v := (Fintype.equivFin V v).val
  dec i := if h : i < Fintype.card V then (Fintype.equivFin V).symm ⟨i, h⟩ else Classical.arbitrary V
  enc_lt v := (Fintype.equivFin V v).2
  dec_enc v := by simp
  enc_dec i h := by simp [h]

/-- The layers of CNOT gates. -/
noncomputable def Schedule.cxLayers : List (List Gate) :=
  ((List.range T).map (S.pairs kind pos E.anc)).map (List.map (cxg cd))

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
lemma Schedule.cxLayers_mem {l : List Gate} (hl : l ∈ S.cxLayers kind E cd) :
    ∃ t < T, l = (S.pairs kind pos E.anc t).map (cxg cd) := by
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl'
  exact ⟨t, List.mem_range.mp ht, rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
lemma Schedule.cxLayers_any (f : Gate → Bool) (hf : ∀ c t, f (.cx c t) = true) (l : List Gate)
    (hl : l ∈ S.cxLayers kind E cd) : l.any f = !l.isEmpty := by
  obtain ⟨t, -, rfl⟩ := S.cxLayers_mem kind E cd hl
  cases S.pairs kind pos E.anc t with
  | nil => rfl
  | cons p l => simp [cxg, hf]

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
/-- The number of layers with a CNOT gate. -/
lemma Schedule.cxLayers_count : (S.cxLayers kind E cd).countP (fun l => !l.isEmpty) =
    (Finset.univ.filter fun t : Fin T => (S.edgesAt t).Nonempty).card := by
  unfold Schedule.cxLayers
  rw [List.countP_map, List.countP_map]
  have h1 : (Finset.univ.filter fun t : Fin T => (S.edgesAt t).Nonempty).card =
      ((Finset.range T).filter fun t => (S.edgesAt t).Nonempty).card := by
    rw [Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_eq_sum_range (fun t => if (S.edgesAt t).Nonempty then 1 else 0) T]
  rw [h1, List.countP_eq_length_filter]
  change _ = Multiset.card (Multiset.filter _ (Multiset.range T))
  rw [Multiset.range, Multiset.filter_coe, Multiset.coe_card]
  congr 1
  refine List.filter_congr fun t _ => ?_
  simp only [Function.comp, Schedule.pairs, List.isEmpty_map]
  rw [Bool.eq_iff_iff]
  simp [Finset.nonempty_iff_ne_empty]

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
/-- Layers of two-qubit gates of the program. -/
lemma Schedule.prog_any (f : Gate → Bool) (hf : ∀ c t, f (.cx c t) = true)
    (h1 : ∀ x v, f (.prep x v) = false) (h2 : ∀ x v k, f (.m1 x v k) = false) :
    (S.prog kind E cd).countP (fun l => l.any f) =
      (Finset.univ.filter fun t : Fin T => (S.edgesAt t).Nonempty).card := by
  have e1 : (prepL kind E cd (List.finRange r)).any f = false := by
    rw [List.any_eq_false]
    intro g hg
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    simp [h1]
  have e2 : (measL kind E cd (List.finRange r)).any f = false := by
    rw [List.any_eq_false]
    intro g hg
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    simp [h2]
  change List.countP _ (_ :: (S.cxLayers kind E cd ++ [_])) = _
  rw [List.countP_cons, List.countP_append, List.countP_singleton, e1, e2, ← S.cxLayers_count kind E cd]
  simp only [Bool.false_eq_true, if_false, add_zero]
  exact List.countP_congr fun l hl => by rw [S.cxLayers_any kind E cd f hf l hl]

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
/-- Nonempty layers of the program. -/
lemma Schedule.prog_length (hr : 0 < r) : (S.prog kind E cd).countP (fun l => !l.isEmpty) =
    (Finset.univ.filter fun t : Fin T => (S.edgesAt t).Nonempty).card + 2 := by
  have e1 : (!(prepL kind E cd (List.finRange r)).isEmpty) = true := by
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    simp [prepL, List.finRange_succ]
  have e2 : (!(measL kind E cd (List.finRange r)).isEmpty) = true := by
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    simp [measL, List.finRange_succ]
  change List.countP _ (_ :: (S.cxLayers kind E cd ++ [_])) = _
  rw [List.countP_cons, List.countP_append, List.countP_singleton, e1, e2, S.cxLayers_count kind E cd]
  rfl

omit [Fintype V] in
lemma prepSites_of_mem {dec : ℕ → V} {x : Bool} {a : ℕ} : ∀ {l : List Gate}, Gate.prep x a ∈ l →
    dec a ∈ prepSites dec l
  | [], h => absurd h (by simp)
  | g :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Finset.mem_insert_self _ _
    · have ih := prepSites_of_mem (dec := dec) h
      cases g <;> first | exact Finset.mem_insert_of_mem ih | exact ih

omit [Fintype V] [DecidableEq D] in
/-- The check qubits are prepared before the CNOT gates. -/
lemma Schedule.prog_prepared : Prepared cd.dec (S.prog kind E cd) (Finset.univ.map pos) := by
  have hall : ∀ (P : List (List Gate)) (U : Finset V),
      (∀ l ∈ P, ∀ g ∈ l, g.isTwo = true → g.sites cd.dec ⊆ U) → Prepared cd.dec P U := by
    intro P
    induction P with
    | nil => intro _ _; exact trivial
    | cons l P ih =>
      intro U h
      exact ⟨h l List.mem_cons_self, ih _ fun l' hl' g hg hg2 =>
        (h l' (List.mem_cons_of_mem _ hl') g hg hg2).trans Finset.subset_union_left⟩
  refine ⟨fun g hg hg2 => ?_, hall _ _ fun l hl g hg hg2 => ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact absurd hg2 (by simp [Gate.isTwo])
  · have hanc : ∀ j, E.anc j ∈ prepSites cd.dec (prepL kind E cd (List.finRange r)) := fun j => by
      have h1 := prepSites_of_mem (dec := cd.dec) (List.mem_map.mpr
        ⟨j, List.mem_finRange j, rfl⟩ : Gate.prep (!kind j) (cd.enc (E.anc j)) ∈
          prepL kind E cd (List.finRange r))
      rwa [cd.dec_enc] at h1
    have hpos : ∀ q, pos q ∈ Finset.univ.map pos := fun q => Finset.mem_map_of_mem _ (Finset.mem_univ q)
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨t, -, rfl⟩ := S.cxLayers_mem kind E cd hl
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      intro v hv
      have hv' : v = E.anc p.1 ∨ v = pos p.2 := by
        have h1 : v ∈ ({cd.dec (cd.enc (ends kind pos E.anc p).1),
          cd.dec (cd.enc (ends kind pos E.anc p).2)} : Finset V) := hv
        rw [cd.dec_enc, cd.dec_enc] at h1
        unfold ends at h1
        cases h2 : kind p.1 <;> rw [h2] at h1 <;>
          simp only [cond_true, cond_false, Finset.mem_insert, Finset.mem_singleton] at h1
        · exact h1
        · exact h1.symm
      rw [Finset.mem_union]
      rcases hv' with rfl | rfl
      · exact Or.inr (hanc _)
      · exact Or.inl (hpos _)
    · rw [List.mem_singleton.mp hl] at hg
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
      exact absurd hg2 (by simp [Gate.isTwo])

/-! ### The circuit -/

/-- **Layer counts of the circuit of a schedule.**  All primitives are named primitives and every check
qubit is prepared before its first gate.  The number of layers with a two-qubit gate is the number of
nonempty layers of the schedule, and the depth is larger by two. -/
theorem Schedule.counts (σ : Fin r → ZMod 2) (hr : 0 < r) :
    (S.circuit kind E cd σ).AllPrims ProgramGate ∧ CountsPreparation (S.circuit kind E cd σ) ∧
    (S.circuit kind E cd σ).worstLayersWith QOp.IsCNOT =
      (Finset.univ.filter fun t : Fin T => (S.edgesAt t).Nonempty).card ∧
    (S.circuit kind E cd σ).T2 =
      (Finset.univ.filter fun t : Fin T => (S.edgesAt t).Nonempty).card ∧
    (S.circuit kind E cd σ).depth =
      (Finset.univ.filter fun t : Fin T => (S.edgesAt t).Nonempty).card + 2 := by
  obtain ⟨β₀, hβ₀⟩ := exists_K_ne_zero (S.circuit kind E cd σ)
  have hsup : ∀ (f : (S.circuit kind E cd σ).FTraj → ℕ) (m : ℕ), (∀ β, f β = m) →
      (Finset.univ.filter fun β => (S.circuit kind E cd σ).K β ≠ 0).sup f = m := by
    intro f m hf
    refine le_antisymm (Finset.sup_le fun β _ => (hf β).le) ?_
    rw [← hf β₀]
    exact Finset.le_sup (f := f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ₀⟩)
  refine ⟨progTree_allPrims ProgramGate (fun g ρ hg => hg.programGate ρ) _ (S.prog_valid kind E cd) 0,
    progTree_preparedFirst _ (S.prog_valid kind E cd) 0 _ (S.prog_prepared kind E cd), ?_, ?_, ?_⟩
  · unfold HwCircuit.worstLayersWith
    convert hsup (fun β => (S.circuit kind E cd σ).tree.layersWith QOp.IsCNOT β.2.1) _ fun β => ?_
    refine (progTree_layersWith _ _ (fun g ρ hg => hg.isCx_iff ρ) _ (S.prog_valid kind E cd) 0
      β.2.1).trans ?_
    exact S.prog_any kind E cd _ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl
  · unfold HwCircuit.T2 HwCircuit.worstLayersWith
    convert hsup (fun β => (S.circuit kind E cd σ).tree.layersWith QOp.IsTwoQubit β.2.1) _ fun β => ?_
    refine (progTree_layersWith _ _ (fun g ρ hg => hg.isTwo_iff ρ) _ (S.prog_valid kind E cd) 0
      β.2.1).trans ?_
    exact S.prog_any kind E cd _ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl
  · unfold HwCircuit.depth
    convert hsup (fun β => (S.circuit kind E cd σ).tree.layers β.2.1) _ fun β => ?_
    refine (progTree_layers _ (S.prog_valid kind E cd) 0 β.2.1).trans ?_
    exact S.prog_length kind E cd hr

/-- A schedule with `T` layers gives a circuit with at most `T` two-qubit layers and depth at most
`T + 2`. -/
theorem Schedule.counts_le (σ : Fin r → ZMod 2) (hr : 0 < r) :
    (S.circuit kind E cd σ).T2 ≤ T ∧ (S.circuit kind E cd σ).depth ≤ T + 2 := by
  obtain ⟨-, -, -, h1, h2⟩ := S.counts kind E cd σ hr
  have h3 : (Finset.univ.filter fun t : Fin T => (S.edgesAt t).Nonempty).card ≤ T :=
    (Finset.card_le_univ _).trans (Fintype.card_fin T).le
  omega

/-- The counts of a schedule all of whose layers have a gate. -/
theorem Schedule.counts_eq (σ : Fin r → ZMod 2) (hr : 0 < r)
    (hT : ∀ t : Fin T, ∃ j q, H j q ≠ 0 ∧ S.time j q = t) :
    (S.circuit kind E cd σ).worstLayersWith QOp.IsCNOT = T ∧ (S.circuit kind E cd σ).T2 = T ∧
      (S.circuit kind E cd σ).depth = T + 2 := by
  obtain ⟨-, -, h0, h1, h2⟩ := S.counts kind E cd σ hr
  have h3 : (Finset.univ.filter fun t : Fin T => (S.edgesAt t).Nonempty).card = T := by
    rw [Finset.filter_true_of_mem fun t _ => ?_, Finset.card_univ, Fintype.card_fin]
    obtain ⟨j, q, h4, h5⟩ := hT t
    exact ⟨(j, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, by rw [h5]⟩⟩
  rw [h3] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

end Counts

/-! ### The degree bound -/

section Degree

variable {D : Type} [Fintype D] {r T : ℕ} {H : Fin r → D → ZMod 2} (S : Schedule H T)

include S in
/-- **The degree bound**: a schedule with one gate for every check and every data qubit of the check has
at least as many layers as every check has data qubits and every data qubit has checks. -/
theorem Schedule.degree_le :
    (∀ j, (Finset.univ.filter fun q => H j q ≠ 0).card ≤ T) ∧
      ∀ q, (Finset.univ.filter fun j => H j q ≠ 0).card ≤ T := by
  constructor
  · intro j
    calc _ ≤ (Finset.univ : Finset (Fin T)).card :=
          Finset.card_le_card_of_injOn (S.time j) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
            fun q hq q' hq' h => S.check_inj j q q' (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
              (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2 h
      _ = T := by simp
  · intro q
    calc _ ≤ (Finset.univ : Finset (Fin T)).card :=
          Finset.card_le_card_of_injOn (fun j => S.time j q)
            (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
            fun j hj j' hj' h => S.data_inj q j j' (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
              (Finset.mem_filter.mp (Finset.mem_coe.mp hj')).2 h
      _ = T := by simp

end Degree

/-! ### The Tanner graph -/

section TannerSites

variable {D : Type} [Fintype D] {r : ℕ}

/-- The check qubits of the Tanner graph. -/
def tannerSites (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (σ : Fin r → ZMod 2) :
    CheckSites (tanner (cssCode kind H σ)) (tannerPos (cssCode kind H σ)) H where
  anc := ⟨Sum.inr, Sum.inr_injective⟩
  anc_ne _ _ := fun h => by cases h
  adj j q h := ⟨bif kind j then 1 else 0, by
    change (if (bif kind j then (1 : Fin 2) else 0) = (bif kind j then 1 else 0) then H j q else 0) ≠ 0
    rwa [if_pos rfl]⟩

end TannerSites

end C3
