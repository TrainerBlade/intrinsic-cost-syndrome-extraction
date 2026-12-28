import C3.New.InterleavedCounts
import C3.New.Hgp45Schedule
import C3.New.RowColor19
import C3.New.RowColor37

/-!
# The binary map of an interleaved schedule

The Supplemental Material explains the six-layer schedule of the 45-qubit code by the map that its CNOT gates induce on bit strings.  Every overlapping
pair of an `X` check and a `Z` check shares two data qubits, and the same check acts first on both, so the bit of the `X` check qubit contributes twice or
not at all to the bit of the `Z` check qubit.

* `pushes`: the map of a list of layers on bit strings, with the first layer acting first.
* `Schedule.xFirst`: the schedule that applies all gates of the `X` checks first and then those of the `Z` checks.
* `balanced_map`: for commuting checks, every schedule with the parity condition has the same binary map as `xFirst`.
* `Hgp45.schedule`, `Hgp45.contributions` and `Hgp45.binary_map`: the strings of the text form a schedule, the bit of an `X` check qubit contributes twice
  or not at all to the bit of a `Z` check qubit, and the map is that of measuring all `X` checks first and then all `Z` checks.  `Hgp45.seed_degree`: both
  seed graphs have maximum degree three.
* `exact_preserves`: an exact circuit commutes on every branch with every Pauli operator that commutes with the checks.  `color_transversal` applies this
  to `X` on all qubits and `Z` on all qubits for the two color codes of the table.
-/

set_option linter.unusedSectionVars false

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

section Maps

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V} {r T T' : ℕ} {H : Fin r → D → ZMod 2}

/-- The map of a list of layers of CNOT gates on bit strings.  The first layer acts first. -/
def pushes : List (List (V × V)) → (V → Fin 2) → V → Fin 2
  | [], x => x
  | l :: Ls, x => pushes Ls (pull l x)

/-- A layer in which no control is a target is its own inverse. -/
lemma pull_pull {l : List (V × V)} (h : ∀ p ∈ l, ∀ p' ∈ l, p'.2 ≠ p.1) (x : V → Fin 2) : pull l (pull l x) = x := by
  have h1 : ∀ p ∈ l, pull l x p.1 = x p.1 := by
    intro p hp
    unfold pull
    have h2 : (l.map fun p' => if p'.2 = p.1 then x p'.1 else 0) = l.map fun _ => 0 := List.map_congr_left fun p' hp' => if_neg (h p hp p' hp')
    rw [h2, List.map_const', List.sum_replicate, smul_zero, add_zero]
  funext v
  change pull l x v + (l.map fun p => if p.2 = v then pull l x p.1 else 0).sum = x v
  have h3 : (l.map fun p => if p.2 = v then pull l x p.1 else 0) = l.map fun p => if p.2 = v then x p.1 else 0 :=
    List.map_congr_left fun p hp => by rw [h1 p hp]
  rw [h3]
  unfold pull
  generalize (l.map fun p => if p.2 = v then x p.1 else 0).sum = s
  generalize x v = t
  revert s t
  decide

lemma pushes_pulls : ∀ {Ls : List (List (V × V))}, (∀ l ∈ Ls, ∀ p ∈ l, ∀ p' ∈ l, p'.2 ≠ p.1) → ∀ x : V → Fin 2, pushes Ls (pulls Ls x) = x
  | [], _, _ => rfl
  | l :: Ls, h, x => by
    change pushes Ls (pull l (pull l (pulls Ls x))) = x
    rw [pull_pull (h l List.mem_cons_self)]
    exact pushes_pulls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl')) x

lemma pulls_pushes : ∀ {Ls : List (List (V × V))}, (∀ l ∈ Ls, ∀ p ∈ l, ∀ p' ∈ l, p'.2 ≠ p.1) → ∀ x : V → Fin 2, pulls Ls (pushes Ls x) = x
  | [], _, _ => rfl
  | l :: Ls, h, x => by
    change pull l (pulls Ls (pushes Ls (pull l x))) = x
    rw [pulls_pushes (fun l' hl' => h l' (List.mem_cons_of_mem _ hl')), pull_pull (h l List.mem_cons_self)]

/-- The controls and targets of all layers of a schedule. -/
noncomputable def Schedule.gateLists (S : Schedule H T) (kind : Fin r → Bool) (E : CheckSites G pos H) : List (List (V × V)) :=
  (List.range T).map (S.pairs kind pos E.anc)

variable (kind : Fin r → Bool) (E : CheckSites G pos H)

lemma Schedule.gateLists_ok (S : Schedule H T) : ∀ l ∈ S.gateLists kind E, ∀ p ∈ l, ∀ p' ∈ l, p'.2 ≠ p.1 := by
  intro l hl p hp p' hp'
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl
  obtain ⟨⟨g, q⟩, h1, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨g', q'⟩, h2, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨-, h3, h4⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp h1)
  obtain ⟨-, h5, h6⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp h2)
  unfold ends
  change (bif kind g' then (pos q', E.anc g') else (E.anc g', pos q')).2 ≠ (bif kind g then (pos q, E.anc g) else (E.anc g, pos q)).1
  cases e1 : kind g <;> cases e2 : kind g'
  · exact E.anc_ne _ _
  · exact fun h => by
      have h7 := E.anc.injective h
      rw [← h7, e2] at e1
      exact Bool.noConfusion e1
  · intro h
    have h7 : q' = q := pos.injective h
    subst h7
    have h8 := S.data_inj q' g g' h3 h5 (Fin.ext (h4.trans h6.symm))
    rw [h8, e2] at e1
    exact Bool.noConfusion e1
  · exact fun h => E.anc_ne _ _ h.symm

/-- The configuration before the gates of a schedule with the parity condition does not depend on the layers. -/
lemma balanced_pulls {S : Schedule H T} (hS : S.Balanced kind) (hC : ∀ g h, kind g = false → kind h = true → ∑ q, H g q * H h q = 0) (x : V → Fin 2) :
    let X := pulls (S.gateLists kind E) x
    (∀ q, bt (X (pos q)) = bt (x (pos q)) + ∑ g, if kind g = false ∧ H g q ≠ 0 then bt (x (E.anc g)) else 0) ∧
    (∀ g, kind g = false → X (E.anc g) = x (E.anc g)) ∧
    (∀ h, kind h = true → bt (X (E.anc h)) = bt (x (E.anc h)) + ∑ q, if H h q ≠ 0 then bt (x (pos q)) else 0) ∧
    ∀ v, (∀ q, pos q ≠ v) → (∀ j, E.anc j ≠ v) → X v = x v := by
  intro X
  have h0 : Pulled S kind E 0 x X := by
    have h := pulled_all S kind E x T 0 (by omega)
    rw [← List.range_eq_range'] at h
    exact h
  refine ⟨fun q => ?_, h0.xanc, fun h hh => ?_, h0.rest⟩
  · rw [h0.data]
    simp only [Nat.zero_le, and_true]
  · rw [h0.zanc h hh]
    simp only [Nat.zero_le, and_true]
    congr 1
    have h1 : ∀ q, (if H h q ≠ 0 then (bt (x (pos q)) + ∑ g, if kind g = false ∧ H g q ≠ 0 ∧ S.time h q < S.time g q then bt (x (E.anc g)) else 0) else 0) =
        (if H h q ≠ 0 then bt (x (pos q)) else 0) + ∑ g, if kind g = false then (if H h q ≠ 0 ∧ H g q ≠ 0 ∧ S.time h q < S.time g q then bt (x (E.anc g)) else 0) else 0 := by
      intro q
      by_cases h2 : H h q = 0
      · simp [h2]
      · rw [if_pos h2, if_pos h2]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases h3 : kind g = false <;> simp [h2, h3]
    rw [Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_add_distrib, Finset.sum_comm]
    refine (add_eq_left.mpr (Finset.sum_eq_zero fun g _ => ?_))
    by_cases hg : kind g = false
    · have hgh : g ≠ h := fun h' => by rw [h', hh] at hg; exact Bool.noConfusion hg
      have h4 : ((S.early h g : ℕ) : ZMod 2) = 0 := by
        rw [← S.early_comm hgh (hC g h hg hh)]
        exact (ZMod.natCast_eq_zero_iff_even).mpr (hS g h hg hh)
      simp only [hg, if_true]
      rw [← Finset.sum_filter, Finset.sum_const]
      change S.early h g • _ = 0
      rw [nsmul_eq_mul, h4, zero_mul]
    · simp [hg]

/-- **The binary map of a schedule with the parity condition does not depend on the layers.** -/
theorem balanced_same {S : Schedule H T} {S' : Schedule H T'} (hS : S.Balanced kind) (hS' : S'.Balanced kind)
    (hC : ∀ g h, kind g = false → kind h = true → ∑ q, H g q * H h q = 0) : pushes (S.gateLists kind E) = pushes (S'.gateLists kind E) := by
  have h : ∀ x : V → Fin 2, pulls (S.gateLists kind E) x = pulls (S'.gateLists kind E) x := by
    intro x
    obtain ⟨a1, a2, a3, a4⟩ := balanced_pulls kind E hS hC x
    obtain ⟨b1, b2, b3, b4⟩ := balanced_pulls kind E hS' hC x
    funext v
    by_cases hv : ∃ q, pos q = v
    · obtain ⟨q, rfl⟩ := hv
      exact bt_inj.mp ((a1 q).trans (b1 q).symm)
    · by_cases hw : ∃ j, E.anc j = v
      · obtain ⟨j, rfl⟩ := hw
        cases e : kind j
        · exact (a2 j e).trans (b2 j e).symm
        · exact bt_inj.mp ((a3 j e).trans (b3 j e).symm)
      · push Not at hv hw
        exact (a4 v hv hw).trans (b4 v hv hw).symm
  funext x
  have h1 := pulls_pushes (S'.gateLists_ok kind E) x
  rw [← h] at h1
  have h2 := congrArg (pushes (S.gateLists kind E)) h1
  rw [pushes_pulls (S.gateLists_ok kind E)] at h2
  exact h2.symm

/-- All gates of the `X` checks first, then those of the `Z` checks. -/
def Schedule.xFirst (S : Schedule H T) (kind : Fin r → Bool) : Schedule H (T + T) where
  time j q := bif kind j then Fin.natAdd T (S.time j q) else Fin.castAdd T (S.time j q)
  check_inj j q q' h h' he := by
    refine S.check_inj j q q' h h' ?_
    cases e : kind j <;> simp only [e, cond_true, cond_false] at he
    · exact Fin.castAdd_injective T T he
    · exact Fin.natAdd_injective T T he
  data_inj q j j' h h' he := by
    refine S.data_inj q j j' h h' ?_
    have h1 := congrArg Fin.val he
    cases e : kind j <;> cases e' : kind j' <;> simp only [e, e', cond_true, cond_false, Fin.val_castAdd, Fin.val_natAdd] at h1
    · exact Fin.ext h1
    · have := (S.time j q).2
      omega
    · have := (S.time j' q).2
      omega
    · exact Fin.ext (by omega)

lemma Schedule.xFirst_order (S : Schedule H T) (g h : Fin r) (hg : kind g = false) (hh : kind h = true) (q q' : D) :
    (S.xFirst kind).time g q < (S.xFirst kind).time h q' := by
  have h1 : (S.xFirst kind).time g q = Fin.castAdd T (S.time g q) := by
    change (bif kind g then _ else _) = _
    rw [hg]
    rfl
  have h2 : (S.xFirst kind).time h q' = Fin.natAdd T (S.time h q') := by
    change (bif kind h then _ else _) = _
    rw [hh]
    rfl
  rw [h1, h2, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  have := (S.time g q).2
  omega

lemma Schedule.xFirst_balanced (S : Schedule H T) (hC : ∀ g h, kind g = false → kind h = true → ∑ q, H g q * H h q = 0) :
    (S.xFirst kind).Balanced kind := by
  classical
  intro g h hg hh
  have h1 : (S.xFirst kind).early h g = 0 := by
    unfold Schedule.early
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun q _ h' => absurd h'.2.2 (not_lt.mpr ((S.xFirst_order kind g h hg hh q q).le))
  have hgh : g ≠ h := fun h' => by rw [h', hh] at hg; exact Bool.noConfusion hg
  have h2 := (S.xFirst kind).early_comm hgh (hC g h hg hh)
  rw [h1, Nat.cast_zero] at h2
  exact (ZMod.natCast_eq_zero_iff_even).mp h2

/-- **The map of a schedule with the parity condition** is that of measuring all `X` checks first and then all `Z` checks. -/
theorem balanced_map {S : Schedule H T} (hS : S.Balanced kind) (hC : ∀ g h, kind g = false → kind h = true → ∑ q, H g q * H h q = 0) :
    pushes (S.gateLists kind E) = pushes ((S.xFirst kind).gateLists kind E) := balanced_same kind E hS (S.xFirst_balanced kind hC) hC

end Maps

/-! ### Operators that commute with the checks -/

/-- **An exact circuit preserves every Pauli operator that commutes with the checks**: on every branch the operator can be applied before or after the
circuit. -/
theorem exact_preserves {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V} {C : PauliList D}
    (hC : C.Commuting) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) {v : BinVec D} (hv : ∀ j, symp v (C.bin j) = 0)
    (β : c.FTraj) : pauliOp v * c.K β = c.K β * pauliOp v := by
  obtain ⟨w, hw⟩ := CheckP10.t35_K_prop C hC c hex β
  have h1 : Commute (pauliOp v) (C.proj (c.report β)) := by
    unfold PauliList.proj
    refine Commute.list_prod_right _ _ fun M hM => ?_
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hM
    refine ((Commute.one_right _).add_right (Commute.smul_right ?_ _)).smul_right _
    unfold PauliList.check
    refine Commute.smul_right ?_ _
    exact IntrinsicCost.Upstream.Lemma33.l33_pauliOp_comm v (C.bin j) (hv j)
  rw [hw, Matrix.mul_smul, Matrix.smul_mul, h1.eq]

/-! ### The schedule of the 45-qubit code -/

namespace Hgp45

/-- The layer of the gate of the check `j` and the data qubit `q`, counted from zero. -/
def layerIx (j q : ℕ) : ℕ := (gateTime j q - 1) % 6

lemma check_times : ∀ j < 36, ((rowOf j).map (layerIx j)).Nodup := by decide +kernel

lemma data_times : ∀ q < 45, (((List.range 36).filter fun j => (rowOf j).contains q).map fun j => layerIx j q).Nodup := by decide +kernel

/-- The number of common data qubits on which the `X` check acts first is zero or two. -/
lemma early_counts : ∀ j < 18, ∀ i < 18,
    ((rowOf j).filter fun q => (rowOf (18 + i)).contains q && Nat.ble (layerIx j q + 1) (layerIx (18 + i) q)).length = 0 ∨
    ((rowOf j).filter fun q => (rowOf (18 + i)).contains q && Nat.ble (layerIx j q + 1) (layerIx (18 + i) q)).length = 2 := by decide +kernel

lemma mem_rowOf (j : Fin (3 * 6 + 6 * 3)) (q : HD 6) : hgpRow 6 j q ≠ 0 ↔ (hgpCoding 6).enc q ∈ rowOf j := by
  rw [checks.2 j q]
  unfold vecOf rowOf
  rw [List.mem_filter, bitB_eq, List.mem_range]
  constructor
  · intro h
    refine ⟨(hgpCoding 6).enc_lt q, ?_⟩
    by_contra h1
    exact h (if_neg h1)
  · intro h
    exact fun h1 => one_ne_zero ((if_pos h.2).symm.trans h1)

lemma enc_injective : Function.Injective (hgpCoding 6).enc := fun q q' h => by
  rw [← (hgpCoding 6).dec_enc q, h, (hgpCoding 6).dec_enc]

/-- **The schedule of the text**: one CNOT gate for every check and every data qubit in its support, in six layers. -/
def schedule : Schedule (hgpRow 6) 6 where
  time j q := ⟨layerIx j ((hgpCoding 6).enc q), Nat.mod_lt _ (by norm_num)⟩
  check_inj j q q' h h' he := by
    have h1 := List.inj_on_of_nodup_map (check_times j j.2) ((mem_rowOf j q).mp h) ((mem_rowOf j q').mp h') (congrArg Fin.val he)
    exact enc_injective h1
  data_inj q j j' h h' he := by
    have hm : ∀ j : Fin (3 * 6 + 6 * 3), hgpRow 6 j q ≠ 0 → j.val ∈ (List.range 36).filter fun j => (rowOf j).contains ((hgpCoding 6).enc q) := fun j hj =>
      List.mem_filter.mpr ⟨List.mem_range.mpr j.2, List.contains_iff_mem.mpr ((mem_rowOf j q).mp hj)⟩
    exact Fin.ext (List.inj_on_of_nodup_map (data_times _ ((hgpCoding 6).enc_lt q)) (hm j h) (hm j' h') (congrArg Fin.val he))

/-- The numbers of `early_counts` are those of the schedule. -/
lemma early_eq (g h : Fin (3 * 6 + 6 * 3)) : schedule.early g h =
    ((rowOf g).filter fun q => (rowOf h).contains q && Nat.ble (layerIx g q + 1) (layerIx h q)).length := by
  classical
  have hn : ((rowOf g).filter fun q => (rowOf h).contains q && Nat.ble (layerIx g q + 1) (layerIx h q)).Nodup :=
    (List.nodup_range.filter _).filter _
  rw [← List.toFinset_card_of_nodup hn]
  unfold Schedule.early
  refine Finset.card_nbij (hgpCoding 6).enc (fun q hq => ?_) (enc_injective.injOn) fun i hi => ?_
  · obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(mem_rowOf g q).mp h1, by
      rw [Bool.and_eq_true]
      exact ⟨List.contains_iff_mem.mpr ((mem_rowOf h q).mp h2), Nat.ble_eq.mpr h3⟩⟩)
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    rw [Bool.and_eq_true] at h2
    have h3 : i < 45 := List.mem_range.mp (List.mem_filter.mp h1).1
    have h4 : (hgpCoding 6).enc ((hgpCoding 6).dec i) = i := (hgpCoding 6).enc_dec i h3
    refine ⟨(hgpCoding 6).dec i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_rowOf g _).mpr (by rw [h4]; exact h1),
      (mem_rowOf h _).mpr (by rw [h4]; exact List.contains_iff_mem.mp h2.1), ?_⟩), h4⟩
    change layerIx g _ < layerIx h _
    rw [h4]
    exact Nat.ble_eq.mp h2.2

/-- **The bit of an `X` check qubit contributes twice or not at all** to the bit of a `Z` check qubit. -/
theorem contributions (g h : Fin (3 * 6 + 6 * 3)) (hg : hgpKind 6 g = false) (hh : hgpKind 6 h = true) :
    schedule.early g h = 0 ∨ schedule.early g h = 2 := by
  have h1 : g.val < 18 := by
    by_contra h2
    have : ∀ j : Fin (3 * 6 + 6 * 3), ¬ j.val < 18 → hgpKind 6 j = true := by decide
    rw [this g h2] at hg
    exact Bool.noConfusion hg
  have h2 : ¬ h.val < 18 := by
    intro h2
    have : ∀ j : Fin (3 * 6 + 6 * 3), j.val < 18 → hgpKind 6 j = false := by decide
    rw [this h h2] at hh
    exact Bool.noConfusion hh
  have h3 := early_counts g.val h1 (h.val - 18) (by have := h.2; omega)
  rw [show 18 + (h.val - 18) = h.val by omega, ← early_eq] at h3
  exact h3

theorem schedule_balanced : schedule.Balanced (hgpKind 6) := by
  intro g h hg hh
  rcases contributions g h hg hh with e | e <;> rw [e] <;> decide

lemma row_products : ∀ g h, hgpKind 6 g = false → hgpKind 6 h = true → ∑ q, hgpRow 6 g q * hgpRow 6 h q = 0 := by
  have h0 : (hgpS 6 0).Commuting := (row 0).1
  intro g h hg hh
  have h1 := h0 g h
  change symp ((cssCode (hgpKind 6) (hgpRow 6) 0).bin g) ((cssCode (hgpKind 6) (hgpRow 6) 0).bin h) = 0 at h1
  rwa [symp_css, hg, hh, if_neg (by simp)] at h1

/-- **The binary map of the six-layer schedule** is exactly that of measuring all `X` checks first and then all `Z` checks, with the `X` check qubits as
controls and the `Z` check qubits as targets, on every graph with one check qubit next to the data qubits of each check. -/
theorem binary_map {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pos : HD 6 ↪ V} (E : CheckSites G pos (hgpRow 6)) :
    pushes (schedule.gateLists (hgpKind 6) E) = pushes ((schedule.xFirst (hgpKind 6)).gateLists (hgpKind 6) E) :=
  balanced_map (hgpKind 6) E schedule_balanced row_products

/-- Both seed graphs have maximum degree three, which gives the `3 + 2⌈3/2⌉ = 7` layers of the product circuit (`C3.Hgp45Product.row`). -/
lemma seed_degree : (∀ i : Fin 3, (Finset.univ.filter fun j : Fin 6 => digits 6 i j ≠ 0).card = 3) ∧
    ∀ j : Fin 6, (Finset.univ.filter fun i : Fin 3 => digits 6 i j ≠ 0).card ≤ 3 := by decide

end Hgp45

/-! ### The color codes -/

/-- The operator `X` on all qubits. -/
def allX (D : Type) : BinVec D := fun p => if p.2 = 0 then 1 else 0

/-- The operator `Z` on all qubits. -/
def allZ' (D : Type) : BinVec D := fun p => if p.2 = 1 then 1 else 0

/-- If every check acts on an even number of qubits, `X` on all qubits and `Z` on all qubits pass through every exact circuit. -/
theorem even_transversal {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V} {r : ℕ}
    {kind : Fin r → Bool} {H : Fin r → D → ZMod 2} {σ : Fin r → ZMod 2} (hC : (cssCode kind H σ).Commuting) (he : ∀ j, ∑ q, H j q = 0)
    (c : HwCircuit G pos (Fin r → ZMod 2)) (hex : c.IsExact (cssCode kind H σ)) (β : c.FTraj) :
    pauliOp (allX D) * c.K β = c.K β * pauliOp (allX D) ∧ pauliOp (allZ' D) * c.K β = c.K β * pauliOp (allZ' D) := by
  constructor
  · refine exact_preserves hC c hex (fun j => ?_) β
    refine (symp_css_left kind H σ (allX D) j).trans ?_
    cases e : kind j
    · simp [allX]
    · simpa [allX] using he j
  · refine exact_preserves hC c hex (fun j => ?_) β
    refine (symp_css_left kind H σ (allZ' D) j).trans ?_
    cases e : kind j
    · simpa [allZ'] using he j
    · simp [allZ']

/-- Every check of the two color codes acts on an even number of qubits. -/
lemma color_even : (∀ j, ∑ q, maskRow Color19.hx Color19.hz 19 18 j q = 0) ∧ ∀ j, ∑ q, maskRow Color37.hx Color37.hz 37 36 j q = 0 := by
  constructor <;> decide +kernel

/-- **The two color codes**: every exact circuit, in particular the six-layer schedules of the table, commutes on every branch with `X` on all qubits and
with `Z` on all qubits. -/
theorem color_transversal {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} :
    (∀ (σ : Fin 18 → ZMod 2) (pos : Fin 19 ↪ V) (c : HwCircuit G pos (Fin 18 → ZMod 2)), c.IsExact (maskCode 19 18 Color19.hx Color19.hz σ) →
      ∀ β : c.FTraj, pauliOp (allX (Fin 19)) * c.K β = c.K β * pauliOp (allX (Fin 19)) ∧ pauliOp (allZ' (Fin 19)) * c.K β = c.K β * pauliOp (allZ' (Fin 19))) ∧
    ∀ (σ : Fin 36 → ZMod 2) (pos : Fin 37 ↪ V) (c : HwCircuit G pos (Fin 36 → ZMod 2)), c.IsExact (maskCode 37 36 Color37.hx Color37.hz σ) →
      ∀ β : c.FTraj, pauliOp (allX (Fin 37)) * c.K β = c.K β * pauliOp (allX (Fin 37)) ∧ pauliOp (allZ' (Fin 37)) * c.K β = c.K β * pauliOp (allZ' (Fin 37)) :=
  ⟨fun σ _ c hex β => even_transversal (Color19.row σ).1 color_even.1 c hex β, fun σ _ c hex β => even_transversal (Color37.row σ).1 color_even.2 c hex β⟩

end C3
