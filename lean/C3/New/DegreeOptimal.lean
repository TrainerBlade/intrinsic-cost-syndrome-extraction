import C3.New.GraphRow

/-!
# Codes whose circuit has as many CNOT layers as the largest degree

`DegreeOptimal C Δ`: the Tanner graph of the given checks has maximum degree `Δ`, every circuit on the
Tanner graph that applies a CNOT gate on every edge has at least `Δ` layers of CNOT gates, and an exact
circuit that applies a CNOT gate on every edge has exactly `Δ` layers of CNOT gates.  The minimum is
restricted to circuits that apply a CNOT gate on every edge.  It is not a bound for other exact circuits.

`degree_optimal_of` proves this from kernel evaluations for the archived circuits.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

open Classical in
/-- **Optimality among the circuits with a CNOT gate on every edge of the Tanner graph.** -/
structure DegreeOptimal {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (Δ : ℕ) : Prop where
  /-- No site has more than `Δ` neighbors. -/
  degree_le : ∀ v, (Finset.univ.filter fun w => (tanner C).Adj v w).card ≤ Δ
  /-- Some site has `Δ` neighbors. -/
  degree_eq : ∃ v, (Finset.univ.filter fun w => (tanner C).Adj v w).card = Δ
  /-- Every circuit with a CNOT gate on every edge has at least `Δ` layers of CNOT gates. -/
  lower : ∀ {R : Type} (c : HwCircuit (tanner C) (tannerPos C) R), EveryEdge (tanner C) c →
    Δ ≤ c.worstLayersWith QOp.IsCNOT
  /-- An exact circuit with a CNOT gate on every edge has `Δ` layers of CNOT gates. -/
  attained : ∃ c : HwCircuit (tanner C) (tannerPos C) (Fin C.r → ZMod 2), c.IsExact C ∧
    c.AllPrims ProgramGate ∧ CountsPreparation c ∧ EveryEdge (tanner C) c ∧
      c.worstLayersWith QOp.IsCNOT = Δ

/-- The mask of the partners of the site `a` in the CNOT gates of a list. -/
def partners (a : ℕ) : List Gate → ℕ
  | [] => 0
  | .cx c t :: l => Nat.lor (cond (Nat.beq c a) (Nat.pow 2 t) (cond (Nat.beq t a) (Nat.pow 2 c) 0))
      (partners a l)
  | _ :: l => partners a l

lemma partners_sound {a q : ℕ} : ∀ {l : List Gate}, (partners a l).testBit q = true →
    Gate.cx a q ∈ l ∨ Gate.cx q a ∈ l
  | [], h => by simp [partners] at h
  | g :: l, h => by
    have ih := fun h' => partners_sound (a := a) (q := q) (l := l) h'
    have hskip : (partners a l).testBit q = true → Gate.cx a q ∈ g :: l ∨ Gate.cx q a ∈ g :: l :=
      fun h' => (ih h').imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    cases g with
    | cx c t =>
      unfold partners at h
      rw [lor_bit, Bool.or_eq_true] at h
      rcases h with h | h
      · cases h1 : Nat.beq c a
        · rw [h1, cond_false] at h
          cases h2 : Nat.beq t a
          · rw [h2, cond_false] at h; simp at h
          · rw [h2, cond_true] at h
            have h3 : c = q := of_decide_eq_true (Nat.testBit_two_pow.symm.trans h)
            have h4 : t = a := Nat.eq_of_beq_eq_true h2
            subst h3; subst h4
            exact Or.inr List.mem_cons_self
        · rw [h1, cond_true] at h
          have h3 : t = q := of_decide_eq_true (Nat.testBit_two_pow.symm.trans h)
          have h4 : c = a := Nat.eq_of_beq_eq_true h1
          subst h3; subst h4
          exact Or.inl List.mem_cons_self
      · exact hskip h
    | _ => exact hskip h

/-- The gates of the program contain a CNOT gate for every edge of the Tanner graph. -/
def coverCheck (n r : ℕ) (hx hz : List ℕ) (P : List (List Gate)) : Bool :=
  force P.flatten.length fun _ => (List.range r).all fun j =>
    Nat.beq (partners (n + j) P.flatten) (Nat.lor (hx.getD j 0) (hz.getD j 0))

/-- The checks of a data qubit. -/
def dataSet (r : ℕ) (hx hz : List ℕ) (q : ℕ) : List ℕ :=
  (List.range r).filter fun j => bitB (Nat.lor (hx.getD j 0) (hz.getD j 0)) q

/-- The data qubits of a check. -/
def checkSet (n : ℕ) (hx hz : List ℕ) (j : ℕ) : List ℕ :=
  (List.range n).filter fun q => bitB (Nat.lor (hx.getD j 0) (hz.getD j 0)) q

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The comparison with the largest degree from kernel evaluations.**  The first hypotheses are those of
`tanner_row_of`.  `hdeg` names a site with `Δ` neighbors, `Sum.inl q` for a data qubit and `Sum.inr j` for
a check. -/
theorem degree_optimal_of {n r κ : ℕ} [NeZero n] (cd : Coding D n) (kind : Fin r → Bool)
    (H : Fin r → D → ZMod 2) (hx hz gx gz : List ℕ) (hl : hx.length = r)
    (hok : okRows hx hz = true) (hkind : ∀ j : Fin r, kind j = Nat.beq (hx.getD j 0) 0)
    (hH : ∀ (j : Fin r) (q : D), H j q = vecOf cd.enc (hx.getD j 0 ||| hz.getD j 0) q)
    (hg : gx.length ≤ κ ∧ gz.length ≤ κ)
    (hr : rankN n hz + rankN n gx = n ∧ rankN n hx + rankN n gz = n)
    {P : List (List Gate)} (hrun : tannerRun n r κ hx hz gx gz P = true)
    (hcov : coverCheck n r hx hz P = true) {Δ : ℕ}
    (hcount : (P.countP fun l => l.any Gate.isCx) = Δ)
    (hdeg : (∃ q < n, (dataSet r hx hz q).length = Δ) ∨ ∃ j < r, (checkSet n hx hz j).length = Δ)
    (σ : Fin r → ZMod 2) : DegreeOptimal (cssCode kind H σ) Δ := by
  classical
  obtain ⟨h1, h2⟩ := okRows_sound hok
  have hX : ∀ j : Fin r, kind j = false → H j = vecOf cd.enc (hx.getD j 0) ∧ hx.getD j 0 ≠ 0 ∧
      hz.getD j 0 = 0 := fun j hj => by
    rw [hkind] at hj
    have h3 : hx.getD j 0 ≠ 0 := Nat.ne_of_beq_eq_false hj
    rcases h2 j (by omega) with h4 | h4
    · exact absurd h4.1 h3
    · refine ⟨funext fun q => ?_, h4⟩
      rw [hH, h4.2, Nat.or_zero]
  have hZ : ∀ j : Fin r, kind j = true → H j = vecOf cd.enc (hz.getD j 0) ∧ hz.getD j 0 ≠ 0 ∧
      hx.getD j 0 = 0 := fun j hj => by
    rw [hkind] at hj
    have h3 : hx.getD j 0 = 0 := Nat.eq_of_beq_eq_true hj
    rcases h2 j (by omega) with h4 | h4
    · refine ⟨funext fun q => ?_, h4.2, h4.1⟩
      rw [hH, h4.1, Nat.zero_or]
    · exact absurd h3 h4.1
  have hadj := tanner_adj_iff cd kind H σ hx hz hX hZ
  obtain ⟨-, c, c1, c2, c3, -, -, c6, c7⟩ := tanner_circuit cd kind H hx hz gx gz hl (h1.symm.trans hl)
    hX hZ hg.1 hg.2 (Nat.pos_of_neZero n) hr.1 hr.2 hrun σ
  have hedge : ∀ (β : c.FTraj) (q : D) (j : Fin r), (tanner (cssCode kind H σ)).Adj (Sum.inl q) (Sum.inr j) →
      Applies {Sum.inl q, Sum.inr j} c.tree β.2.1 := by
    intro β q j h
    have h3 := (hadj q j).mp h
    unfold coverCheck at hcov
    rw [force_eq, List.all_eq_true] at hcov
    have h4 := Nat.eq_of_beq_eq_true (hcov j.1 (List.mem_range.mpr j.2))
    have h5 : (partners (n + j.1) P.flatten).testBit (cd.enc q) = true := by
      rw [h4, lor_bit]; exact h3
    have d1 : (sumCoding r cd).dec (n + j.1) = Sum.inr j := (sumCoding r cd).dec_enc (Sum.inr j)
    have d2 : (sumCoding r cd).dec (cd.enc q) = Sum.inl q := (sumCoding r cd).dec_enc (Sum.inl q)
    rcases partners_sound h5 with h6 | h6
    · obtain ⟨l, hl1, hl2⟩ := List.mem_flatten.mp h6
      have h7 := c7 β _ _ ⟨l, hl1, hl2⟩
      rw [d1, d2, Finset.pair_comm] at h7
      exact h7
    · obtain ⟨l, hl1, hl2⟩ := List.mem_flatten.mp h6
      have h7 := c7 β _ _ ⟨l, hl1, hl2⟩
      rw [d1, d2] at h7
      exact h7
  have hevery : EveryEdge (tanner (cssCode kind H σ)) c := by
    obtain ⟨β, hβ⟩ := exists_K_ne_zero c
    refine ⟨β, hβ, fun u v huv => ?_⟩
    rcases u with q | j <;> rcases v with q' | j'
    · exact huv.elim
    · exact hedge β q j' huv
    · rw [Finset.pair_comm]
      exact hedge β q' j huv.symm
    · exact huv.elim
  have hle : ∀ v, (Finset.univ.filter fun w => (tanner (cssCode kind H σ)).Adj v w).card ≤ Δ := fun v => by
    rw [← hcount, ← c6]
    exact degree_le_cnot_layers _ c hevery v
  have hex : ∃ v, (Finset.univ.filter fun w => (tanner (cssCode kind H σ)).Adj v w).card = Δ := by
    rcases hdeg with ⟨q, hq, h3⟩ | ⟨j, hj, h3⟩
    · refine ⟨Sum.inl (cd.dec q), le_antisymm (hle _) ?_⟩
      have hnd : (dataSet r hx hz q).Nodup := List.nodup_range.filter _
      rw [← h3, ← List.toFinset_card_of_nodup hnd]
      refine Finset.card_le_card_of_surjOn (Sum.elim (fun _ => 0) fun j : Fin r => j.1) fun j hj => ?_
      have h4 := List.mem_filter.mp (List.mem_toFinset.mp hj)
      have h5 := List.mem_range.mp h4.1
      refine ⟨Sum.inr ⟨j, h5⟩, ?_, rfl⟩
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj _ ⟨j, h5⟩).mpr ?_⟩)
      have h6 := h4.2
      rw [bitB_eq, lor_bit] at h6
      rw [cd.enc_dec q hq]
      exact h6
    · refine ⟨Sum.inr ⟨j, hj⟩, le_antisymm (hle _) ?_⟩
      have hnd : (checkSet n hx hz j).Nodup := List.nodup_range.filter _
      rw [← h3, ← List.toFinset_card_of_nodup hnd]
      refine Finset.card_le_card_of_surjOn (Sum.elim cd.enc fun _ => 0) fun q hq => ?_
      have h4 := List.mem_filter.mp (List.mem_toFinset.mp hq)
      have h5 := List.mem_range.mp h4.1
      refine ⟨Sum.inl (cd.dec q), ?_, cd.enc_dec q h5⟩
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((hadj (cd.dec q) ⟨j, hj⟩).mpr ?_).symm⟩)
      have h6 := h4.2
      rw [bitB_eq, lor_bit] at h6
      rw [cd.enc_dec q h5]
      exact h6
  refine ⟨hle, hex, fun c' h => ?_, c, c1, c2, c3, hevery, c6.trans hcount⟩
  obtain ⟨v, hv⟩ := hex
  rw [← hv]
  exact degree_le_cnot_layers _ c' h v

end C3
