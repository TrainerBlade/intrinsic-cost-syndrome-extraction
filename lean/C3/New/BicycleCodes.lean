import C3.New.BicycleSeven
import C3.New.RowBb72
import C3.New.RowBb108

/-!
# The two bivariate bicycle codes have a minimum of seven layers

`bb72_minimum` and `bb108_minimum`: let a circuit use one check qubit for each given check and exactly one
CNOT gate for each edge of the Tanner graph, in any order in which the gates of the `X` and the `Z` checks
may share layers, and let every check qubit be measured once and return the bit of its own check.  If the
circuit is exact, it has at least seven layers of CNOT gates.  Seven layers are attained on the Tanner graph,
with `T₂ = 7` and depth nine.  Every check and every data qubit has degree six in the Tanner graph.

The nine products of a term of `A = x³ + y + y²` and a term of `B = y³ + x + x²` are distinct both for
`x⁶ = y⁶ = 1` and for `x⁹ = y⁶ = 1` (`nine_72`, `nine_108`).
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

section Compress

variable {D : Type} [Fintype D] {r T : ℕ} {H : Fin r → D → ZMod 2}

/-- Removing the empty layers of a schedule keeps the order of the gates. -/
lemma Schedule.compress (S : Schedule H T) (hne : ∃ j q, H j q ≠ 0) :
    ∃ S' : Schedule H (Finset.univ.filter fun t : Fin T => (S.edgesAt t).Nonempty).card,
      ∀ j q j' q', H j q ≠ 0 → H j' q' ≠ 0 →
        (S'.time j q < S'.time j' q' ↔ S.time j q < S.time j' q') := by
  classical
  set s : Finset (Fin T) := Finset.univ.filter fun t : Fin T => (S.edgesAt t).Nonempty with hs
  have hmem : ∀ j q, H j q ≠ 0 → S.time j q ∈ s := fun j q h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (j, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, rfl⟩⟩
  obtain ⟨j₀, q₀, h₀⟩ := hne
  let f := (s.orderIsoOfFin rfl).symm
  let t' : Fin r → D → Fin s.card := fun j q =>
    if h : H j q ≠ 0 then f ⟨S.time j q, hmem j q h⟩ else f ⟨S.time j₀ q₀, hmem j₀ q₀ h₀⟩
  have ht : ∀ j q (h : H j q ≠ 0), t' j q = f ⟨S.time j q, hmem j q h⟩ := fun j q h => dif_pos h
  have hinj : ∀ j q j' q', H j q ≠ 0 → H j' q' ≠ 0 → t' j q = t' j' q' → S.time j q = S.time j' q' := by
    intro j q j' q' h h' he
    rw [ht j q h, ht j' q' h'] at he
    exact congrArg Subtype.val (f.injective he)
  refine ⟨⟨t', fun j q q' h h' he => S.check_inj j q q' h h' (hinj _ _ _ _ h h' he),
    fun q j j' h h' he => S.data_inj q j j' h h' (hinj _ _ _ _ h h' he)⟩, fun j q j' q' h h' => ?_⟩
  change t' j q < t' j' q' ↔ _
  rw [ht j q h, ht j' q' h', f.lt_iff_lt]
  rfl

lemma Schedule.compress_balanced (S : Schedule H T) (kind : Fin r → Bool) (hne : ∃ j q, H j q ≠ 0)
    (hS : S.Balanced kind) :
    ∃ S' : Schedule H (Finset.univ.filter fun t : Fin T => (S.edgesAt t).Nonempty).card,
      S'.Balanced kind := by
  obtain ⟨S', h⟩ := S.compress hne
  refine ⟨S', fun a b ha hb => ?_⟩
  have h1 := hS a b ha hb
  unfold Schedule.early at h1 ⊢
  have h2 : (Finset.univ.filter fun q => H a q ≠ 0 ∧ H b q ≠ 0 ∧ S'.time a q < S'.time b q) =
      Finset.univ.filter fun q => H a q ≠ 0 ∧ H b q ≠ 0 ∧ S.time a q < S.time b q :=
    Finset.filter_congr fun q _ =>
      ⟨fun ⟨h2, h3, h4⟩ => ⟨h2, h3, (h _ _ _ _ h2 h3).mp h4⟩,
        fun ⟨h2, h3, h4⟩ => ⟨h2, h3, (h _ _ _ _ h2 h3).mpr h4⟩⟩
  rw [h2]
  exact h1

end Compress

section Bicycle

variable {M : Type} [AddCommGroup M] [Fintype M] [DecidableEq M]

omit [Fintype M] [DecidableEq M] in
lemma triple_inj {A B : Fin 3 → M} (hAB : Function.Injective fun p : Fin 3 × Fin 3 => A p.1 + B p.2) :
    Function.Injective A ∧ Function.Injective B :=
  ⟨fun i i' h => congrArg Prod.fst (@hAB (i, 0) (i', 0) (by simp [h])),
    fun j j' h => congrArg Prod.snd (@hAB (0, j) (0, j') (by simp [h]))⟩

/-- Every check has six data qubits and every data qubit has six checks. -/
theorem bicycle_degree (A B : Fin 3 → M)
    (hAB : Function.Injective fun p : Fin 3 × Fin 3 => A p.1 + B p.2) {r : ℕ}
    {H : Fin r → M ⊕ M → ZMod 2} (e : Fin r ≃ M ⊕ M) (hH : ∀ j q, H j q ≠ 0 ↔ Inc A B (e j) q) :
    (∀ j, (Finset.univ.filter fun q => H j q ≠ 0).card = 6) ∧
      ∀ q, (Finset.univ.filter fun j => H j q ≠ 0).card = 6 := by
  classical
  obtain ⟨hA, hB⟩ := triple_inj hAB
  have key : ∀ {X : Type} [Fintype X] [DecidableEq X] (p : X → Prop) [DecidablePred p]
      (f : Fin 3 ⊕ Fin 3 → X), Function.Injective f → (∀ x, p x ↔ ∃ i, f i = x) →
      (Finset.univ.filter p).card = 6 := by
    intro X _ _ p _ f hf hp
    rw [show Finset.univ.filter p = Finset.univ.image f from by ext x; simp [hp],
      Finset.card_image_of_injective _ hf]
    rfl
  constructor
  · intro j
    simp only [hH]
    rcases h : e j with g | g
    · refine key _ (Sum.elim (fun i => Sum.inl (g + A i)) fun i => Sum.inr (g + B i)) ?_ ?_
      · rintro (i | i) (i' | i') h'
        · rw [hA (add_left_cancel (Sum.inl_injective h'))]
        · cases h'
        · cases h'
        · rw [hB (add_left_cancel (Sum.inr_injective h'))]
      · rintro (q | q)
        · constructor
          · rintro ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩
          · rintro ⟨i | i, h'⟩
            · exact ⟨i, (Sum.inl_injective h').symm⟩
            · cases h'
        · constructor
          · rintro ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩
          · rintro ⟨i | i, h'⟩
            · cases h'
            · exact ⟨i, (Sum.inr_injective h').symm⟩
    · refine key _ (Sum.elim (fun i => Sum.inl (g - B i)) fun i => Sum.inr (g - A i)) ?_ ?_
      · rintro (i | i) (i' | i') h'
        · rw [hB (sub_right_injective (Sum.inl_injective h'))]
        · cases h'
        · cases h'
        · rw [hA (sub_right_injective (Sum.inr_injective h'))]
      · rintro (q | q)
        · constructor
          · rintro ⟨i, rfl⟩; exact ⟨Sum.inl i, by simp⟩
          · rintro ⟨i | i, h'⟩
            · exact ⟨i, by rw [← Sum.inl_injective h', sub_add_cancel]⟩
            · cases h'
        · constructor
          · rintro ⟨i, rfl⟩; exact ⟨Sum.inr i, by simp⟩
          · rintro ⟨i | i, h'⟩
            · cases h'
            · exact ⟨i, by rw [← Sum.inr_injective h', sub_add_cancel]⟩
  · intro q
    have h1 : ∀ c, (∃ j, e j = c) := fun c => ⟨e.symm c, e.apply_symm_apply c⟩
    have h2 : (Finset.univ.filter fun j => H j q ≠ 0).card =
        (Finset.univ.filter fun c => Inc A B c q).card := by
      refine Finset.card_bij (fun j _ => e j) (fun j hj => ?_) (fun _ _ _ _ h => e.injective h) fun c hc => ?_
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hH _ _).mp (Finset.mem_filter.mp hj).2⟩
      · obtain ⟨j, rfl⟩ := h1 c
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hH _ _).mpr (Finset.mem_filter.mp hc).2⟩, rfl⟩
    rw [h2]
    rcases q with q | q
    · refine key _ (Sum.elim (fun i => Sum.inl (q - A i)) fun i => Sum.inr (q + B i)) ?_ ?_
      · rintro (i | i) (i' | i') h'
        · rw [hA (sub_right_injective (Sum.inl_injective h'))]
        · cases h'
        · cases h'
        · rw [hB (add_left_cancel (Sum.inr_injective h'))]
      · rintro (g | g)
        · constructor
          · rintro ⟨i, rfl⟩; exact ⟨Sum.inl i, by simp⟩
          · rintro ⟨i | i, h'⟩
            · exact ⟨i, by rw [← Sum.inl_injective h', sub_add_cancel]⟩
            · cases h'
        · constructor
          · rintro ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩
          · rintro ⟨i | i, h'⟩
            · cases h'
            · exact ⟨i, (Sum.inr_injective h').symm⟩
    · refine key _ (Sum.elim (fun i => Sum.inl (q - B i)) fun i => Sum.inr (q + A i)) ?_ ?_
      · rintro (i | i) (i' | i') h'
        · rw [hB (sub_right_injective (Sum.inl_injective h'))]
        · cases h'
        · cases h'
        · rw [hA (add_left_cancel (Sum.inr_injective h'))]
      · rintro (g | g)
        · constructor
          · rintro ⟨i, rfl⟩; exact ⟨Sum.inl i, by simp⟩
          · rintro ⟨i | i, h'⟩
            · exact ⟨i, by rw [← Sum.inl_injective h', sub_add_cancel]⟩
            · cases h'
        · constructor
          · rintro ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩
          · rintro ⟨i | i, h'⟩
            · cases h'
            · exact ⟨i, (Sum.inr_injective h').symm⟩

/-- **Every exact interleaved circuit for the checks of a bicycle code has at least seven layers with a
CNOT gate.** -/
theorem bicycle_layers (A B : Fin 3 → M)
    (hAB : Function.Injective fun p : Fin 3 × Fin 3 => A p.1 + B p.2) {r T : ℕ}
    {H : Fin r → M ⊕ M → ZMod 2} {kind : Fin r → Bool} (e : Fin r ≃ M ⊕ M)
    (hk : ∀ j, kind j = (e j).isRight) (hH : ∀ j q, H j q ≠ 0 ↔ Inc A B (e j) q)
    (σ : Fin r → ZMod 2) (hC : (cssCode kind H σ).Commuting)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pos : M ⊕ M ↪ V}
    (E : CheckSites G pos H) {N : ℕ} (cd : Coding V N) (S : Schedule H T)
    (hex : (S.circuit kind E cd σ).IsExact (cssCode kind H σ)) :
    7 ≤ (S.circuit kind E cd σ).worstLayersWith QOp.IsCNOT := by
  have h0 : ∃ j q, H j q ≠ 0 := ⟨e.symm (Sum.inl 0), Sum.inl (0 + A 0), (hH _ _).mpr (by
    rw [e.apply_symm_apply]; exact ⟨0, rfl⟩)⟩
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) h0.choose.2
  rw [(S.counts kind E cd σ hr).2.2.1]
  obtain ⟨S', hS'⟩ := S.compress_balanced kind h0 ((interleaved_exact_iff S kind E cd σ hC).mp hex)
  exact bicycle_seven A B hAB e hk hH S' hS'

end Bicycle

/-! ### The two codes -/

section Codes

/-- The element of the group with given exponents. -/
def expo (l m : ℕ) [NeZero l] [NeZero m] (t : ℕ × ℕ) : Fin l × Fin m := (Fin.ofNat l t.1, Fin.ofNat m t.2)

/-- The terms of `A = x³ + y + y²`. -/
def termA (l m : ℕ) [NeZero l] [NeZero m] : Fin 3 → Fin l × Fin m :=
  fun i => expo l m (![(3, 0), (0, 1), (0, 2)] i)

/-- The terms of `B = y³ + x + x²`. -/
def termB (l m : ℕ) [NeZero l] [NeZero m] : Fin 3 → Fin l × Fin m :=
  fun i => expo l m (![(0, 3), (1, 0), (2, 0)] i)

/-- The nine products are distinct for `x⁶ = y⁶ = 1`. -/
theorem nine_72 : Function.Injective fun p : Fin 3 × Fin 3 => termA 6 6 p.1 + termB 6 6 p.2 := by
  decide +kernel

/-- The nine products are distinct for `x⁹ = y⁶ = 1`. -/
theorem nine_108 : Function.Injective fun p : Fin 3 × Fin 3 => termA 9 6 p.1 + termB 9 6 p.2 := by
  decide +kernel

variable (l m : ℕ) [NeZero l] [NeZero m]

lemma hits_iff (a : Fin 3 → ℕ × ℕ) (g q : Fin l × Fin m) :
    hits (List.ofFn a) g q = true ↔ ∃ i, q = g + expo l m (a i) := by
  unfold hits
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' a t).mp ht
    refine ⟨i, ?_⟩
    obtain ⟨h1, h2⟩ := of_decide_eq_true h
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change q.1.1 = (g.1.1 + (a i).1 % l) % l
      rw [Nat.add_mod_mod, h1]
    · change q.2.1 = (g.2.1 + (a i).2 % m) % m
      rw [Nat.add_mod_mod, h2]
  · rintro ⟨i, rfl⟩
    refine ⟨a i, (List.mem_ofFn' a _).mpr ⟨i, rfl⟩, decide_eq_true ⟨?_, ?_⟩⟩
    · change (g.1.1 + (a i).1) % l = (g.1.1 + (a i).1 % l) % l
      rw [Nat.add_mod_mod]
    · change (g.2.1 + (a i).2) % m = (g.2.1 + (a i).2 % m) % m
      rw [Nat.add_mod_mod]

/-- The checks in the order of the archived matrices. -/
def bbIndex : Fin (m * l + m * l) ≃ BD l m where
  toFun j := (bbCoding l m).dec j.1
  invFun c := ⟨(bbCoding l m).enc c, (bbCoding l m).enc_lt c⟩
  left_inv j := Fin.ext ((bbCoding l m).enc_dec j.1 j.2)
  right_inv c := (bbCoding l m).dec_enc c

lemma bbKind_eq (j : Fin (m * l + m * l)) : bbKind l m j = (bbIndex l m j).isRight := by
  change Nat.ble (m * l) j.1 = Sum.isRight (if j.1 < m * l then Sum.inl _ else Sum.inr _)
  by_cases h : j.1 < m * l
  · rw [if_pos h]
    change Nat.ble (m * l) j.1 = false
    rw [Bool.eq_false_iff]
    intro h'
    have := Nat.le_of_ble_eq_true h'
    omega
  · rw [if_neg h]
    exact Nat.ble_eq_true_of_le (by omega)

lemma bbRow_iff (j : Fin (m * l + m * l)) (q : BD l m) :
    bbRow l m polyA polyB j q ≠ 0 ↔ Inc (termA l m) (termB l m) (bbIndex l m j) q := by
  have h1 : bbRow l m polyA polyB j q ≠ 0 ↔ bbEntry polyA polyB (bbIndex l m j) q = true := by
    change (if bbEntry polyA polyB (bbIndex l m j) q = true then (1 : ZMod 2) else 0) ≠ 0 ↔ _
    split_ifs with h <;> simp [h]
  rw [h1]
  have hA : polyA = List.ofFn ![(3, 0), (0, 1), (0, 2)] := rfl
  have hB : polyB = List.ofFn ![(0, 3), (1, 0), (2, 0)] := rfl
  rcases bbIndex l m j with g | g <;> rcases q with q | q
  · change hits polyA g q = true ↔ _
    rw [hA]; exact hits_iff l m _ g q
  · change hits polyB g q = true ↔ _
    rw [hB]; exact hits_iff l m _ g q
  · change hits polyB q g = true ↔ _
    rw [hB]; exact hits_iff l m _ q g
  · change hits polyA q g = true ↔ _
    rw [hA]; exact hits_iff l m _ q g

/-- **The least number of CNOT layers of an interleaved schedule is seven.** -/
structure SevenMinimum (σ : Fin (m * l + m * l) → ZMod 2) : Prop where
  /-- Every exact circuit with one check qubit for each check and one CNOT gate for each edge of the Tanner
  graph has at least seven layers with a CNOT gate, on every hardware graph that contains these edges. -/
  lower : ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pos : BD l m ↪ V}
    (E : CheckSites G pos (bbRow l m polyA polyB)) {N : ℕ} (cd : Coding V N) {T : ℕ}
    (S : Schedule (bbRow l m polyA polyB) T),
    (S.circuit (bbKind l m) E cd σ).IsExact (bbCode l m polyA polyB σ) →
      7 ≤ (S.circuit (bbKind l m) E cd σ).worstLayersWith QOp.IsCNOT
  /-- Seven layers are attained on the Tanner graph. -/
  attained : ∃ S : Schedule (bbRow l m polyA polyB) 7, ∃ c : HwCircuit (tanner (bbCode l m polyA polyB σ))
      (tannerPos (bbCode l m polyA polyB σ)) (Fin (m * l + m * l) → ZMod 2),
    c = S.circuit (bbKind l m) (tannerSites (bbKind l m) (bbRow l m polyA polyB) σ) (codingOf _) σ ∧
    c.IsExact (bbCode l m polyA polyB σ) ∧ c.AllPrims ProgramGate ∧ CountsPreparation c ∧
    c.worstLayersWith QOp.IsCNOT = 7 ∧ c.T2 = 7 ∧ c.depth = 9
  /-- Every check has six data qubits. -/
  check_degree : ∀ j, (Finset.univ.filter fun q => bbRow l m polyA polyB j q ≠ 0).card = 6
  /-- Every data qubit has six checks. -/
  data_degree : ∀ q, (Finset.univ.filter fun j => bbRow l m polyA polyB j q ≠ 0).card = 6

theorem bb_minimum (hnine : Function.Injective fun p : Fin 3 × Fin 3 => termA l m p.1 + termB l m p.2)
    (σ : Fin (m * l + m * l) → ZMod 2) (hC : (bbCode l m polyA polyB σ).Commuting) : SevenMinimum l m σ := by
  obtain ⟨d1, d2⟩ := bicycle_degree _ _ hnine (bbIndex l m) (bbRow_iff l m)
  refine ⟨fun E N cd T S hex => ?_, ?_, d1, d2⟩
  · exact bicycle_layers _ _ hnine (bbIndex l m) (bbKind_eq l m) (bbRow_iff l m) σ hC E cd S hex
  · obtain ⟨S, -, h1, h2⟩ := bicycle_schedule _ _ hnine (bbIndex l m) (bbKind_eq l m) (bbRow_iff l m)
    have hr : 0 < m * l + m * l := by
      have h3 := Nat.pos_of_ne_zero (NeZero.ne l)
      have h4 := Nat.pos_of_ne_zero (NeZero.ne m)
      positivity
    obtain ⟨h3, h4, -⟩ := S.counts (bbKind l m) (tannerSites (bbKind l m) (bbRow l m polyA polyB) σ)
      (codingOf _) σ hr
    obtain ⟨h5, h6, h7⟩ := S.counts_eq (bbKind l m) (tannerSites (bbKind l m) (bbRow l m polyA polyB) σ)
      (codingOf _) σ hr h2
    exact ⟨S, _, rfl, S.exact_of_balanced _ _ _ σ hC h1, h3, h4, h5, h6, h7⟩

/-- **Seven layers are optimal for the `[[72, 12, 6]]` code** among the exact interleaved schedules for the
given checks. -/
theorem bb72_minimum (σ : Fin (6 * 6 + 6 * 6) → ZMod 2) : SevenMinimum 6 6 σ :=
  bb_minimum 6 6 nine_72 σ (Bb72.row σ).commuting

/-- **Seven layers are optimal for the `[[108, 8, 10]]` code** among the exact interleaved schedules for the
given checks. -/
theorem bb108_minimum (σ : Fin (6 * 9 + 6 * 9) → ZMod 2) : SevenMinimum 9 6 σ :=
  bb_minimum 9 6 nine_108 σ (Bb108.row σ).commuting

end Codes

end C3
