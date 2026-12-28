import C3.New.LegSearch
import C3.New.Window

/-!
# The numbers `λ(A,B)` on a strip

For sets `A` of inputs and `B` of outputs in a strip of data qubits, `λ(A,B) = rank R_U - |A| - |B|` depends only on the
checks that act on the strip and on the restrictions of the logical operators to it (Appendix F, "Independence of the
length").  `legRows` is the list of the restricted stabilizers as bit masks, and `strip_rank` computes `λ(A,B)` from it.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Linear algebra -/

/-- Two linear maps with the same kernel on a subspace have images of the same dimension. -/
lemma finrank_map_congr {V W W' : Type} [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] [AddCommGroup W]
    [Module (ZMod 2) W] [AddCommGroup W'] [Module (ZMod 2) W'] (E : Submodule (ZMod 2) V) (f : V →ₗ[ZMod 2] W) (g : V →ₗ[ZMod 2] W')
    (h : ∀ v ∈ E, f v = 0 ↔ g v = 0) : Module.finrank (ZMod 2) (E.map f) = Module.finrank (ZMod 2) (E.map g) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict E)
  have h2 := LinearMap.finrank_range_add_finrank_ker (g.domRestrict E)
  have h3 : LinearMap.ker (f.domRestrict E) = LinearMap.ker (g.domRestrict E) := by
    ext v
    exact h v.1 v.2
  rw [LinearMap.range_domRestrict] at h1 h2
  rw [h3] at h1
  omega

/-- `λ(A,B) + |A| + |B|` is the dimension of the stabilizers restricted to the selected legs. -/
lemma demand_res {S : Submodule (ZMod 2) (BinVec D)} (hS : S ≤ normalizer S) (A B : Finset D) :
    demand S A B + (A.card + B.card) =
      Module.finrank (ZMod 2) ((choi S).map (res fun c : (D ⊕ D) × Fin 2 => c.1 ∈ B.disjSum A)) := by
  let b := Module.finBasis (ZMod 2) (choi S)
  let R : Matrix (Fin (Module.finrank (ZMod 2) (choi S))) ((D ⊕ D) × Fin 2) (ZMod 2) := fun i => (b i : BinVec (D ⊕ D))
  have hR : Submodule.span (ZMod 2) (Set.range R) = choi S := by
    have h1 : Set.range R = (choi S).subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  rw [(demand_rank hS R hR A B).2.2]
  have h2 := row_dim R fun c => c.1 ∈ B.disjSum A
  rw [hR] at h2
  exact (rank_inst _ _ _).trans h2.symm

/-- A stabilizer space with two anticommuting logical operators. -/
lemma normalizer_two {S : Submodule (ZMod 2) (BinVec D)} (hS : S ≤ normalizer S) {u v : BinVec D} (hu : u ∈ normalizer S)
    (hv : v ∈ normalizer S) (huv : symp u v = 1) (hd : Module.finrank (ZMod 2) (normalizer S) = Module.finrank (ZMod 2) S + 2) :
    normalizer S = S ⊔ Submodule.span (ZMod 2) (Set.range ![u, v]) := by
  have hself : ∀ w : BinVec D, symp w w = 0 := fun w => by
    unfold symp
    exact Finset.sum_eq_zero fun q _ => by rw [mul_comm]; exact CharTwo.add_self_eq_zero _
  have hvu : symp v u = 1 := by rw [Upstream.Lemma33.l33_symp_comm, huv]
  have key : ∀ a b : ZMod 2, a • u + b • v ∈ S → a = 0 ∧ b = 0 := by
    intro a b h
    have h1 := (mem_normalizer _ _).mp hv _ h
    have h2 := (mem_normalizer _ _).mp hu _ h
    rw [Upstream.Lemma33.l33_symp_add_left, Upstream.Lemma33.l33_symp_smul_left, Upstream.Lemma33.l33_symp_smul_left, huv, hself,
      smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero] at h1
    rw [Upstream.Lemma33.l33_symp_add_left, Upstream.Lemma33.l33_symp_smul_left, Upstream.Lemma33.l33_symp_smul_left, hvu, hself,
      smul_eq_mul, smul_eq_mul, mul_one, mul_zero, zero_add] at h2
    exact ⟨h1, h2⟩
  have hind : LinearIndependent (ZMod 2) ![u, v] := by
    refine LinearIndependent.pair_iff.mpr fun a b h => key a b ?_
    rw [h]
    exact Submodule.zero_mem _
  have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ![u, v])) = 2 := by
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  have h2 : S ⊓ Submodule.span (ZMod 2) (Set.range ![u, v]) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hx2
    rw [Fin.sum_univ_two] at hc
    change c 0 • u + c 1 • v = x at hc
    obtain ⟨h3, h4⟩ := key (c 0) (c 1) (by rw [hc]; exact hx1)
    rw [← hc, h3, h4, zero_smul, zero_smul, add_zero]
  have h3 : S ⊔ Submodule.span (ZMod 2) (Set.range ![u, v]) ≤ normalizer S := by
    refine sup_le hS (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hu
    · exact hv
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span (ZMod 2) (Set.range ![u, v]))
  rw [h2, finrank_bot, h1] at h4
  exact (Submodule.eq_of_le_of_finrank_eq h3 (by omega)).symm

/-- **Generators of the stabilizers of `|Π_s⟩⟩`**: the checks on each copy, and the logical operators on both. -/
lemma choi_span (C : PauliList D) {m : ℕ} (L : Fin m → BinVec D)
    (hN : normalizer C.space = C.space ⊔ Submodule.span (ZMod 2) (Set.range L)) (hC : C.space ≤ normalizer C.space) :
    choi C.space = Submodule.span (ZMod 2) (Set.range (fun a => join (C.bin a) 0) ∪ Set.range (fun a => join 0 (C.bin a)) ∪
      Set.range fun i => join (L i) (L i)) := by
  let f : BinVec D →ₗ[ZMod 2] BinVec (D ⊕ D) :=
    { toFun := fun u => join u 0
      map_add' := fun u v => by rw [join_add, add_zero]
      map_smul' := fun c u => by
        funext x
        obtain ⟨q | q, i⟩ := x
        · rfl
        · exact (smul_zero c).symm }
  let g : BinVec D →ₗ[ZMod 2] BinVec (D ⊕ D) :=
    { toFun := fun u => join 0 u
      map_add' := fun u v => by rw [join_add, add_zero]
      map_smul' := fun c u => by
        funext x
        obtain ⟨q | q, i⟩ := x
        · exact (smul_zero c).symm
        · rfl }
  let d : BinVec D →ₗ[ZMod 2] BinVec (D ⊕ D) :=
    { toFun := fun u => join u u
      map_add' := fun u v => by rw [join_add]
      map_smul' := fun c u => by
        funext x
        obtain ⟨q | q, i⟩ := x <;> rfl }
  have hspan : Submodule.span (ZMod 2) (Set.range (fun a => join (C.bin a) 0) ∪ Set.range (fun a => join 0 (C.bin a)) ∪
      Set.range fun i => join (L i) (L i)) = C.space.map f ⊔ C.space.map g ⊔ (Submodule.span (ZMod 2) (Set.range L)).map d := by
    unfold PauliList.space
    rw [Submodule.map_span, Submodule.map_span, Submodule.map_span, ← Submodule.span_union, ← Submodule.span_union, ← Set.range_comp,
      ← Set.range_comp, ← Set.range_comp]
    rfl
  rw [hspan]
  refine le_antisymm (fun w hw => ?_) ?_
  · obtain ⟨s, hs, l, hl, hsl⟩ := Submodule.mem_sup.mp (hN ▸ hw.1)
    have h1 : inPart w = l + (s + (outPart w + inPart w)) := by
      rw [← add_assoc, add_comm l s, hsl, ← add_assoc, add_self_vec, zero_add]
    have h2 : w = join s 0 + join 0 (s + (outPart w + inPart w)) + join l l := by
      rw [join_add, join_add, add_zero, zero_add, hsl, add_comm _ l, ← h1, join_parts]
    rw [h2]
    refine Submodule.add_mem_sup (Submodule.add_mem_sup ⟨s, hs, rfl⟩ ⟨_, C.space.add_mem hs hw.2, rfl⟩) ⟨l, hl, rfl⟩
  · refine sup_le (sup_le ?_ ?_) ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨hC hu, by change u + 0 ∈ C.space; rwa [add_zero]⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨Submodule.zero_mem _, by change 0 + u ∈ C.space; rwa [zero_add]⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hN]
        exact Submodule.mem_sup_right hu
      · change u + u ∈ C.space
        rw [add_self_vec]
        exact Submodule.zero_mem _

/-! ### Legs as bits -/

/-- A leg of the strip with a type: the number of the data qubit, `0` for the input and `1` for the output, and the
type. -/
abbrev Leg (n : ℕ) := (Fin n × Fin 2) × Fin 2

/-- The bit of a leg.  The type `t` has the lower bits. -/
def legBit (n : ℕ) (t : Fin 2) (k : Leg n) : ℕ := k.1.1 + (n * k.1.2 + 2 * n * (if k.2 = t then 0 else 1))

/-- The leg of the vector. -/
def legSite {n : ℕ} (dq : ℕ → D) (k : Leg n) : (D ⊕ D) × Fin 2 :=
  (if k.1.2 = 0 then Sum.inr (dq k.1.1) else Sum.inl (dq k.1.1), k.2)

lemma legBit_lt {n : ℕ} (t : Fin 2) (k : Leg n) : legBit n t k < 4 * n := by
  obtain ⟨⟨i, o⟩, b⟩ := k
  unfold legBit
  have hi := i.2
  have ho : (o : ℕ) = 0 ∨ (o : ℕ) = 1 := by omega
  dsimp only
  rcases ho with h | h <;> rw [h] <;> split_ifs <;> omega

lemma legBit_surj {n : ℕ} (t : Fin 2) (x : ℕ) (hx : x < 4 * n) : ∃ k, legBit n t k = x := by
  have h1 : t + 1 ≠ t := by revert t; decide
  by_cases c1 : x < n
  · exact ⟨((⟨x, c1⟩, 0), t), by simp [legBit]⟩
  by_cases c2 : x < 2 * n
  · exact ⟨((⟨x - n, by omega⟩, 1), t), by simp [legBit]; omega⟩
  by_cases c3 : x < 3 * n
  · exact ⟨((⟨x - 2 * n, by omega⟩, 0), t + 1), by simp [legBit]; omega⟩
  · exact ⟨((⟨x - 3 * n, by omega⟩, 1), t + 1), by simp [legBit]; omega⟩

lemma testBit_high {n A x : ℕ} (hA : A < 2 ^ n) (hx : n ≤ x) : A.testBit x = false :=
  Nat.testBit_lt_two_pow (hA.trans_le (Nat.pow_le_pow_right (by norm_num) hx))

/-- The bits of a mask at the legs of one copy and one type. -/
lemma vecOf_shift {n m : ℕ} (hm : m < 2 ^ n) (t o b : Fin 2) :
    vecOf (legBit n t) (m <<< (n * o + 2 * n * (if b = t then 0 else 1))) =
      fun k : Leg n => if k.1.2 = o ∧ k.2 = b then bz (m.testBit k.1.1) else 0 := by
  funext k
  obtain ⟨⟨i, o'⟩, b'⟩ := k
  unfold vecOf legBit
  dsimp only
  have hi := i.2
  rw [Nat.testBit_shiftLeft]
  have hbz : ∀ x : Bool, (if x = true then (1 : ZMod 2) else 0) = bz x := by decide
  rw [hbz]
  by_cases h : o' = o ∧ b' = b
  · refine Eq.trans ?_ (if_pos h).symm
    obtain ⟨rfl, rfl⟩ := h
    rw [decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel]
  · refine Eq.trans ?_ (if_neg h).symm
    have hz : ((i : ℕ) + (n * o' + 2 * n * (if b' = t then 0 else 1)) < n * o + 2 * n * (if b = t then 0 else 1)) ∨
        n * o + 2 * n * (if b = t then 0 else 1) + n ≤ i + (n * o' + 2 * n * (if b' = t then 0 else 1)) := by
      have h1 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases h1 o with rfl | rfl <;> rcases h1 o' with rfl | rfl <;> rcases h1 b with rfl | rfl <;> rcases h1 b' with rfl | rfl <;>
        rcases h1 t with rfl | rfl <;> simp at h ⊢ <;> omega
    rcases hz with hz | hz
    · rw [decide_eq_false (by omega), Bool.false_and]
      rfl
    · rw [testBit_high hm (by omega), Bool.and_false]
      rfl

lemma testBit_legMask {n A B : ℕ} (hA : A < 2 ^ n) (hB : B < 2 ^ n) (t : Fin 2) (k : Leg n) :
    (legMask n A B).testBit (legBit n t k) = if k.1.2 = 0 then A.testBit k.1.1 else B.testBit k.1.1 := by
  obtain ⟨⟨i, o⟩, b⟩ := k
  unfold legMask legBit
  rw [force_eq]
  have hi := i.2
  have ho : (o : ℕ) = 0 ∨ (o : ℕ) = 1 := by omega
  have low : (A ||| (B <<< n)).testBit (i + n * o) = if o = 0 then A.testBit i else B.testBit i := by
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    rcases ho with h | h
    · have h1 : o = 0 := Fin.ext h
      rw [if_pos h1, h, mul_zero, add_zero, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
    · have h1 : o ≠ 0 := fun h2 => by rw [h2] at h; exact absurd h (by decide)
      rw [if_neg h1, h, mul_one, testBit_high hA (by omega), decide_eq_true (by omega), Nat.add_sub_cancel, Bool.true_and,
        Bool.false_or]
  have high : ∀ x, 2 * n ≤ x → (A ||| (B <<< n)).testBit x = false := fun x hx => by
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_high hA (by omega), testBit_high hB (show n ≤ x - n by omega), Bool.and_false,
      Bool.or_false]
  change ((A ||| (B <<< n)) ||| ((A ||| (B <<< n)) <<< (2 * n))).testBit (i + (n * o + 2 * n * if b = t then 0 else 1)) = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hb : b = t
  · rw [if_pos hb, mul_zero, add_zero, low, decide_eq_false (by rcases ho with h | h <;> rw [h] <;> omega), Bool.false_and,
      Bool.or_false]
  · rw [if_neg hb, mul_one, high _ (by omega), decide_eq_true (by omega), Bool.true_and, Bool.false_or,
      show (i : ℕ) + (n * o + 2 * n) - 2 * n = i + n * o by omega, low]

lemma legMask_lt {n A B : ℕ} (hA : A < 2 ^ n) (hB : B < 2 ^ n) : legMask n A B < 2 ^ (4 * n) := by
  unfold legMask
  rw [force_eq]
  have h1 : A ||| (B <<< n) < 2 ^ (2 * n) := by
    refine Nat.or_lt_two_pow (hA.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) ?_
    rw [Nat.shiftLeft_eq, two_mul, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hB (Nat.two_pow_pos n)
  change (A ||| (B <<< n)) ||| ((A ||| (B <<< n)) <<< (2 * n)) < _
  refine Nat.or_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) ?_
  rw [Nat.shiftLeft_eq, show 4 * n = 2 * n + 2 * n by ring, pow_add]
  exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)

/-- **The number `λ(A,B)` on a strip**, from the restricted stabilizers. -/
theorem strip_rank {C : PauliList D} (hC : C.Commuting) {n q : ℕ} {wide : List ℕ} {dq : ℕ → D} {cq : ℕ → Fin C.r}
    (hS : Strip C n q wide dq cq) (hn : 0 < n) {t : Fin 2} {rows : List ℕ}
    (hrows : (choi C.space).map (LinearMap.funLeft (ZMod 2) (ZMod 2) (legSite (n := n) dq)) = spanL (legBit n t) rows) {T m : ℕ}
    (hT : packR (4 * n) rows = T) (hm : rows.length = m) (A : ℕ) (hA : A < 2 ^ n) (B : ℕ) (hB : B < 2 ^ n) :
    demand C.space (dSet n dq A) (dSet n dq B) + (pc n A 0 + pc n B 0) = rankAt n m T (ones (4 * n) m) A B := by
  subst hm
  subst hT
  rw [← card_data hS A, ← card_data hS B, demand_res (isotropic_space hC)]
  let μ : (Leg n → ZMod 2) →ₗ[ZMod 2] (Leg n → ZMod 2) :=
    { toFun := fun v k => if (legMask n A B).testBit (legBit n t k) then v k else 0
      map_add' := fun v w => by
        funext k
        change (if _ then v k + w k else 0) = (if _ then v k else 0) + if _ then w k else 0
        split_ifs <;> simp
      map_smul' := fun c v => by
        funext k
        change (if _ then c * v k else 0) = c * if _ then v k else 0
        split_ifs <;> simp }
  have h1 := finrank_map_congr (choi C.space) (res fun c : (D ⊕ D) × Fin 2 => c.1 ∈ (dSet n dq B).disjSum (dSet n dq A))
    (μ ∘ₗ LinearMap.funLeft (ZMod 2) (ZMod 2) (legSite (n := n) dq)) fun v _ => by
      constructor
      · intro h
        funext k
        change (if (legMask n A B).testBit (legBit n t k) then v (legSite dq k) else 0) = 0
        rw [testBit_legMask hA hB]
        by_cases ho : k.1.2 = 0
        · rw [if_pos ho]
          split_ifs with h2
          · refine congrFun h ⟨legSite dq k, ?_⟩
            unfold legSite
            rw [if_pos ho]
            exact Finset.inr_mem_disjSum.mpr ((mem_data hS k.1.1.2).mpr h2)
          · rfl
        · rw [if_neg ho]
          split_ifs with h2
          · refine congrFun h ⟨legSite dq k, ?_⟩
            unfold legSite
            rw [if_neg ho]
            exact Finset.inl_mem_disjSum.mpr ((mem_data hS k.1.1.2).mpr h2)
          · rfl
      · intro h
        funext c
        obtain ⟨⟨d | d, b⟩, hc⟩ := c
        · obtain ⟨i, hi, h2, rfl⟩ := (mem_dSet n dq).mp (Finset.inl_mem_disjSum.mp hc)
          have h3 := congrFun h ((⟨i, hi⟩, 1), b)
          change (if (legMask n A B).testBit (legBit n t _) then v (legSite dq _) else 0) = 0 at h3
          have h4 : ¬ (((⟨i, hi⟩, 1), b) : Leg n).1.2 = 0 := by
            change ¬ (1 : Fin 2) = 0
            decide
          rw [testBit_legMask hA hB, if_neg h4, if_pos h2] at h3
          exact h3
        · obtain ⟨i, hi, h2, rfl⟩ := (mem_dSet n dq).mp (Finset.inr_mem_disjSum.mp hc)
          have h3 := congrFun h ((⟨i, hi⟩, 0), b)
          change (if (legMask n A B).testBit (legBit n t _) then v (legSite dq _) else 0) = 0 at h3
          rw [testBit_legMask hA hB, if_pos rfl, if_pos h2] at h3
          exact h3
  rw [h1, Submodule.map_comp, hrows, spanL_eq_range, Submodule.map_span, ← Set.range_comp]
  unfold rankAt
  rw [force_eq, force_eq]
  have h2 := prank_restrict (e := legBit n t) (S := 4 * n) (by omega) (legBit_lt t) (legBit_surj t) rows (legMask n A B) 0
  rw [Nat.mod_eq_of_lt (legMask_lt hA hB), zero_add] at h2
  exact h2.symm

/-! ### Windows of a CSS code -/

/-- An operator with one type of Pauli factors. -/
def typed (b : Fin 2) (f : D → ZMod 2) : BinVec D := fun c => if c.2 = b then f c.1 else 0

/-- The masks of the checks, with a bit for data qubits outside the window. -/
def widen (n outs : ℕ) (sup : List ℕ) : List ℕ :=
  (List.range sup.length).map fun a => Nat.lor (sup.getD a 0) (if outs.testBit a then 2 ^ n else 0)

/-- **The restrictions of the stabilizers of `|Π_s⟩⟩` to the legs of the strip**: the checks on the inputs, the checks on
the outputs, and two logical operators on both.  The bits of `ty` say which checks have the type with the upper
bits. -/
def legRows (n ty : ℕ) (sup : List ℕ) (gx gz : ℕ) : List ℕ :=
  ((List.range sup.length).map fun a => Nat.shiftLeft (sup.getD a 0) (if ty.testBit a then 2 * n else 0)) ++
    ((List.range sup.length).map fun a => Nat.shiftLeft (sup.getD a 0) (n + if ty.testBit a then 2 * n else 0)) ++
      [Nat.lor gx (Nat.shiftLeft gx n), Nat.shiftLeft (Nat.lor gz (Nat.shiftLeft gz n)) (2 * n)]

section Css

variable {r : ℕ} {kind : Fin r → Bool} {H : Fin r → D → ZMod 2} {σ : Fin r → ZMod 2} {n q outs : ℕ} {sup : List ℕ}
  {dq : ℕ → D} {cq : ℕ → Fin r}

lemma getD_widen {a : ℕ} (ha : a < sup.length) :
    (widen n outs sup).getD a 0 = Nat.lor (sup.getD a 0) (if outs.testBit a then 2 ^ n else 0) := by
  unfold widen
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]
  rfl

/-- A window is a strip. -/
lemma window_strip (W : Window H n q outs sup dq cq) : Strip (cssCode kind H σ) n q (widen n outs sup) dq cq where
  size := by
    unfold widen
    rw [List.length_map, List.length_range, W.size]
  small a ha := by
    rw [getD_widen (W.size ▸ ha)]
    refine Nat.or_lt_two_pow ((W.small a ha).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))) ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · exact Nat.two_pow_pos _
  data_inj := W.data_inj
  check_inj := W.check_inj
  inside a ha i hi h := by
    have h1 := tanner_css_adj.mp h
    rw [W.row a ha i hi] at h1
    rw [getD_widen (W.size ▸ ha)]
    change (sup.getD a 0 ||| (if outs.testBit a then 2 ^ n else 0)).testBit i = true
    rw [Nat.testBit_or]
    cases h2 : (sup.getD a 0).testBit i
    · rw [h2] at h1
      exact absurd rfl h1
    · rfl
  outside a ha d h hd := by
    rw [getD_widen (W.size ▸ ha)]
    change (sup.getD a 0 ||| (if outs.testBit a then 2 ^ n else 0)).testBit n = true
    rw [Nat.testBit_or]
    cases h2 : outs.testBit a
    · obtain ⟨i, hi, h3⟩ := W.check_adj a ha h2 d (tanner_css_adj.mp h)
      exact absurd h3 (hd i hi)
    · rw [if_pos rfl, Nat.testBit_two_pow_self, Bool.or_true]
  listed i hi j h := W.data_adj i hi j (tanner_css_adj.mp h)

lemma pull_out (b : Fin 2) (f : D → ZMod 2) :
    LinearMap.funLeft (ZMod 2) (ZMod 2) (legSite (n := n) dq) (join (typed b f) 0) =
      fun k => if k.1.2 = 1 ∧ k.2 = b then f (dq k.1.1) else 0 := by
  funext k
  change join (typed b f) 0 (legSite dq k) = _
  unfold legSite join typed
  have ho : k.1.2 = 0 ∨ k.1.2 = 1 := by generalize k.1.2 = o; revert o; decide
  rcases ho with ho | ho
  · rw [ho, if_pos rfl, if_neg fun h => absurd h.1 (by decide)]
    rfl
  · rw [ho, if_neg (by decide)]
    simp

lemma pull_in (b : Fin 2) (f : D → ZMod 2) :
    LinearMap.funLeft (ZMod 2) (ZMod 2) (legSite (n := n) dq) (join 0 (typed b f)) =
      fun k => if k.1.2 = 0 ∧ k.2 = b then f (dq k.1.1) else 0 := by
  funext k
  change join 0 (typed b f) (legSite dq k) = _
  unfold legSite join typed
  have ho : k.1.2 = 0 ∨ k.1.2 = 1 := by generalize k.1.2 = o; revert o; decide
  rcases ho with ho | ho
  · rw [ho, if_pos rfl]
    simp
  · rw [ho, if_neg (by decide), if_neg fun h => absurd h.1 (by decide)]
    rfl

lemma vecOf_both {m : ℕ} (hm : m < 2 ^ n) (t b : Fin 2) (f : D → ZMod 2) (hf : ∀ i < n, f (dq i) = bz (m.testBit i)) :
    vecOf (legBit n t) ((m ||| (m <<< n)) <<< (2 * n * (if b = t then 0 else 1))) =
      LinearMap.funLeft (ZMod 2) (ZMod 2) (legSite (n := n) dq) (join (typed b f) (typed b f)) := by
  have h1 : (m ||| (m <<< n)) <<< (2 * n * (if b = t then 0 else 1)) =
      (m <<< (n * (0 : Fin 2) + 2 * n * (if b = t then 0 else 1))) ||| (m <<< (n * (1 : Fin 2) + 2 * n * (if b = t then 0 else 1))) := by
    rw [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add]
    simp
  have h2 : ∀ x y : ℕ, ∀ k : Leg n, vecOf (legBit n t) (x ||| y) k =
      if x.testBit (legBit n t k) = true ∨ y.testBit (legBit n t k) = true then 1 else 0 := fun x y k => by
    unfold vecOf
    simp only [Nat.testBit_or, Bool.or_eq_true]
  have h3 : join (typed b f) (typed b f) = join (typed b f) 0 + join 0 (typed b f) := by rw [join_add, add_zero, zero_add]
  rw [h1, h3, map_add, pull_out, pull_in]
  funext k
  rw [h2]
  have e0 := congrFun (vecOf_shift hm t 0 b) k
  have e1 := congrFun (vecOf_shift hm t 1 b) k
  change (if _ then (1 : ZMod 2) else 0) = _ at e0 e1
  change _ = (if k.1.2 = 1 ∧ k.2 = b then f (dq k.1.1) else 0) + if k.1.2 = 0 ∧ k.2 = b then f (dq k.1.1) else 0
  rw [hf _ k.1.1.2]
  have ho : k.1.2 = 0 ∨ k.1.2 = 1 := by generalize k.1.2 = o; revert o; decide
  have key : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (x y : ZMod 2), (if P then (1 : ZMod 2) else 0) = x → (if Q then (1 : ZMod 2) else 0) = y →
      (x = 0 ∨ y = 0) → (if P ∨ Q then (1 : ZMod 2) else 0) = y + x := by
    intro P Q _ _ x y hP hQ h
    subst hP
    subst hQ
    by_cases p : P <;> by_cases q : Q <;> simp_all
  refine key _ _ _ _ e0 e1 ?_
  rcases ho with ho | ho
  · exact Or.inr (if_neg fun h => absurd (ho.symm.trans h.1) (by decide))
  · exact Or.inl (if_neg fun h => absurd (ho.symm.trans h.1) (by decide))

/-- **The restricted stabilizers of a CSS code on a window.**  The code has two logical operators `typed t fx` and
`typed (t+1) fz`, whose restrictions to the window are the masks `gx` and `gz`. -/
theorem window_rows (W : Window H n q outs sup dq cq) (hC : (cssCode kind H σ).Commuting) (t : Fin 2) {ty : ℕ}
    (hty : ∀ a < q, ty.testBit a = decide (¬ (bif kind (cq a) then (1 : Fin 2) else 0) = t)) {fx fz : D → ZMod 2}
    (hN : normalizer (cssCode kind H σ).space =
      (cssCode kind H σ).space ⊔ Submodule.span (ZMod 2) (Set.range ![typed t fx, typed (t + 1) fz])) {gx gz : ℕ}
    (hgx : gx < 2 ^ n) (hfx : ∀ i < n, fx (dq i) = bz (gx.testBit i)) (hgz : gz < 2 ^ n)
    (hfz : ∀ i < n, fz (dq i) = bz (gz.testBit i)) :
    (choi (cssCode kind H σ).space).map (LinearMap.funLeft (ZMod 2) (ZMod 2) (legSite (n := n) dq)) =
      spanL (legBit n t) (legRows n ty sup gx gz) := by
  have ht : t + 1 ≠ t := by
    generalize t = s
    revert s
    decide
  have hbin : ∀ a, (cssCode kind H σ).bin a = typed (bif kind a then 1 else 0) (H a) := fun a => rfl
  have hshift : ∀ a < q, (if ty.testBit a then 2 * n else 0) = 2 * n * (if (bif kind (cq a) then (1 : Fin 2) else 0) = t then 0 else 1) := by
    intro a ha
    rw [hty a ha]
    by_cases h : (bif kind (cq a) then (1 : Fin 2) else 0) = t
    · rw [decide_eq_false (not_not.mpr h), if_pos h]
      simp
    · rw [decide_eq_true h, if_neg h]
      simp
  have hrow : ∀ a < q, ∀ o : Fin 2, vecOf (legBit n t) (Nat.shiftLeft (sup.getD a 0) (n * o + if ty.testBit a then 2 * n else 0)) =
      fun k : Leg n => if k.1.2 = o ∧ k.2 = (bif kind (cq a) then (1 : Fin 2) else 0) then H (cq a) (dq k.1.1) else 0 := by
    intro a ha o
    rw [hshift a ha]
    refine (vecOf_shift (W.small a ha) t o _).trans (funext fun k => ?_)
    rw [W.row a ha _ k.1.1.2]
  have hgx' : vecOf (legBit n t) (Nat.lor gx (Nat.shiftLeft gx n)) =
      LinearMap.funLeft (ZMod 2) (ZMod 2) (legSite (n := n) dq) (join (typed t fx) (typed t fx)) := by
    have h := vecOf_both (dq := dq) hgx t t fx hfx
    rw [if_pos rfl, mul_zero, Nat.shiftLeft_zero] at h
    exact h
  have hgz' : vecOf (legBit n t) (Nat.shiftLeft (Nat.lor gz (Nat.shiftLeft gz n)) (2 * n)) =
      LinearMap.funLeft (ZMod 2) (ZMod 2) (legSite (n := n) dq) (join (typed (t + 1) fz) (typed (t + 1) fz)) := by
    have h := vecOf_both (dq := dq) hgz t (t + 1) fz hfz
    rw [if_neg ht, mul_one] at h
    exact h
  rw [choi_span _ _ hN (isotropic_space hC), Submodule.map_span]
  unfold spanL
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨w, hw, rfl⟩
    have hzero : ∀ j, (¬ ∃ a < q, j = cq a) → ∀ i < n, H j (dq i) = 0 := fun j hj i hi => by
      by_contra h
      exact hj (W.data_adj i hi j h)
    rcases hw with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · change LinearMap.funLeft _ _ _ (join ((cssCode kind H σ).bin j) 0) ∈ _
      rw [hbin, pull_out]
      by_cases hj : ∃ a < q, j = cq a
      · obtain ⟨a, ha, rfl⟩ := hj
        refine Submodule.subset_span ⟨_, ?_, hrow a ha 1⟩
        refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_range.mpr (W.size ▸ ha), ?_⟩))
        simp
      · have h1 : (fun k : Leg n => if k.1.2 = 1 ∧ k.2 = (bif kind j then (1 : Fin 2) else 0) then H j (dq k.1.1) else 0) = 0 := by
          funext k
          rw [hzero j hj _ k.1.1.2, ite_self]
          rfl
        rw [h1]
        exact Submodule.zero_mem _
    · change LinearMap.funLeft _ _ _ (join 0 ((cssCode kind H σ).bin j)) ∈ _
      rw [hbin, pull_in]
      by_cases hj : ∃ a < q, j = cq a
      · obtain ⟨a, ha, rfl⟩ := hj
        refine Submodule.subset_span ⟨_, ?_, hrow a ha 0⟩
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_range.mpr (W.size ▸ ha), ?_⟩))
        simp
      · have h1 : (fun k : Leg n => if k.1.2 = 0 ∧ k.2 = (bif kind j then (1 : Fin 2) else 0) then H j (dq k.1.1) else 0) = 0 := by
          funext k
          rw [hzero j hj _ k.1.1.2, ite_self]
          rfl
        rw [h1]
        exact Submodule.zero_mem _
    · fin_cases j
      · exact Submodule.subset_span ⟨_, List.mem_append_right _ (List.mem_cons_self ..), hgx'⟩
      · exact Submodule.subset_span ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hgz'⟩
  · rintro _ ⟨m, hm, rfl⟩
    have hm' : m ∈ legRows n ty sup gx gz := hm
    unfold legRows at hm'
    rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map] at hm'
    rcases hm' with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | h1
    · have ha' : a < q := W.size ▸ List.mem_range.mp ha
      refine Submodule.subset_span ⟨join 0 ((cssCode kind H σ).bin (cq a)), Or.inl (Or.inr ⟨cq a, rfl⟩), ?_⟩
      change LinearMap.funLeft _ _ _ (join 0 (typed (bif kind (cq a) then 1 else 0) (H (cq a)))) = _
      rw [pull_in, ← hrow a ha' 0]
      simp
    · have ha' : a < q := W.size ▸ List.mem_range.mp ha
      refine Submodule.subset_span ⟨join ((cssCode kind H σ).bin (cq a)) 0, Or.inl (Or.inl ⟨cq a, rfl⟩), ?_⟩
      change LinearMap.funLeft _ _ _ (join (typed (bif kind (cq a) then 1 else 0) (H (cq a))) 0) = _
      rw [pull_out, ← hrow a ha' 1]
      simp
    · rw [List.mem_cons, List.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact Submodule.subset_span ⟨_, Or.inr ⟨0, rfl⟩, hgx'.symm⟩
      · exact Submodule.subset_span ⟨_, Or.inr ⟨1, rfl⟩, hgz'.symm⟩

end Css

end C3.Legs
