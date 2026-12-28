import C3.New.GateRanks
import IntrinsicCost.Extraction.Exact

/-!
# Lemma 17: operations on discarded qubits in the last layer

For given observed outcomes the last layer is the last nonempty one.  A site that holds no data
qubit is discarded after an operation of the last layer, because no later operation acts on it.
`remCount L t β` counts the operations of the trajectory `β` that cross `L`, except those of the
last layer that act on such a site.

`lemma_17` : if every two-qubit operation of an exact circuit is a CNOT gate, a CZ gate or a
projective measurement of one two-qubit Pauli operator, then `χ_{Q∩L} ≤ remCount L β` on every
branch of nonzero probability, for all regions at once.

The proof follows the paper.  Relative to a discarded site `a`, each named operation has Kraus
operators `1 ⊗ Q₀ + P_a ⊗ Q₁` with one Pauli operator `P_a` (`Controlled`).  A measurement of `P_a`
just before `a` is discarded changes neither the outcomes nor the map (`sameDisc_ancilla`), and it
turns each such operator into a single product (`dephased_controlled`).
-/

open IntrinsicCutCost Matrix
open CheckP10 (t35_SR t35_Phi)

namespace C3

/-! ### Products of operators on disjoint sites -/

section Disjoint

variable {X : Type} [DecidableEq X] [Fintype X]

open Classical in
lemma embed_mul_disjoint_apply {S S' : Finset X} (h : Disjoint S S')
    (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) (N : Matrix (↥S' → Fin 2) (↥S' → Fin 2) ℂ)
    (x y : X → Fin 2) :
    (embedOp S M * embedOp S' N) x y = if (∀ w, w ∉ S → w ∉ S' → x w = y w) then
      M (restrictCfg S x) (restrictCfg S y) * N (restrictCfg S' x) (restrictCfg S' y) else 0 := by
  have hrest : ∀ u : ↥S → Fin 2, restrictCfg S' (IntrinsicCost.overlay S x u) = restrictCfg S' x :=
    fun u => funext fun s => IntrinsicCost.overlay_of_notMem x u
      fun hs => Finset.disjoint_left.mp h hs s.2
  rw [Matrix.mul_apply, IntrinsicCost.sum_agree_off S x]
  · rw [Finset.sum_eq_single (restrictCfg S y)]
    · rw [IntrinsicCost.embedOp_apply,
        if_pos fun w hw => (IntrinsicCost.overlay_of_notMem x _ hw).symm,
        IntrinsicCost.restrict_overlay, IntrinsicCost.embedOp_apply, hrest]
      have hiff : (∀ w, w ∉ S' → IntrinsicCost.overlay S x (restrictCfg S y) w = y w) ↔
          (∀ w, w ∉ S → w ∉ S' → x w = y w) := by
        constructor
        · intro h1 w hw hw'
          rw [← h1 w hw', IntrinsicCost.overlay_of_notMem _ _ hw]
        · intro h1 w hw'
          by_cases hw : w ∈ S
          · simp [IntrinsicCost.overlay, hw, restrictCfg]
          · rw [IntrinsicCost.overlay_of_notMem _ _ hw, h1 w hw hw']
      by_cases h1 : ∀ w, w ∉ S → w ∉ S' → x w = y w
      · rw [if_pos h1, if_pos (hiff.mpr h1)]
      · rw [if_neg h1, if_neg fun h2 => h1 (hiff.mp h2), mul_zero]
    · intro u _ hu
      rw [IntrinsicCost.embedOp_apply (S := S'), if_neg, mul_zero]
      intro h1
      apply hu
      funext s
      have h2 := h1 s.1 fun hs => Finset.disjoint_left.mp h s.2 hs
      have h3 := congrFun (IntrinsicCost.restrict_overlay S x u) s
      exact h3.symm.trans h2
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  · intro z hz
    rw [IntrinsicCost.embedOp_apply, if_neg hz, zero_mul]

/-- Operators on disjoint sets of sites commute. -/
lemma embed_commute {S S' : Finset X} (h : Disjoint S S')
    (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) (N : Matrix (↥S' → Fin 2) (↥S' → Fin 2) ℂ) :
    Commute (embedOp S M) (embedOp S' N) := by
  classical
  change embedOp S M * embedOp S' N = embedOp S' N * embedOp S M
  ext x y
  rw [embed_mul_disjoint_apply h, embed_mul_disjoint_apply h.symm, mul_comm]
  refine if_congr ⟨fun h w hw hw' => h w hw' hw, fun h w hw hw' => h w hw' hw⟩ rfl rfl

/-- Two layers on the same disjoint sets combine set by set. -/
lemma layer_mul : ∀ (m : ℕ) (S : Fin m → Finset X)
    (A B : (i : Fin m) → Matrix (↥(S i) → Fin 2) (↥(S i) → Fin 2) ℂ),
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
    (List.ofFn fun i => embedOp (S i) (A i)).prod * (List.ofFn fun i => embedOp (S i) (B i)).prod =
      (List.ofFn fun i => embedOp (S i) (A i * B i)).prod
  | 0, _, _, _, _ => by simp
  | m + 1, S, A, B, h => by
    have ih := layer_mul m (fun i => S i.succ) (fun i => A i.succ) (fun i => B i.succ)
      (fun i j hij => h _ _ fun h' => hij (Fin.succ_injective _ h'))
    have hc : Commute (List.ofFn fun i : Fin m => embedOp (S i.succ) (A i.succ)).prod
        (embedOp (S 0) (B 0)) := by
      apply Commute.list_prod_left
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      exact embed_commute (h _ _ (Fin.succ_ne_zero j)) _ _
    simp only [List.ofFn_succ, List.prod_cons]
    rw [← ih, ← IntrinsicCost.embedOp_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (embedOp (S 0) (B 0)), hc.eq, Matrix.mul_assoc]

end Disjoint

/-! ### Equality of maps after the ancilla qubits are discarded -/

section Disc

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {pos : D ↪ V}

/-- The operators from the register to the data after a computational-basis bra on each
ancilla. -/
noncomputable def disc (pos : D ↪ V) {ι : Type} (K : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    ι × (Anc pos → Fin 2) → Matrix (D → Fin 2) (V → Fin 2) ℂ :=
  fun p x z => K p.1 (fullCfg pos x p.2) z

/-- An operator that acts only on the ancilla qubits. -/
def AncLocal (pos : D ↪ V) (M : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (m : Matrix (Anc pos → Fin 2) (Anc pos → Fin 2) ℂ) : Prop :=
  ∀ x b y b', M (fullCfg pos x b) (fullCfg pos y b') = if x = y then m b b' else 0

/-- Configurations of the register are pairs of a data and an ancilla configuration. -/
noncomputable def cfgEquiv (pos : D ↪ V) : ((D → Fin 2) × (Anc pos → Fin 2)) ≃ (V → Fin 2) where
  toFun p := fullCfg pos p.1 p.2
  invFun z := (fun q => z (pos q), fun w => z w.1)
  left_inv p := by
    refine Prod.ext (funext fun q => ?_) (funext fun w => ?_)
    · exact IntrinsicCost.fullCfg_data pos p.1 p.2 q
    · exact IntrinsicCost.fullCfg_anc pos p.1 p.2 w
  right_inv z := by
    funext v
    by_cases hv : ∃ q, pos q = v
    · obtain ⟨q, rfl⟩ := hv
      exact IntrinsicCost.fullCfg_data pos _ _ q
    · push Not at hv
      exact IntrinsicCost.fullCfg_anc pos (fun q => z (pos q)) (fun w : Anc pos => z w.1) ⟨v, hv⟩

lemma sum_cfg (pos : D ↪ V) {M : Type*} [AddCommMonoid M] (F : (V → Fin 2) → M) :
    ∑ z, F z = ∑ x : D → Fin 2, ∑ b : Anc pos → Fin 2, F (fullCfg pos x b) := by
  rw [← (cfgEquiv pos).sum_comp, Fintype.sum_prod_type]
  rfl

lemma AncLocal.mul_apply {M : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    {m : Matrix (Anc pos → Fin 2) (Anc pos → Fin 2) ℂ} (h : AncLocal pos M m) {Y : Type*}
    (F : Matrix (V → Fin 2) Y ℂ) (x : D → Fin 2) (b : Anc pos → Fin 2) (y : Y) :
    (M * F) (fullCfg pos x b) y = ∑ b', m b b' * F (fullCfg pos x b') y := by
  rw [Matrix.mul_apply, sum_cfg pos, Finset.sum_eq_single x]
  · exact Finset.sum_congr rfl fun b' _ => by rw [h, if_pos rfl]
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun b' _ => by rw [h, if_neg (Ne.symm hx'), zero_mul]
  · intro h1
    exact absurd (Finset.mem_univ _) h1

omit [DecidableEq D] in
lemma AncLocal.one : AncLocal pos (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) 1 := by
  intro x b y b'
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases h1 : x = y <;> by_cases h2 : b = b' <;>
    simp [IntrinsicCost.fullCfg_inj, h1, h2]

lemma AncLocal.mul {M N : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    {m n : Matrix (Anc pos → Fin 2) (Anc pos → Fin 2) ℂ} (hM : AncLocal pos M m)
    (hN : AncLocal pos N n) : AncLocal pos (M * N) (m * n) := by
  intro x b y b'
  rw [hM.mul_apply]
  by_cases h : x = y
  · rw [if_pos h, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b'' _ => by rw [hN, if_pos h]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun b'' _ => by rw [hN, if_neg h, mul_zero]

/-- A trace-preserving instrument on the ancilla qubits just before they are discarded does not
change the map. -/
theorem sameDisc_ancilla {J : Type} [Fintype J] (E : J → Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (m : J → Matrix (Anc pos → Fin 2) (Anc pos → Fin 2) ℂ) (hE : ∀ j, AncLocal pos (E j) (m j))
    (htp : ∑ j, (E j)ᴴ * E j = 1) (F : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    SameMap (disc pos fun j => E j * F) (disc pos fun _ : Unit => F) := by
  -- completeness on the ancilla space
  have h1 : ∀ b' b'' : Anc pos → Fin 2, ∑ j, ∑ b, m j b b' * star (m j b b'') =
      if b' = b'' then 1 else 0 := by
    intro b' b''
    let x0 : D → Fin 2 := fun _ => 0
    have h := congrFun (congrFun htp (fullCfg pos x0 b'')) (fullCfg pos x0 b')
    rw [Matrix.sum_apply, Matrix.one_apply] at h
    have h2 : ∀ j, ((E j)ᴴ * E j) (fullCfg pos x0 b'') (fullCfg pos x0 b') =
        ∑ b, m j b b' * star (m j b b'') := by
      intro j
      rw [Matrix.mul_apply, sum_cfg pos, Finset.sum_eq_single x0]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.conjTranspose_apply, hE, hE, if_pos rfl, if_pos rfl, mul_comm]
      · intro x' _ hx'
        exact Finset.sum_eq_zero fun b _ => by
          rw [Matrix.conjTranspose_apply, hE, if_neg hx', star_zero, zero_mul]
      · intro h1
        exact absurd (Finset.mem_univ _) h1
    simp only [h2, IntrinsicCost.fullCfg_inj, true_and] at h
    rw [h]
    exact if_congr eq_comm rfl rfl
  intro x z x' z'
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Eq.trans ?_ (Fintype.sum_unique _).symm
  simp only [disc]
  calc ∑ j, ∑ b, (E j * F) (fullCfg pos x b) z * star ((E j * F) (fullCfg pos x' b) z')
      = ∑ j, ∑ b, ∑ b', ∑ b'', (m j b b' * star (m j b b'')) *
          (F (fullCfg pos x b') z * star (F (fullCfg pos x' b'') z')) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
        rw [(hE j).mul_apply, (hE j).mul_apply, star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b'' _ => ?_
        rw [star_mul']
        ring
    _ = ∑ b', ∑ b'', (∑ j, ∑ b, m j b b' * star (m j b b'')) *
          (F (fullCfg pos x b') z * star (F (fullCfg pos x' b'') z')) := by
        simp only [Finset.sum_mul]
        calc _ = ∑ j, ∑ b', ∑ b, ∑ b'', (m j b b' * star (m j b b'')) *
              (F (fullCfg pos x b') z * star (F (fullCfg pos x' b'') z')) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ b', ∑ j, ∑ b, ∑ b'', (m j b b' * star (m j b b'')) *
              (F (fullCfg pos x b') z * star (F (fullCfg pos x' b'') z')) := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun b' _ => ?_
              rw [show (∑ j, ∑ b, ∑ b'', (m j b b' * star (m j b b'')) *
                  (F (fullCfg pos x b') z * star (F (fullCfg pos x' b'') z'))) =
                ∑ j, ∑ b'', ∑ b, (m j b b' * star (m j b b'')) *
                  (F (fullCfg pos x b') z * star (F (fullCfg pos x' b'') z')) from
                Finset.sum_congr rfl fun j _ => Finset.sum_comm]
              exact Finset.sum_comm
    _ = ∑ b', F (fullCfg pos x b') z * star (F (fullCfg pos x' b') z') := by
        refine Finset.sum_congr rfl fun b' _ => ?_
        simp only [h1, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq]
        simp

end Disc

/-! ### Operations in controlled form and the measurement of the discarded site -/

section Controlled

variable {S : Type} [Fintype S] [DecidableEq S]

/-- `K = 1 ⊗ Q₀ + P_a ⊗ Q₁` for the Pauli operator `P_a` with label `(x, z)` on the site `a`. -/
def Controlled (a : S) (x z : ZMod 2) (K : Matrix (S → Fin 2) (S → Fin 2) ℂ) : Prop :=
  ∃ (b : S) (_ : b ≠ a) (_ : ∀ w, w = a ∨ w = b) (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
    K = pairOp a b ![1, pauli1 x z] Q

/-- The projector `(1 + (-1)^j P_a)/2` on the site `a`. -/
noncomputable def eigProj (x z : ZMod 2) (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (if j = 1 then (-1 : ℂ) else 1) • pauli1 x z)

lemma eigProj_herm (x z : ZMod 2) (j : Fin 2) : (eigProj x z j)ᴴ = eigProj x z j := by
  simp only [eigProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, IntrinsicCost.pauli1_herm]
  fin_cases j <;> simp

lemma eigProj_mul (x z : ZMod 2) (j : Fin 2) :
    eigProj x z j * pauli1 x z = (if j = 1 then (-1 : ℂ) else 1) • eigProj x z j := by
  have h2 := IntrinsicCost.pauli1_sq x z
  have hσ : (if j = 1 then (-1 : ℂ) else 1) * (if j = 1 then (-1 : ℂ) else 1) = 1 := by
    split_ifs <;> norm_num
  simp only [eigProj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, h2, smul_smul, smul_add]
  rw [mul_left_comm, hσ, mul_one, mul_comm (1 / 2 : ℂ), add_comm]

lemma eigProj_idem (x z : ZMod 2) (j : Fin 2) : eigProj x z j * eigProj x z j = eigProj x z j := by
  have hσ : (if j = 1 then (-1 : ℂ) else 1) * (if j = 1 then (-1 : ℂ) else 1) = 1 := by
    split_ifs <;> norm_num
  conv_lhs => rw [show eigProj x z j * eigProj x z j = eigProj x z j *
    ((1 / 2 : ℂ) • (1 + (if j = 1 then (-1 : ℂ) else 1) • pauli1 x z)) from rfl]
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, eigProj_mul, smul_smul, hσ,
    one_smul, ← two_smul ℂ, smul_smul]
  norm_num

lemma eigProj_tp (x z : ZMod 2) : ∑ j, (eigProj x z j)ᴴ * eigProj x z j = 1 := by
  simp only [eigProj_herm, eigProj_idem, Fin.sum_univ_two]
  rw [eigProj, eigProj, ← smul_add, if_neg (by decide : ¬ (0 : Fin 2) = 1), if_pos rfl, one_smul,
    neg_one_smul, show (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauli1 x z + (1 + -pauli1 x z) =
      (2 : ℂ) • 1 by rw [two_smul]; abel, smul_smul]
  norm_num

/-- The operator `u` on the site `a` of the register `S`. -/
def onSite (a : S) (u : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (S → Fin 2) (S → Fin 2) ℂ :=
  fun x y => if (∀ w, w ≠ a → x w = y w) then u (x a) (y a) else 0

lemma onSite_eq_pairOp {a b : S} (hab : b ≠ a) (hS : ∀ w, w = a ∨ w = b)
    (u : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite a u = pairOp a b (fun _ : Fin 1 => u) (fun _ => 1) := by
  ext x y
  have h : (∀ w, w ≠ a → x w = y w) ↔ x b = y b :=
    ⟨fun h => h b hab, fun h w hw => (hS w).elim (fun e => absurd e hw) (fun e => e ▸ h)⟩
  simp only [onSite, h, pairOp, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply]
  split_ifs <;> simp

lemma sum_pair_cfg {a b : S} (hab : b ≠ a) (hS : ∀ w, w = a ∨ w = b) {M : Type*}
    [AddCommMonoid M] (F : (S → Fin 2) → M) :
    ∑ z, F z = ∑ i : Fin 2, ∑ k : Fin 2, F (fun w => if w = a then i else k) := by
  let e : Fin 2 × Fin 2 ≃ (S → Fin 2) :=
    { toFun := fun p w => if w = a then p.1 else p.2
      invFun := fun z => (z a, z b)
      left_inv := fun p => by simp [hab]
      right_inv := fun z => funext fun w => by
        rcases hS w with rfl | rfl
        · simp
        · simp [hab] }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

lemma pairOp_mul {a b : S} (hab : b ≠ a) (hS : ∀ w, w = a ∨ w = b) {m m' : ℕ}
    (P Q : Fin m → Matrix (Fin 2) (Fin 2) ℂ) (P' Q' : Fin m' → Matrix (Fin 2) (Fin 2) ℂ)
    (x y : S → Fin 2) :
    (pairOp a b P Q * pairOp a b P' Q') x y =
      ∑ i, ∑ j, (P i * P' j) (x a) (y a) * (Q i * Q' j) (x b) (y b) := by
  rw [Matrix.mul_apply, sum_pair_cfg hab hS]
  simp only [pairOp, if_true, if_neg hab, Matrix.mul_apply, Finset.sum_mul_sum]
  calc ∑ i, ∑ k, ∑ p, ∑ q, P p (x a) i * Q p (x b) k * (P' q i (y a) * Q' q k (y b))
      = ∑ p, ∑ q, ∑ i, ∑ k, P p (x a) i * Q p (x b) k * (P' q i (y a) * Q' q k (y b)) := by
        simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

lemma onSite_tp {a b : S} (hab : b ≠ a) (hS : ∀ w, w = a ∨ w = b) (x z : ZMod 2) :
    ∑ j, (onSite a (eigProj x z j))ᴴ * onSite a (eigProj x z j) = 1 := by
  have h1 : ∀ j, (onSite a (eigProj x z j))ᴴ = onSite a (eigProj x z j)ᴴ := by
    intro j
    ext u v
    simp only [Matrix.conjTranspose_apply, onSite, apply_ite star, star_zero]
    exact if_congr ⟨fun h w hw => (h w hw).symm, fun h w hw => (h w hw).symm⟩ rfl rfl
  simp only [h1]
  ext u v
  have h0 : ∀ j, (onSite a (eigProj x z j)ᴴ * onSite a (eigProj x z j)) u v =
      ((eigProj x z j)ᴴ * eigProj x z j) (u a) (v a) * (1 : Matrix (Fin 2) (Fin 2) ℂ) (u b) (v b) := by
    intro j
    rw [onSite_eq_pairOp hab hS, onSite_eq_pairOp hab hS, pairOp_mul hab hS]
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.one_mul]
  rw [Matrix.sum_apply]
  simp only [h0]
  rw [← Finset.sum_mul]
  have h2 := congrFun (congrFun (eigProj_tp x z) (u a)) (v a)
  rw [Matrix.sum_apply] at h2
  rw [h2]
  simp only [Matrix.one_apply]
  have h3 : u = v ↔ u a = v a ∧ u b = v b :=
    ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => funext fun w =>
      (hS w).elim (fun e => e ▸ h.1) (fun e => e ▸ h.2)⟩
  by_cases h4 : u a = v a <;> by_cases h5 : u b = v b <;> simp [h3, h4, h5]

/-- After the measurement of `P_a` an operation in controlled form is a single product across every
bipartition. -/
theorem dephased_controlled {a : S} {x z : ZMod 2} {K : Matrix (S → Fin 2) (S → Fin 2) ℂ}
    (hK : Controlled a x z K) (j : Fin 2) (A : Finset S) :
    opRank A (onSite a (eigProj x z j) * K) ≤ 1 := by
  obtain ⟨b, hab, hS, Q, rfl⟩ := hK
  have h : onSite a (eigProj x z j) * pairOp a b ![1, pauli1 x z] Q =
      pairOp a b (fun _ : Fin 1 => eigProj x z j)
        (fun _ => Q 0 + (if j = 1 then (-1 : ℂ) else 1) • Q 1) := by
    ext u v
    rw [onSite_eq_pairOp hab hS, pairOp_mul hab hS]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.mul_one, Matrix.one_mul, eigProj_mul, pairOp, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul]
    ring
  rw [h]
  exact opRank_pairOp_le hS one_pos _ _

end Controlled

/-! ### The named operations are in controlled form at each of their sites -/

section Named

variable {X : Type} [DecidableEq X] {S : Finset X}

lemma Controlled.smul {T : Type} [Fintype T] [DecidableEq T] {a : T} {x z : ZMod 2}
    {K : Matrix (T → Fin 2) (T → Fin 2) ℂ} (h : Controlled a x z K) (ζ : ℂ) :
    Controlled a x z (ζ • K) := by
  obtain ⟨b, hab, hS, Q, rfl⟩ := h
  refine ⟨b, hab, hS, fun k => ζ • Q k, ?_⟩
  ext u v
  simp only [Matrix.smul_apply, pairOp, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma controlled_cnot_control (hS : S.card = 2) {c t : ↥S} (hct : c ≠ t) :
    Controlled c 0 1 (QOp.cnotOn c t) := by
  refine ⟨t, hct.symm, pair_cover hS hct,
    ![(1 / 2 : ℂ) • (1 + pauli1 1 0), (1 / 2 : ℂ) • (1 - pauli1 1 0)], ?_⟩
  rw [cnotOn_eq hS hct]
  ext x y
  simp only [pairOp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, pauli1,
    Matrix.single_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
  generalize x c = a1
  generalize y c = a2
  generalize x t = b1
  generalize y t = b2
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [CheckP10.l33_hv1] <;> norm_num

lemma controlled_cnot_target (hS : S.card = 2) {c t : ↥S} (hct : c ≠ t) :
    Controlled t 1 0 (QOp.cnotOn c t) := by
  refine ⟨c, hct, pair_cover hS hct.symm, fun k : Fin 2 => Matrix.single k k 1, ?_⟩
  rw [cnotOn_eq hS hct, pairOp_comm]

lemma controlled_cz (hS : S.card = 2) {u v : ↥S} (huv : u ≠ v) :
    Controlled u 0 1 (QOp.czOn u v) := by
  refine ⟨v, huv.symm, pair_cover hS huv,
    ![(1 / 2 : ℂ) • (1 + pauli1 0 1), (1 / 2 : ℂ) • (1 - pauli1 0 1)], ?_⟩
  rw [czOn_eq hS huv]
  ext x y
  simp only [pairOp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, pauli1,
    Matrix.single_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
  generalize x u = a1
  generalize y u = a2
  generalize x v = b1
  generalize y v = b2
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp <;> norm_num

omit [DecidableEq X] in
lemma czOn_symm (u v : ↥S) : QOp.czOn u v = QOp.czOn v u := by
  ext x y
  simp only [QOp.czOn, and_comm]

lemma controlled_pauliProj (hS : S.card = 2) {a b : ↥S} (hab : a ≠ b) (w : BinVec ↥S) (σ : ℂ) :
    Controlled a (w (a, 0)) (w (a, 1)) ((1 / 2 : ℂ) • (1 + σ • pauliOp w)) := by
  refine ⟨b, hab.symm, pair_cover hS hab,
    ![(1 / 2 : ℂ) • 1, (σ / 2) • pauli1 (w (b, 0)) (w (b, 1))], ?_⟩
  rw [pauliProj_eq hS hab]
  ext x y
  simp only [pairOp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- Relative to each of its two sites a named operation has Kraus operators `1 ⊗ Q₀ + P ⊗ Q₁` with
one Pauli operator `P` that depends neither on the outcome nor on the refinement index. -/
theorem IsRankTwo.controlled {p : QOp X} (h : p.IsRankTwo) (a : ↥p.sites) :
    ∃ x z : ZMod 2, ∀ o k, Controlled a x z (p.kraus o k) := by
  rcases h with ⟨hS, c, t, hct, hK⟩ | ⟨hS, u, v, huv, hK⟩ | ⟨hS, w, b, hK⟩
  · rcases pair_cover hS hct a with rfl | rfl
    · refine ⟨0, 1, fun o k => ?_⟩
      obtain ⟨z, hz⟩ := hK o k
      rw [hz]
      exact (controlled_cnot_control hS hct).smul z
    · refine ⟨1, 0, fun o k => ?_⟩
      obtain ⟨z, hz⟩ := hK o k
      rw [hz]
      exact (controlled_cnot_target hS hct).smul z
  · refine ⟨0, 1, fun o k => ?_⟩
    obtain ⟨z, hz⟩ := hK o k
    rw [hz]
    rcases pair_cover hS huv a with rfl | rfl
    · exact (controlled_cz hS huv).smul z
    · rw [czOn_symm]
      exact (controlled_cz hS huv.symm).smul z
  · obtain ⟨a', ha'⟩ : ∃ a' : ↥p.sites, a ≠ a' := by
      have h1 : 1 < Fintype.card ↥p.sites := by
        rw [Fintype.card_coe]
        exact lt_of_lt_of_eq one_lt_two hS.symm
      obtain ⟨a', ha'⟩ := Fintype.exists_ne_of_one_lt_card h1 a
      exact ⟨a', ha'.symm⟩
    refine ⟨w (a, 0), w (a, 1), fun o k => ?_⟩
    obtain ⟨z, hz⟩ := hK o k
    rw [hz]
    exact (controlled_pauliProj hS ha' w _).smul z

end Named

/-! ### The count that omits operations on discarded qubits -/

section Count

variable {V D : Type} [Fintype V] [DecidableEq V] (pos : D ↪ V) {ok : QOp V → Prop} {R : Type}

/-- The operation acts on a site that holds no data qubit at the end of the circuit. -/
def OnAncilla (p : QOp V) : Prop := ∃ w ∈ p.sites, ∀ q, pos q ≠ w

/-- The number of quantum layers on an observed path. -/
def obsLayers : (t : GTree V ok R) → Obs t → ℕ
  | GTree.stop _, _ => 0
  | GTree.step Lr next, ⟨o, π⟩ => (if 0 < Lr.m then 1 else 0) + obsLayers (next o) π
  | GTree.coin _ _ _ next, ⟨i, π⟩ => obsLayers (next i) π

omit [Fintype V] in
lemma obsLayers_obs : ∀ (t : GTree V ok R) (β : t.Traj), obsLayers t (obs t β) = t.layers β
  | GTree.stop _, _ => rfl
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    simp only [obs, obsLayers, GTree.layers]
    rw [obsLayers_obs (next o) β]
  | GTree.coin _ _ _ next, ⟨i, β⟩ => obsLayers_obs (next i) β

open Classical in
/-- The operations of a layer that cross `L`, except those on a discarded site. -/
noncomputable def keptCross (L : Finset V) (Lr : GLayer V ok) : ℕ :=
  (Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧ ¬ OnAncilla pos (Lr.prim i)).card

open Classical in
/-- The number of operations of a trajectory that cross `L`, without the operations of the last
nonempty layer that act on a site which is discarded afterwards.  A layer is the last nonempty one
when no layer after it contains an operation. -/
noncomputable def remCount (L : Finset V) : (t : GTree V ok R) → t.Traj → ℕ
  | GTree.stop _, _ => 0
  | GTree.step Lr next, ⟨o, _, β⟩ =>
      (if (next o).layers β = 0 then keptCross pos L Lr
        else (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card) + remCount L (next o) β
  | GTree.coin _ _ _ next, ⟨i, β⟩ => remCount L (next i) β

open Classical in
/-- `remCount` on observed paths. -/
noncomputable def obsRem (L : Finset V) : (t : GTree V ok R) → Obs t → ℕ
  | GTree.stop _, _ => 0
  | GTree.step Lr next, ⟨o, π⟩ =>
      (if obsLayers (next o) π = 0 then keptCross pos L Lr
        else (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card) + obsRem L (next o) π
  | GTree.coin _ _ _ next, ⟨i, π⟩ => obsRem L (next i) π

omit [Fintype V] in
lemma obsRem_obs (L : Finset V) : ∀ (t : GTree V ok R) (β : t.Traj),
    obsRem pos L t (obs t β) = remCount pos L t β
  | GTree.stop _, _ => rfl
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    simp only [obs, obsRem, remCount]
    rw [obsRem_obs L (next o) β, obsLayers_obs]
  | GTree.coin _ _ _ next, ⟨i, β⟩ => obsRem_obs L (next i) β

omit [Fintype V] in
lemma remCount_le (L : Finset V) : ∀ (t : GTree V ok R) (β : t.Traj),
    remCount pos L t β ≤ t.countWith (fun p => p.Crosses L) β
  | GTree.stop _, _ => le_rfl
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    classical
    simp only [remCount, GTree.countWith]
    refine Nat.add_le_add ?_ (remCount_le L (next o) β)
    split_ifs
    · unfold keptCross
      refine Finset.card_le_card fun i hi => ?_
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.1⟩
    · exact le_of_eq (by congr)
  | GTree.coin _ _ _ next, ⟨i, β⟩ => remCount_le L (next i) β

end Count

/-! ### The last layer after the measurement of the discarded sites -/

section Last

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {pos : D ↪ V}
  {G : SimpleGraph V}

omit [DecidableEq D] in
/-- An operator on one ancilla site acts only on the ancilla qubits. -/
lemma ancLocal_onSite {w : V} (hw : ∀ q, pos q ≠ w) (u : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ m, AncLocal pos (onSite w u) m := by
  classical
  refine ⟨onSite (⟨w, hw⟩ : Anc pos) u, fun x b y b' => ?_⟩
  have h1 : fullCfg pos x b w = b ⟨w, hw⟩ := IntrinsicCost.fullCfg_anc pos x b ⟨w, hw⟩
  have h2 : fullCfg pos y b' w = b' ⟨w, hw⟩ := IntrinsicCost.fullCfg_anc pos y b' ⟨w, hw⟩
  have h3 : (∀ v, v ≠ w → fullCfg pos x b v = fullCfg pos y b' v) ↔
      x = y ∧ ∀ v : Anc pos, v ≠ ⟨w, hw⟩ → b v = b' v := by
    constructor
    · intro h
      refine ⟨funext fun q => ?_, fun v hv => ?_⟩
      · have := h (pos q) (hw q)
        rwa [IntrinsicCost.fullCfg_data, IntrinsicCost.fullCfg_data] at this
      · have := h v.1 fun e => hv (Subtype.ext e)
        rwa [IntrinsicCost.fullCfg_anc, IntrinsicCost.fullCfg_anc] at this
    · rintro ⟨rfl, h⟩ v hv
      by_cases hq : ∃ q, pos q = v
      · obtain ⟨q, rfl⟩ := hq
        rw [IntrinsicCost.fullCfg_data, IntrinsicCost.fullCfg_data]
      · push Not at hq
        have e1 := IntrinsicCost.fullCfg_anc pos x b ⟨v, hq⟩
        have e2 := IntrinsicCost.fullCfg_anc pos x b' ⟨v, hq⟩
        exact e1.trans ((h ⟨v, hq⟩ fun e => hv (congrArg Subtype.val e)).trans e2.symm)
  simp only [onSite, h1, h2, h3]
  by_cases h4 : x = y <;> simp [h4]

lemma embed_onSite {S : Finset V} (w : ↥S) (u : Matrix (Fin 2) (Fin 2) ℂ) :
    embedOp S (onSite w u) = onSite w.1 u := by
  classical
  ext x y
  rw [IntrinsicCost.embedOp_apply]
  have h0 : (∀ v, v ≠ w.1 → x v = y v) ↔
      (∀ v ∉ S, x v = y v) ∧ ∀ v : ↥S, v ≠ w → restrictCfg S x v = restrictCfg S y v := by
    constructor
    · exact fun h => ⟨fun v hv => h v fun e => hv (e ▸ w.2),
        fun v hv => h v.1 fun e => hv (Subtype.ext e)⟩
    · rintro ⟨h1, h2⟩ v hv
      by_cases hvS : v ∈ S
      · exact h2 ⟨v, hvS⟩ fun e => hv (congrArg Subtype.val e)
      · exact h1 v hvS
  unfold onSite
  by_cases h1 : ∀ v ∉ S, x v = y v
  · rw [if_pos h1]
    by_cases h2 : ∀ v : ↥S, v ≠ w → restrictCfg S x v = restrictCfg S y v
    · rw [if_pos h2, if_pos (h0.mpr ⟨h1, h2⟩)]
      rfl
    · rw [if_neg h2, if_neg fun h => h2 (h0.mp h).2]
  · rw [if_neg h1, if_neg fun h => h1 (h0.mp h).1]

omit [DecidableEq D] in
/-- For each named operation there is an instrument on the ancilla qubits among its sites after
which the operation does not count when it acts on an ancilla qubit. -/
lemma prim_dephase (p : QOp V) (hp : HwLocal G p) (hr : p.IsTwoQubit → p.IsRankTwo) :
    ∃ (A : Fin 2 → Matrix (↥p.sites → Fin 2) (↥p.sites → Fin 2) ℂ)
      (m : Fin 2 → Matrix (Anc pos → Fin 2) (Anc pos → Fin 2) ℂ),
      (∑ j, (A j)ᴴ * A j = 1) ∧ (∀ j, AncLocal pos (embedOp p.sites (A j)) (m j)) ∧
      ∀ o k j (L : Finset V), (p.Crosses L ∧ ¬ OnAncilla pos p →
          opRank (side p.sites L) (A j * p.kraus o k) ≤ 2) ∧
        (¬ (p.Crosses L ∧ ¬ OnAncilla pos p) →
          opRank (side p.sites L) (A j * p.kraus o k) ≤ 1) := by
  by_cases hom : p.IsTwoQubit ∧ OnAncilla pos p
  · obtain ⟨h2, w, hw, hwa⟩ := hom
    obtain ⟨x, z, hc⟩ := IsRankTwo.controlled (hr h2) ⟨w, hw⟩
    choose m hm using fun j : Fin 2 => ancLocal_onSite (pos := pos) hwa (eigProj x z j)
    refine ⟨fun j => onSite ⟨w, hw⟩ (eigProj x z j), m, ?_, fun j => ?_, fun o k j L => ?_⟩
    · obtain ⟨b, hab, hS, -⟩ : ∃ (b : ↥p.sites) (_ : b ≠ ⟨w, hw⟩)
          (_ : ∀ w', w' = ⟨w, hw⟩ ∨ w' = b), True := by
        have h1 : 1 < Fintype.card ↥p.sites := by
          rw [Fintype.card_coe]
          exact lt_of_lt_of_eq one_lt_two h2.symm
        obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card h1 ⟨w, hw⟩
        exact ⟨b, hb, pair_cover h2 hb.symm, trivial⟩
      exact onSite_tp hab hS x z
    · rw [embed_onSite]
      exact hm j
    · have h := dephased_controlled (hc o k) j (side p.sites L)
      exact ⟨fun _ => h.trans (by norm_num), fun _ => h⟩
  · refine ⟨fun j => if j = 0 then 1 else 0, fun j => if j = 0 then 1 else 0, ?_, fun j => ?_,
      fun o k j L => ?_⟩
    · simp
    · beta_reduce
      by_cases hj : j = 0
      · rw [if_pos hj, if_pos hj, IntrinsicCost.embedOp_one]
        exact AncLocal.one
      · rw [if_neg hj, if_neg hj]
        intro x b y b'
        simp [embedOp]
    · beta_reduce
      by_cases hj : j = 0
      · rw [if_pos hj, Matrix.one_mul]
        refine ⟨fun h => opRank_le_two_of_isRankTwo
          (hr (CheckP10.f1_cross_twoQubit G L p hp h.1)) o k _, fun h => ?_⟩
        have hnc : ¬ p.Crosses L := fun hc =>
          h ⟨hc, fun ha => hom ⟨CheckP10.f1_cross_twoQubit G L p hp hc, ha⟩⟩
        exact opRank_side_le_one hnc _
      · rw [if_neg hj, Matrix.zero_mul, opRank_zero]
        exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩

lemma ancLocal_list : ∀ (n : ℕ) (E : Fin n → Matrix (V → Fin 2) (V → Fin 2) ℂ),
    (∀ i, ∃ m, AncLocal pos (E i) m) → ∃ m, AncLocal pos (List.ofFn E).prod m
  | 0, E, _ => ⟨1, by simpa using AncLocal.one⟩
  | n + 1, E, h => by
    obtain ⟨m, hm⟩ := ancLocal_list n (fun i => E i.succ) fun i => h i.succ
    obtain ⟨m0, hm0⟩ := h 0
    refine ⟨m0 * m, ?_⟩
    rw [List.ofFn_succ, List.prod_cons]
    exact hm0.mul hm

open Classical in
/-- The same for a whole layer, for all regions at once. -/
lemma layer_dephase (Lr : GLayer V (HwLocal G))
    (hr : ∀ i, (Lr.prim i).IsTwoQubit → (Lr.prim i).IsRankTwo) (o : Lr.Out) (a : Lr.KIdx) :
    ∃ (E : (Fin Lr.m → Fin 2) → Matrix (V → Fin 2) (V → Fin 2) ℂ)
      (m : (Fin Lr.m → Fin 2) → Matrix (Anc pos → Fin 2) (Anc pos → Fin 2) ℂ),
      (∀ j, AncLocal pos (E j) (m j)) ∧ (∑ j, (E j)ᴴ * E j = 1) ∧
      ∀ j (L : Finset V), t35_SR L (2 ^ keptCross pos L Lr) (E j * Lr.op o a) := by
  choose A m htp hA hrk using fun i => prim_dephase (pos := pos) (Lr.prim i) (Lr.prim_ok i) (hr i)
  choose M hM using fun j : Fin Lr.m → Fin 2 =>
    ancLocal_list (pos := pos) Lr.m (fun i => embedOp (Lr.prim i).sites (A i (j i)))
      fun i => ⟨_, hA i (j i)⟩
  refine ⟨fun j => (List.ofFn fun i => embedOp (Lr.prim i).sites (A i (j i))).prod, M, hM, ?_,
    fun j L => ?_⟩
  · have h := IntrinsicCost.list_tp Lr.m (fun _ => 2) (fun _ => 1)
      (fun i o _ => embedOp (Lr.prim i).sites (A i o)) (fun i => by
        simp only [Finset.univ_unique, Finset.sum_singleton, IntrinsicCost.embedOp_conjTranspose,
          IntrinsicCost.embedOp_mul]
        rw [← IntrinsicCost.embedOp_sum, htp i, IntrinsicCost.embedOp_one])
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    exact h
  · have h1 : (List.ofFn fun i => embedOp (Lr.prim i).sites (A i (j i))).prod * Lr.op o a =
        (List.ofFn fun i => embedOp (Lr.prim i).sites
          (A i (j i) * (Lr.prim i).kraus (o i) (a i))).prod :=
      layer_mul Lr.m _ _ _ Lr.disj
    rw [h1]
    have h2 := CheckP10.t35_SR_list L Lr.m (fun i => embedOp (Lr.prim i).sites
        (A i (j i) * (Lr.prim i).kraus (o i) (a i)))
      (fun i => if (Lr.prim i).Crosses L ∧ ¬ OnAncilla pos (Lr.prim i) then 2 else 1) fun i => by
        refine SR_embed L _ ((opRank_le_iff _ _ _).mp ?_)
        have h3 := hrk i (o i) (a i) (j i) L
        split_ifs with h
        · exact h3.1 h
        · exact h3.2 h
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at h2
    exact h2

end Last

/-! ### All observed paths at once -/

section DiscTree

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {pos : D ↪ V}
  {G : SimpleGraph V}

omit [DecidableEq D] in
/-- Reindexing a family before the ancilla qubits are discarded. -/
lemma sameDisc_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (K : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ) (e : κ ≃ ι) :
    SameMap (disc pos fun j => K (e j)) (disc pos K) :=
  SameMap.reindex (disc pos K) (e.prodCongr (Equiv.refl _))

omit [DecidableEq D] in
/-- Families indexed by pairs may be compared for each value of the first index. -/
lemma sameDisc_prod {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ]
    {K : α → ι → Matrix (V → Fin 2) (V → Fin 2) ℂ} {K' : α → κ → Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (h : ∀ a, SameMap (disc pos (K a)) (disc pos (K' a))) :
    SameMap (disc pos fun p : α × ι => K p.1 p.2) (disc pos fun p : α × κ => K' p.1 p.2) := by
  intro x y x' y'
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := h a x y x' y'
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  exact h1

omit [DecidableEq D] in
/-- Composition with an earlier operator. -/
lemma sameDisc_mul {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    {K : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ} {K' : κ → Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (h : SameMap (disc pos K) (disc pos K')) (F : α → Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    SameMap (disc pos fun p : ι × α => K p.1 * F p.2) (disc pos fun p : κ × α => K' p.1 * F p.2) := by
  have h1 := h.mul (SameMap.refl F)
  have e1 := SameMap.reindex (fun p : (ι × (Anc pos → Fin 2)) × α => disc pos K p.1 * F p.2)
    (κ := (ι × α) × (Anc pos → Fin 2))
    ⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩
  have e2 := SameMap.reindex (fun p : (κ × (Anc pos → Fin 2)) × α => disc pos K' p.1 * F p.2)
    (κ := (κ × α) × (Anc pos → Fin 2))
    ⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩
  exact e1.trans (h1.trans e2.symm)

/-- After the last nonempty layer the operator of a trajectory is a scalar, which comes from the
classical random choices. -/
lemma op_eq_smul_one {ok : QOp V → Prop} {R : Type} : ∀ (t : GTree V ok R) (β : t.Traj),
    t.layers β = 0 → ∃ z : ℂ, t.op β = z • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)
  | GTree.stop _, _, _ => ⟨1, by simp [GTree.op]⟩
  | GTree.step Lr next, ⟨o, a, β⟩, h => by
    simp only [GTree.layers] at h
    have hm : Lr.m = 0 := by
      by_contra hm
      rw [if_pos (Nat.pos_of_ne_zero hm)] at h
      omega
    have h2 : (next o).layers β = 0 := by omega
    obtain ⟨z, hz⟩ := op_eq_smul_one (next o) β h2
    refine ⟨z, ?_⟩
    have h3 : Lr.op o a = 1 := by
      unfold GLayer.op
      have : (List.ofFn fun i => embedOp (Lr.prim i).sites ((Lr.prim i).kraus (o i) (a i))) =
          [] := List.length_eq_zero_iff.mp (by rw [List.length_ofFn, hm])
      rw [this, List.prod_nil]
    simp only [GTree.op]
    rw [hz, h3, mul_one]
  | GTree.coin n p hp next, ⟨i, β⟩, h => by
    obtain ⟨z, hz⟩ := op_eq_smul_one (next i) β h
    exact ⟨((Real.sqrt (p i) : ℝ) : ℂ) * z, by simp only [GTree.op]; rw [hz, smul_smul]⟩

omit [DecidableEq D] in
/-- For each observed path there is a family of the same map after the ancilla qubits are
discarded whose operators have, for every region `L`, an operator Schmidt rank of at most two to
the number of operations on boundary edges that are not omitted. -/
theorem tree_disc {R : Type} : ∀ (t : GTree V (HwLocal G) R),
    t.AllPrims (fun p => p.IsTwoQubit → p.IsRankTwo) → ∀ π : Obs t,
    ∃ (κ : Type) (_ : Fintype κ) (T : κ → Matrix (V → Fin 2) (V → Fin 2) ℂ),
      SameMap (disc pos fun h : Hid t π => t.op (traj t π h)) (disc pos T) ∧
      ∀ (L : Finset V) j, t35_SR L (2 ^ obsRem pos L t π) (T j)
  | GTree.stop _, _, _ => ⟨Unit, inferInstance, fun _ => 1, SameMap.refl _, fun L _ => by
      simpa [obsRem] using CheckP10.t35_SR_one L⟩
  | GTree.step Lr next, hall, ⟨o, π⟩ => by
    classical
    obtain ⟨h0, h1⟩ := hall
    let _ : Fintype (Hid (GTree.step Lr next) ⟨o, π⟩) := instFintypeHid _ _
    by_cases hlast : obsLayers (next o) π = 0
    · have hz' : ∀ h, ∃ z : ℂ, (next o).op (traj (next o) π h) = z • 1 := fun h =>
        op_eq_smul_one _ _ (by rw [← obsLayers_obs, obs_traj]; exact hlast)
      choose z hz using hz'
      choose E m hE htp hrk using fun a => layer_dephase (pos := pos) Lr h0 o a
      refine ⟨(Lr.KIdx × Hid (next o) π) × (Fin Lr.m → Fin 2), inferInstance,
        fun q => z q.1.2 • (E q.1.1 q.2 * Lr.op o q.1.1), ?_, ?_⟩
      · have hf : ∀ p : Lr.KIdx × Hid (next o) π,
            SameMap (disc pos fun _ : Unit => z p.2 • Lr.op o p.1)
              (disc pos fun j => z p.2 • (E p.1 j * Lr.op o p.1)) := fun p =>
          ((sameDisc_ancilla (E p.1) (m p.1) (hE p.1) (htp p.1) (Lr.op o p.1)).symm.smul (z p.2))
        have h2 := sameDisc_prod (pos := pos) (K := fun (p : Lr.KIdx × Hid (next o) π) (_ : Unit) =>
          z p.2 • Lr.op o p.1) (K' := fun p j => z p.2 • (E p.1 j * Lr.op o p.1)) hf
        have h3 := sameDisc_reindex (pos := pos)
          (fun p : (Lr.KIdx × Hid (next o) π) × Unit => z p.1.2 • Lr.op o p.1.1)
          (Equiv.prodPUnit _).symm
        refine SameMap.trans ?_ (h3.trans h2)
        have h4 : ∀ p : Lr.KIdx × Hid (next o) π,
            (next o).op (traj (next o) π p.2) * Lr.op o p.1 = z p.2 • Lr.op o p.1 := fun p => by
          rw [hz, Matrix.smul_mul, one_mul]
        have h5 : (fun p : Lr.KIdx × Hid (next o) π =>
            (next o).op (traj (next o) π p.2) * Lr.op o p.1) =
            fun p => z p.2 • Lr.op o p.1 := funext h4
        have h6 : SameMap (disc pos fun p : Lr.KIdx × Hid (next o) π =>
            (next o).op (traj (next o) π p.2) * Lr.op o p.1)
            (disc pos fun p : Lr.KIdx × Hid (next o) π => z p.2 • Lr.op o p.1) := by
          rw [h5]
          exact SameMap.refl _
        exact h6
      · rintro L ⟨⟨a, h⟩, j⟩
        simp only [obsRem, if_pos hlast]
        exact CheckP10.t35_SR_smul L _ (CheckP10.t35_SR_mono L
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)) (hrk a j L))
    · obtain ⟨κ, _, T, hT, hTr⟩ := tree_disc (next o) (h1 o) π
      refine ⟨κ × Lr.KIdx, inferInstance, fun q => T q.1 * Lr.op o q.2, ?_, ?_⟩
      · refine SameMap.trans ?_ (sameDisc_mul hT fun a : Lr.KIdx => Lr.op o a)
        exact sameDisc_reindex (pos := pos) (fun p : Hid (next o) π × Lr.KIdx =>
          (next o).op (traj (next o) π p.1) * Lr.op o p.2) (Equiv.prodComm _ _)
      · rintro L ⟨j, a⟩
        simp only [obsRem, if_neg hlast]
        rw [pow_add, mul_comm]
        exact CheckP10.t35_SR_mul L (hTr L j) (CheckP10.f1_SR_layer2 G L Lr h0 o a)
  | GTree.coin _ p _ next, hall, ⟨i, π⟩ => by
    obtain ⟨κ, _, T, hT, hTr⟩ := tree_disc (next i) (hall i) π
    exact ⟨κ, inferInstance, fun j => ((Real.sqrt (p i) : ℝ) : ℂ) • T j, hT.smul _,
      fun L j => CheckP10.t35_SR_smul L _ (hTr L j)⟩

end DiscTree

/-! ### Lemma 17 -/

section Lemma17

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {pos : D ↪ V}
  {G : SimpleGraph V}

/-- Lemma 17 (Operations on discarded qubits in the last layer).  Suppose that every two-qubit
operation of an exact circuit is a CNOT gate, a CZ gate or a projective measurement of a single
two-qubit Pauli operator.  In each branch that occurs with nonzero probability, for every region
`L`, the number of operations on boundary edges of `L`, without the operations of the last
nonempty layer that act on an ancilla qubit, is at least `χ_{Q ∩ L}`.  Every ancilla qubit on
which the last nonempty layer acts is discarded afterwards, since no later operation acts on it
and it does not hold data at the end. -/
theorem lemma_17 (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    (hr : c.AllPrims fun p => p.IsTwoQubit → p.IsRankTwo) (β : c.FTraj) (hβ : c.K β ≠ 0) :
    ∀ L : Finset V, chi C.space (dataIn pos L : Set D) ≤ remCount pos L c.tree β.2.1 := by
  intro L
  obtain ⟨κ, _, T, hT, hTr⟩ := tree_disc (pos := pos) c.tree hr (obs c.tree β.2.1)
  let φ : (Anc pos → Fin 2) → ℂ := fun a => ∏ w, c.ancVec w (β.1 w) (a w)
  have h1 : SameMap (fun p : Hid c.tree (obs c.tree β.2.1) × (Anc pos → Fin 2) =>
        c.K (β.1, traj c.tree (obs c.tree β.2.1) p.1, p.2))
      (fun q : κ × (Anc pos → Fin 2) => t35_Phi pos q.2 φ (T q.1)) :=
    hT.contract (fun x _ _ => x) (fun _ y a => fullCfg pos y a) φ
  have hβ' : c.K (β.1, traj c.tree (obs c.tree β.2.1) (hid c.tree β.2.1), β.2.2) = c.K β := by
    rw [traj_hid]
  have hrep : ∀ h b, c.report (β.1, traj c.tree (obs c.tree β.2.1) h, b) = c.report β := by
    intro h b
    have := report_traj c.tree (obs c.tree β.2.1) h (hid c.tree β.2.1)
    rw [traj_hid] at this
    exact this
  obtain ⟨h2, ⟨j, b⟩, hj⟩ := h1.rigid (A := C.proj (c.report β))
    (fun p => by
      obtain ⟨z, hz⟩ := CheckP10.t35_K_prop C hC c hex
        (β.1, traj c.tree (obs c.tree β.2.1) p.1, p.2)
      exact ⟨z, by rw [hz, hrep]⟩)
    ⟨(hid c.tree β.2.1, β.2.2), by
      change c.K (β.1, traj c.tree (obs c.tree β.2.1) (hid c.tree β.2.1), β.2.2) ≠ 0
      rw [hβ']; exact hβ⟩
  obtain ⟨z, hz⟩ := h2 (j, b)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hj hz
  have h3 := opRank_Phi (pos := pos) L b (fun w => c.ancVec w (β.1 w)) (hTr L j)
  have h4 : opRank (dataIn pos L) (t35_Phi pos b φ (T j)) =
      2 ^ chi C.space (dataIn pos L : Set D) := by
    have hz' : t35_Phi pos b φ (T j) = z • C.proj (c.report β) := hz
    rw [hz', opRank_smul _ hz0]
    exact CheckP10.t35_rank_proj C hC hI _ _
  rw [← obsRem_obs]
  refine (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp ?_
  rw [← h4]
  exact h3

end Lemma17

end C3
