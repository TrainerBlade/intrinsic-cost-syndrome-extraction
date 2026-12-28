import Mathlib
import IntrinsicCost.Circuit.Classical

/-!
# Measurement-based fan-out, and CNOT gates along disjoint lines in constant depth

A `PathSys` is a family of disjoint paths of ancilla sites hanging from root sites.  With all
path sites in `|0⟩`,

* `PathSys.fanout` copies the `Z` value of each root to every site of its paths in 8 layers:
  Hadamard gates, joint `ZZ` measurements on the edges of odd and even level, bit flips;
* `PathSys.erase` removes the copies in 3 layers: Hadamard gates, `Z` measurements, Pauli
  corrections on the paths and on the roots.

`line_cnot` combines them: a CNOT gate between the ends of each member of a family of disjoint
lines, in 12 layers whatever the lengths of the lines are.
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Disjoint paths of sites `s p` hanging from the roots `rt p`; `pr p` is the site before
`s p` on its path, which is the root or the path site of the previous level. -/
structure PathSys (G : SimpleGraph V) (P : Type) where
  /-- the path sites -/
  s : P → V
  /-- the site before a path site -/
  pr : P → V
  /-- the root of the path -/
  rt : P → V
  /-- the position on the path -/
  lev : P → ℕ
  s_inj : Function.Injective s
  pr_inj : Function.Injective pr
  adj : ∀ p, G.Adj (pr p) (s p)
  rt_out : ∀ p q, rt p ≠ s q
  prev : ∀ p, pr p = rt p ∨ ∃ q, pr p = s q ∧ rt p = rt q ∧ lev p = lev q + 1

namespace PathSys

variable {P : Type} [Fintype P] (S : PathSys G P)

open Classical in
/-- Copy each root to its path sites. -/
noncomputable def fanF (z : V → Fin 2) (v : V) : Fin 2 :=
  if h : ∃ p, S.s p = v then z (S.rt h.choose) else z v

open Classical in
/-- Reset the path sites. -/
noncomputable def eraF (z : V → Fin 2) (v : V) : Fin 2 := if ∃ p, S.s p = v then 0 else z v

omit [Fintype V] in
lemma fanF_site (z : V → Fin 2) (p : P) : S.fanF z (S.s p) = z (S.rt p) := by
  have h : ∃ q, S.s q = S.s p := ⟨p, rfl⟩
  unfold fanF
  rw [dif_pos h, S.s_inj h.choose_spec]

omit [Fintype V] in
lemma fanF_other (z : V → Fin 2) {v : V} (h : ∀ p, S.s p ≠ v) : S.fanF z v = z v := by
  unfold fanF
  rw [dif_neg fun ⟨p, hp⟩ => h p hp]

omit [Fintype V] in
lemma eraF_site (z : V → Fin 2) (p : P) : S.eraF z (S.s p) = 0 := by
  unfold eraF
  rw [if_pos ⟨p, rfl⟩]

omit [Fintype V] in
lemma eraF_other (z : V → Fin 2) {v : V} (h : ∀ p, S.s p ≠ v) : S.eraF z v = z v := by
  unfold eraF
  rw [if_neg fun ⟨p, hp⟩ => h p hp]

omit [Fintype V] in
/-- The parities along the paths can be prescribed: the recorded outcomes determine a
correction. -/
lemma exists_correction (r : P → Fin 2) :
    ∃ q : V → Fin 2, (∀ v, (∀ p, S.s p ≠ v) → q v = 0) ∧ ∀ p, q (S.s p) + q (S.pr p) = r p := by
  classical
  let Q : ℕ → V → Fin 2 := fun n => Nat.rec (fun _ => 0)
    (fun _ F v => if h : ∃ p, S.s p = v then r h.choose + F (S.pr h.choose) else 0) n
  have hQsucc : ∀ n v, Q (n + 1) v =
      if h : ∃ p, S.s p = v then r h.choose + Q n (S.pr h.choose) else 0 := fun _ _ => rfl
  have hQout : ∀ n v, (∀ p, S.s p ≠ v) → Q n v = 0 := by
    intro n v hv
    cases n with
    | zero => rfl
    | succ n => rw [hQsucc, dif_neg fun ⟨p, hp⟩ => hv p hp]
  have hQsite : ∀ n p, Q (n + 1) (S.s p) = r p + Q n (S.pr p) := by
    intro n p
    have h : ∃ q, S.s q = S.s p := ⟨p, rfl⟩
    rw [hQsucc, dif_pos h, S.s_inj h.choose_spec]
  refine ⟨fun v => if h : ∃ p, S.s p = v then Q (S.lev h.choose + 1) v else 0, ?_, ?_⟩
  · intro v hv
    simp only []
    rw [dif_neg fun ⟨p, hp⟩ => hv p hp]
  · have hq : ∀ p, (if h : ∃ q, S.s q = S.s p then Q (S.lev h.choose + 1) (S.s p) else 0) =
        Q (S.lev p + 1) (S.s p) := by
      intro p
      have h : ∃ q, S.s q = S.s p := ⟨p, rfl⟩
      rw [dif_pos h, S.s_inj h.choose_spec]
    intro p
    simp only []
    rw [hq, hQsite]
    rcases S.prev p with h | ⟨q, h1, -, h3⟩
    · rw [h, dif_neg fun ⟨q, hq'⟩ => S.rt_out p q hq'.symm, hQout _ _ fun q hq' =>
        S.rt_out p q hq'.symm]
      simp
    · rw [h1, hq, h3]
      generalize Q (S.lev q + 1) (S.s q) = b
      generalize r p = a
      revert a b
      decide

/-- The one-qubit gates of the Hadamard layer on the path sites. -/
noncomputable def hadL (v : V) : Matrix (Fin 2) (Fin 2) ℂ := by
  classical
  exact if ∃ p, S.s p = v then hada else 1

omit [Fintype V] in
lemma hadL_cl1 (v : V) : Cl1 (S.hadL v) := by
  unfold hadL
  split_ifs
  · exact Cl1.hada
  · exact Cl1.one

open Classical in
/-- The state after the Hadamard layer: the path sites are free. -/
noncomputable def freeM {Y : Type} (g : Y → V → Fin 2) : Matrix (V → Fin 2) Y ℂ :=
  fun x y => if ∀ v, (∀ p, S.s p ≠ v) → x v = g y v then 1 else 0

lemma had_step {Y : Type} (g : Y → V → Fin 2) (hg : ∀ y p, g y (S.s p) = 0) :
    ∃ z : ℂ, locOp S.hadL * detM g = z • S.freeM g := by
  classical
  refine ⟨∏ v, if ∃ p, S.s p = v then rh else 1, ?_⟩
  ext x y
  rw [mul_detM_apply, Matrix.smul_apply, smul_eq_mul]
  unfold locOp freeM hadL
  by_cases h : ∀ v, (∀ p, S.s p ≠ v) → x v = g y v
  · rw [if_pos h, mul_one]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : ∃ p, S.s p = v
    · obtain ⟨p, rfl⟩ := hv
      rw [if_pos ⟨p, rfl⟩, if_pos ⟨p, rfl⟩, hg]
      simp [hada]
    · rw [if_neg hv, if_neg hv, h v fun p hp => hv ⟨p, hp⟩, Matrix.one_apply_eq]
  · rw [if_neg h, mul_zero]
    push Not at h
    obtain ⟨v, hv1, hv2⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [if_neg fun ⟨p, hp⟩ => hv1 p hp, Matrix.one_apply_ne hv2]

/-- **Fan-out in 8 layers.** -/
theorem fanout : ClStep G {z | ∀ p, z (S.s p) = 0} S.fanF 8 := by
  classical
  intro Y g hg
  have hg' : ∀ y p, g y (S.s p) = 0 := hg
  -- the edges of one parity class are disjoint
  have hc : ∀ e : ℕ, Function.Injective fun p : {p : P // S.lev p % 2 = e} => S.pr p.1 :=
    fun e p q h => Subtype.ext (S.pr_inj h)
  have ht : ∀ e : ℕ, Function.Injective fun p : {p : P // S.lev p % 2 = e} => S.s p.1 :=
    fun e p q h => Subtype.ext (S.s_inj h)
  have hct : ∀ e : ℕ, ∀ p q : {p : P // S.lev p % 2 = e}, S.pr p.1 ≠ S.s q.1 := by
    intro e p q h
    rcases S.prev p.1 with h1 | ⟨q', h1, -, h3⟩
    · exact S.rt_out p.1 q.1 (h1.symm.trans h)
    · have h4 : q' = q.1 := S.s_inj (h1.symm.trans h)
      have h5 := p.2
      have h6 := q.2
      rw [h4] at h3
      omega
  have h1 : Proto G (detM g) (fun _ : Unit => S.freeM g) 1 :=
    (Proto.locals S.hadL S.hadL_cl1 (detM g)).map id fun _ => S.had_step g hg'
  refine h1.bind (t₂ := 7) fun _ =>
    (Proto.zz (fun p : {p : P // S.lev p % 2 = 1} => S.pr p.1) (fun p => S.s p.1) (hc 1) (ht 1)
      (hct 1) (fun p => S.adj p.1) _).bind (t₂ := 4) fun r₁ =>
    (Proto.zz (fun p : {p : P // S.lev p % 2 = 0} => S.pr p.1) (fun p => S.s p.1) (hc 0) (ht 0)
      (hct 0) (fun p => S.adj p.1) _).bind (t₂ := 1) fun r₀ => ?_
  -- the correction
  let r : P → Fin 2 := fun p =>
    if h : S.lev p % 2 = 1 then r₁ ⟨p, h⟩ else r₀ ⟨p, by omega⟩
  obtain ⟨q, hq0, hq⟩ := S.exists_correction r
  refine (Proto.flips q _).congr fun _ => ?_
  have hinv : Function.Involutive fun (z : V → Fin 2) v => z v + q v := fun z =>
    funext fun v => fin2_add_add _ _
  ext x y
  rw [detM_mul_apply hinv, zzOp_mul_apply, zzOp_mul_apply]
  have hkey : ((∀ p : {p : P // S.lev p % 2 = 0},
      (x (S.s p.1) + q (S.s p.1)) + (x (S.pr p.1) + q (S.pr p.1)) = r₀ p) ∧
      (∀ p : {p : P // S.lev p % 2 = 1},
      (x (S.s p.1) + q (S.s p.1)) + (x (S.pr p.1) + q (S.pr p.1)) = r₁ p) ∧
      ∀ v, (∀ p, S.s p ≠ v) → x v + q v = g y v) ↔ x = S.fanF (g y) := by
    have hsplit : ((∀ p : {p : P // S.lev p % 2 = 0},
        (x (S.s p.1) + q (S.s p.1)) + (x (S.pr p.1) + q (S.pr p.1)) = r₀ p) ∧
        (∀ p : {p : P // S.lev p % 2 = 1},
        (x (S.s p.1) + q (S.s p.1)) + (x (S.pr p.1) + q (S.pr p.1)) = r₁ p)) ↔
        ∀ p, x (S.s p) = x (S.pr p) := by
      have hbit : ∀ a b c d e : Fin 2, c + d = e → ((a + c) + (b + d) = e ↔ a = b) := by decide
      constructor
      · rintro ⟨h0, h1⟩ p
        by_cases hp : S.lev p % 2 = 1
        · refine (hbit _ _ _ _ _ (hq p)).mp ?_
          rw [show r p = r₁ ⟨p, hp⟩ from dif_pos hp]
          exact h1 ⟨p, hp⟩
        · refine (hbit _ _ _ _ _ (hq p)).mp ?_
          rw [show r p = r₀ ⟨p, by omega⟩ from dif_neg hp]
          exact h0 ⟨p, by omega⟩
      · intro h
        constructor
        · intro p
          have h1 := (hbit _ _ _ _ _ (hq p.1)).mpr (h p.1)
          have hp : ¬ S.lev p.1 % 2 = 1 := by have := p.2; omega
          rw [show r p.1 = r₀ p from dif_neg hp] at h1
          exact h1
        · intro p
          have h1 := (hbit _ _ _ _ _ (hq p.1)).mpr (h p.1)
          rw [show r p.1 = r₁ p from dif_pos p.2] at h1
          exact h1
    rw [← and_assoc, hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : ∀ v, (∀ p, S.s p ≠ v) → x v = g y v := fun v hv => by
        have := h2 v hv
        rwa [hq0 v hv, add_zero] at this
      have h4 : ∀ n p, S.lev p = n → x (S.s p) = g y (S.rt p) := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro p hp
          rw [h1 p]
          rcases S.prev p with h | ⟨p', h5, h6, h7⟩
          · rw [h]
            exact h3 _ fun p' h' => S.rt_out p p' h'.symm
          · rw [h5, h6]
            exact ih _ (by omega) p' rfl
      funext v
      by_cases hv : ∃ p, S.s p = v
      · obtain ⟨p, rfl⟩ := hv
        rw [S.fanF_site, h4 _ p rfl]
      · push Not at hv
        rw [S.fanF_other _ hv, h3 v hv]
    · rintro rfl
      refine ⟨fun p => ?_, fun v hv => ?_⟩
      · rw [S.fanF_site]
        rcases S.prev p with h | ⟨p', h5, h6, -⟩
        · rw [h, S.fanF_other _ fun p' h' => S.rt_out p p' h'.symm]
        · rw [h5, S.fanF_site, h6]
      · rw [S.fanF_other _ hv, hq0 v hv, add_zero]
  unfold freeM detM
  by_cases hx : x = S.fanF (g y)
  · obtain ⟨h0, h1, h2⟩ := hkey.mpr hx
    rw [if_pos h0, if_pos h1, if_pos h2]
    exact (if_pos hx).symm
  · have hx' : ¬ x = (S.fanF ∘ g) y := hx
    rw [if_neg hx']
    split_ifs with h0 h1 h2
    · exact absurd (hkey.mp ⟨h0, h1, h2⟩) hx
    · rfl
    · rfl
    · rfl

/-- **Erasing the copies in 3 layers.** -/
theorem erase : ClStep G {z | ∀ p, z (S.s p) = z (S.rt p)} S.eraF 3 := by
  classical
  intro Y g hg
  have hg' : ∀ y p, g y (S.s p) = g y (S.rt p) := hg
  refine (Proto.locals S.hadL S.hadL_cl1 (detM g)).bind (t₂ := 2) fun _ =>
    (Proto.measZ S.s S.s_inj _).bind (t₂ := 1) fun m => ?_
  -- parity of the outcomes seen by a root
  let σ : V → Fin 2 := fun v => ∑ p, if S.rt p = v then m p else 0
  let W : V → Matrix (Fin 2) (Fin 2) ℂ := fun v =>
    if h : ∃ p, S.s p = v then pauli1 ((m h.choose : ℕ) : ZMod 2) 0
    else pauli1 0 ((σ v : ℕ) : ZMod 2)
  have hW : ∀ v, Cl1 (W v) := by
    intro v
    simp only [W]
    split_ifs
    · exact Cl1.pauli _ _
    · exact Cl1.pauli _ _
  have hWs : ∀ p, W (S.s p) = pauli1 ((m p : ℕ) : ZMod 2) 0 := by
    intro p
    have h : ∃ q, S.s q = S.s p := ⟨p, rfl⟩
    simp only [W]
    rw [dif_pos h, S.s_inj h.choose_spec]
  have hWo : ∀ v, (∀ p, S.s p ≠ v) → W v = pauli1 0 ((σ v : ℕ) : ZMod 2) := by
    intro v hv
    simp only [W]
    rw [dif_neg fun ⟨p, hp⟩ => hv p hp]
  -- the measurement is a product of one-site projectors
  let M : V → Matrix (Fin 2) (Fin 2) ℂ := fun v =>
    if h : ∃ p, S.s p = v then projZ (m h.choose) else 1
  have hMs : ∀ p, M (S.s p) = projZ (m p) := by
    intro p
    have h : ∃ q, S.s q = S.s p := ⟨p, rfl⟩
    simp only [M]
    rw [dif_pos h, S.s_inj h.choose_spec]
  have hMo : ∀ v, (∀ p, S.s p ≠ v) → M v = 1 := by
    intro v hv
    simp only [M]
    rw [dif_neg fun ⟨p, hp⟩ => hv p hp]
  have hmeas : measOp S.s m = locOp M := by
    ext x y
    unfold measOp locOp
    by_cases h : x = y ∧ ∀ p, x (S.s p) = m p
    · rw [if_pos h]
      symm
      refine Finset.prod_eq_one fun v _ => ?_
      by_cases hv : ∃ p, S.s p = v
      · obtain ⟨p, rfl⟩ := hv
        rw [hMs, ← h.1]
        unfold projZ
        rw [if_pos ⟨rfl, h.2 p⟩]
      · push Not at hv
        rw [hMo v hv, ← h.1, Matrix.one_apply_eq]
    · rw [if_neg h]
      symm
      by_cases h1 : x = y
      · have h2 : ¬ ∀ p, x (S.s p) = m p := fun h' => h ⟨h1, h'⟩
        push Not at h2
        obtain ⟨p, hp⟩ := h2
        refine Finset.prod_eq_zero (Finset.mem_univ (S.s p)) ?_
        rw [hMs]
        unfold projZ
        rw [if_neg fun h' => hp h'.2]
      · have h2 : ∃ v, x v ≠ y v := by
          by_contra hcon
          push Not at hcon
          exact h1 (funext hcon)
        obtain ⟨v, hv⟩ := h2
        refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
        by_cases hv' : ∃ p, S.s p = v
        · obtain ⟨p, rfl⟩ := hv'
          rw [hMs]
          unfold projZ
          rw [if_neg fun h' => hv h'.1]
        · push Not at hv'
          rw [hMo v hv', Matrix.one_apply_ne hv]
  refine (Proto.locals W hW _).map id fun _ => ⟨∏ v, if ∃ p, S.s p = v then rh else 1, ?_⟩
  rw [hmeas, ← Matrix.mul_assoc, ← Matrix.mul_assoc, locOp_mul, locOp_mul]
  ext x y
  rw [mul_detM_apply, Matrix.smul_apply, smul_eq_mul]
  unfold locOp
  -- one-site factors
  have hsite : ∀ p, (W (S.s p) * M (S.s p) * S.hadL (S.s p)) (x (S.s p)) (g y (S.s p)) =
      if x (S.s p) = 0 then rh * sg (m p) (g y (S.rt p)) else 0 := by
    intro p
    have hH : S.hadL (S.s p) = hada := by
      unfold hadL
      rw [if_pos ⟨p, rfl⟩]
    rw [hWs, hMs, hH, hg']
    generalize x (S.s p) = a
    generalize g y (S.rt p) = b
    generalize m p = c
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [pauliX_apply]
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      rcases fin2_cases c with rfl | rfl <;> simp [projZ, hada, sg]
  have hother : ∀ v, (∀ p, S.s p ≠ v) → (W v * M v * S.hadL v) (x v) (g y v) =
      if x v = g y v then sg (σ v) (g y v) else 0 := by
    intro v hv
    have hH : S.hadL v = 1 := by
      unfold hadL
      rw [if_neg fun ⟨p, hp⟩ => hv p hp]
    rw [hWo v hv, hMo v hv, hH, Matrix.mul_one, Matrix.mul_one, pauliZ_apply]
  by_cases hx : x = S.eraF (g y)
  · have hdet : detM (S.eraF ∘ g) x y = 1 := if_pos hx
    rw [hdet, mul_one]
    -- signs cancel
    have hsgsum : ∀ (s : Finset P) (b : Fin 2) (v : V),
        sg (∑ p ∈ s, if S.rt p = v then m p else 0) b =
          ∏ p ∈ s, if S.rt p = v then sg (m p) b else 1 := by
      intro s b v
      have hadd : ∀ a a' b : Fin 2, sg (a + a') b = sg a b * sg a' b := by
        intro a a' b
        rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases a' with rfl | rfl <;>
          rcases fin2_cases b with rfl | rfl <;> simp [sg]
      have h0 : sg 0 b = 1 := by simp [sg]
      induction s using Finset.induction_on with
      | empty => simp [h0]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, hadd, ih]
        congr 1
        split_ifs
        · rfl
        · exact h0
    have hfac : ∀ v, (W v * M v * S.hadL v) (x v) (g y v) =
        (if ∃ p, S.s p = v then rh else 1) *
          ((∏ p, if S.s p = v then sg (m p) (g y (S.rt p)) else 1) *
            ∏ p, if S.rt p = v then sg (m p) (g y (S.rt p)) else 1) := by
      intro v
      by_cases hv : ∃ p, S.s p = v
      · obtain ⟨p, rfl⟩ := hv
        rw [hsite, hx, if_pos (S.eraF_site _ p), if_pos ⟨p, rfl⟩]
        have h1 : (∏ q, if S.s q = S.s p then sg (m q) (g y (S.rt q)) else 1) =
            sg (m p) (g y (S.rt p)) := by
          rw [Fintype.prod_eq_single p fun q hq => if_neg fun h => hq (S.s_inj h), if_pos rfl]
        have h2 : (∏ q, if S.rt q = S.s p then sg (m q) (g y (S.rt q)) else 1) = 1 :=
          Finset.prod_eq_one fun q _ => if_neg (S.rt_out q p)
        rw [h1, h2, mul_one]
      · push Not at hv
        rw [hother v hv, hx, if_pos (S.eraF_other _ hv), if_neg fun ⟨p, hp⟩ => hv p hp, one_mul]
        have h1 : (∏ q, if S.s q = v then sg (m q) (g y (S.rt q)) else 1) = 1 :=
          Finset.prod_eq_one fun q _ => if_neg (hv q)
        rw [h1, one_mul]
        simp only [σ]
        rw [hsgsum]
        refine Finset.prod_congr rfl fun p _ => ?_
        split_ifs with h
        · rw [h]
        · rfl
    rw [Finset.prod_congr rfl fun v _ => hfac v, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hswap : ∀ F : P → V, (∏ v, ∏ p, if F p = v then sg (m p) (g y (S.rt p)) else 1) =
        ∏ p, sg (m p) (g y (S.rt p)) := by
      intro F
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Fintype.prod_eq_single (F p) fun v hv => if_neg fun h => hv h.symm, if_pos rfl]
    rw [hswap S.s, hswap S.rt, ← Finset.prod_mul_distrib]
    have hsq : ∀ a b, sg a b * sg a b = 1 := by
      intro a b
      unfold sg
      split_ifs <;> norm_num
    rw [Finset.prod_eq_one fun p _ => hsq _ _, mul_one]
  · have hdet : detM (S.eraF ∘ g) x y = 0 := if_neg hx
    rw [hdet, mul_zero]
    have h2 : ∃ v, x v ≠ S.eraF (g y) v := by
      by_contra hcon
      push Not at hcon
      exact hx (funext hcon)
    obtain ⟨v, hv⟩ := h2
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    by_cases hv' : ∃ p, S.s p = v
    · obtain ⟨p, rfl⟩ := hv'
      rw [S.eraF_site] at hv
      exact (hsite p).trans (if_neg hv)
    · push Not at hv'
      rw [S.eraF_other _ hv'] at hv
      exact (hother v hv').trans (if_neg hv)

end PathSys

/-! ### CNOT gates along disjoint lines -/

/-- `k` lies strictly between `k₁` and `k₂`. -/
def Btw (k₁ k k₂ : ℕ) : Prop := (k₁ < k ∧ k < k₂) ∨ (k₂ < k ∧ k < k₁)

section Lines

variable {ι : Type} [Fintype ι] {m : ℕ} (φ : ι × Fin m → V)
  (hφ : Function.Injective φ)
  (hadj : ∀ i (k k' : Fin m), k.1 + 1 = k'.1 → G.Adj (φ (i, k)) (φ (i, k')))
  (k₁ k₂ : ι → Fin m)

/-- The interior sites of a family of lines, as paths hanging from the first ends. -/
def lineSys : PathSys G {p : ι × Fin m // Btw (k₁ p.1) p.2 (k₂ p.1)} where
  s p := φ p.1
  pr p := φ (p.1.1, if (k₁ p.1.1).1 < p.1.2.1 then ⟨p.1.2.1 - 1, by omega⟩
    else ⟨min (p.1.2.1 + 1) (m - 1), by have := p.1.2.2; omega⟩)
  rt p := φ (p.1.1, k₁ p.1.1)
  lev p := if (k₁ p.1.1).1 < p.1.2.1 then p.1.2.1 - (k₁ p.1.1).1 else (k₁ p.1.1).1 - p.1.2.1
  s_inj p q h := Subtype.ext (hφ h)
  pr_inj := by
    rintro ⟨⟨i, k⟩, hk⟩ ⟨⟨j, l⟩, hl⟩ h
    have h1 := hφ h
    rw [Prod.mk.injEq] at h1
    obtain ⟨rfl, h2⟩ := h1
    simp only [Btw] at hk hl h2
    have h3 := (k₁ i).2
    have h4 := (k₂ i).2
    have : k.1 = l.1 := by
      split_ifs at h2 with c1 c2 c2 <;> rw [Fin.ext_iff] at h2 <;> simp only [] at h2 <;> omega
    exact Subtype.ext (Prod.ext rfl (Fin.ext this))
  adj := by
    rintro ⟨⟨i, k⟩, hk⟩
    simp only [Btw] at hk
    have h3 := (k₁ i).2
    simp only []
    split_ifs with c1
    · exact hadj i _ _ (by simp only []; omega)
    · exact (hadj i _ _ (by simp only []; omega)).symm
  rt_out := by
    rintro ⟨⟨i, k⟩, hk⟩ ⟨⟨j, l⟩, hl⟩ h
    have h1 := hφ h
    rw [Prod.mk.injEq] at h1
    obtain ⟨rfl, h2⟩ := h1
    simp only [Btw, ← h2] at hl
    omega
  prev := by
    rintro ⟨⟨i, k⟩, hk⟩
    simp only [Btw] at hk
    have h3 := (k₁ i).2
    simp only []
    by_cases c1 : (k₁ i).1 < k.1
    · rw [if_pos c1, if_pos c1]
      by_cases c2 : (k₁ i).1 + 1 = k.1
      · left
        congr 2
        exact Fin.ext (by simp only []; omega)
      · right
        refine ⟨⟨(i, ⟨k.1 - 1, by omega⟩), ?_⟩, rfl, rfl, ?_⟩
        · simp only [Btw]; omega
        · simp only []
          rw [if_pos (by omega)]
          omega
    · rw [if_neg c1, if_neg c1]
      by_cases c2 : k.1 + 1 = (k₁ i).1
      · left
        congr 2
        exact Fin.ext (by simp only []; omega)
      · right
        refine ⟨⟨(i, ⟨min (k.1 + 1) (m - 1), by omega⟩), ?_⟩, rfl, rfl, ?_⟩
        · simp only [Btw]; omega
        · simp only []
          rw [if_neg (by omega)]
          omega

include hφ hadj in
/-- **CNOT gates between the ends of disjoint lines in 12 layers**, provided the interior sites
of the lines are in `|0⟩`; they are returned to `|0⟩`. -/
theorem line_cnot (hne : ∀ i, k₁ i ≠ k₂ i) :
    ClStep G {z | ∀ i (k : Fin m), Btw (k₁ i) k (k₂ i) → z (φ (i, k)) = 0}
      (addF (fun i => φ (i, k₁ i)) (fun i => φ (i, k₂ i))) 12 := by
  classical
  let S := lineSys (G := G) φ hφ hadj k₁ k₂
  -- the site next to the second end
  let ls : ι → Fin m := fun i => if (k₁ i).1 < (k₂ i).1 then ⟨(k₂ i).1 - 1, by omega⟩
    else ⟨min ((k₂ i).1 + 1) (m - 1), by have := (k₂ i).2; omega⟩
  have hne' : ∀ i, (k₁ i).1 ≠ (k₂ i).1 := fun i h => hne i (Fin.ext h)
  have hls : ∀ i, ls i = k₁ i ∨ Btw (k₁ i) (ls i) (k₂ i) := by
    intro i
    have h1 := hne' i
    have h2 := (k₁ i).2
    simp only [ls, Btw]
    by_cases c : (k₁ i).1 < (k₂ i).1
    · rw [if_pos c]
      by_cases c2 : (k₁ i).1 + 1 = (k₂ i).1
      · left; exact Fin.ext (by simp only []; omega)
      · right; simp only []; omega
    · rw [if_neg c]
      by_cases c2 : (k₂ i).1 + 1 = (k₁ i).1
      · left; exact Fin.ext (by simp only []; omega)
      · right; simp only []; omega
  have hsS : ∀ p, S.s p = φ p.1 := fun _ => rfl
  have hrS : ∀ p, S.rt p = φ (p.1.1, k₁ p.1.1) := fun _ => rfl
  -- the CNOT layer at the second ends
  have hc : Function.Injective fun i => φ (i, ls i) := fun i j h => congrArg Prod.fst (hφ h)
  have ht : Function.Injective fun i => φ (i, k₂ i) := fun i j h => congrArg Prod.fst (hφ h)
  have hct : ∀ i j, φ (i, ls i) ≠ φ (j, k₂ j) := by
    intro i j h
    have h1 := hφ h
    rw [Prod.mk.injEq] at h1
    obtain ⟨rfl, h2⟩ := h1
    rcases hls i with h3 | h3
    · exact hne i (h3.symm.trans h2)
    · rw [h2] at h3
      simp only [Btw] at h3
      omega
  have had : ∀ i, G.Adj (φ (i, ls i)) (φ (i, k₂ i)) := by
    intro i
    have h1 := hne' i
    have h2 := (k₁ i).2
    simp only [ls]
    split_ifs with c
    · exact hadj i _ _ (by simp only []; omega)
    · exact (hadj i _ _ (by simp only []; omega)).symm
  -- second ends are neither path sites nor roots
  have ht_path : ∀ i p, φ (i, k₂ i) ≠ S.s p := by
    rintro i ⟨⟨j, l⟩, hl⟩ h
    have h1 := hφ h
    rw [Prod.mk.injEq] at h1
    obtain ⟨rfl, h2⟩ := h1
    simp only [Btw, ← h2] at hl
    omega
  have ht_root : ∀ i p, φ (i, k₂ i) ≠ S.rt p := by
    rintro i ⟨⟨j, l⟩, hl⟩ h
    have h1 := hφ h
    rw [Prod.mk.injEq] at h1
    obtain ⟨rfl, h2⟩ := h1
    exact hne i h2.symm
  have h1 := S.fanout
  have h2 := ClStep.cnots (G := G) (fun i => φ (i, ls i)) (fun i => φ (i, k₂ i)) hc ht hct had
  have h3 := S.erase
  have h12 := h1.comp h2 fun _ _ => Set.mem_univ _
  have h123 := h12.comp h3 (by
    intro z _ p
    change addF _ _ (S.fanF z) (S.s p) = addF _ _ (S.fanF z) (S.rt p)
    rw [addF_other _ fun i => ht_path i p, addF_other _ fun i => ht_root i p, S.fanF_site,
      S.fanF_other _ fun q h => S.rt_out p q h.symm])
  refine (h123.dom ?_).congr ?_
  · intro z hz p
    exact hz p.1.1 p.1.2 p.2
  · intro z hz
    funext v
    change S.eraF (addF _ _ (S.fanF z)) v = _
    by_cases hv : ∃ p, S.s p = v
    · obtain ⟨p, rfl⟩ := hv
      rw [S.eraF_site, addF_other _ fun i => ht_path i p]
      exact (hz p.1.1 p.1.2 p.2).symm
    · push Not at hv
      rw [S.eraF_other _ hv]
      by_cases hv' : ∃ i, φ (i, k₂ i) = v
      · obtain ⟨i, rfl⟩ := hv'
        rw [addF_target ht, addF_target ht, S.fanF_other _ hv]
        congr 1
        rcases hls i with h4 | h4
        · rw [h4]
          refine S.fanF_other _ fun p hp => S.rt_out p p ?_
          rcases p with ⟨⟨j, l⟩, hl⟩
          have h5 := hφ hp
          rw [Prod.mk.injEq] at h5
          obtain ⟨h6, h7⟩ := h5
          subst h6
          rw [h7] at hl
          simp only [Btw] at hl
          omega
        · exact S.fanF_site z ⟨(i, ls i), h4⟩
      · push Not at hv'
        rw [addF_other _ hv', addF_other _ hv', S.fanF_other _ hv]

end Lines

end IntrinsicCost
