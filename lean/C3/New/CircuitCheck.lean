import C3.New.Relations

/-!
# A checker for syndrome extraction circuits

The checker reads a program backwards.  It keeps two tables of `W` relations, one of type `X` and one
of type `Z`.  Row `i` of a table is a set of sites, a set of registers for the sign and a set of data
qubits at the input.  A table is one natural number, whose bit `W * v + i` is the entry of row `i` at
the site or register `v`, so that an operation of the program becomes a few operations on whole
columns.

At the end of the circuit the rows are the checks, whose signs are the registers with their
outcomes, and bases of the Pauli products of either type that commute with the checks.  Going
backwards, a measurement removes its register from the signs, a reset clears its site, and the
remaining table has to be the one of the data qubits at the input with all signs positive.

`backProg_sound` is the soundness of the backward pass for all outcomes of all trajectories, and
`circuit_of_check` is the resulting theorem on exact extraction circuits.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Packed tables -/

section Tables

/-- Column `v` of a table with `W` rows. -/
def col (W T v : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul W v)) (Nat.pow 2 W)

/-- Add the column vector `c` to column `v`. -/
def addC (W T v c : ℕ) : ℕ := Nat.xor T (Nat.shiftLeft c (Nat.mul W v))

/-- Add `c` to all columns in a list. -/
def addAll (W c : ℕ) : List ℕ → ℕ → ℕ
  | [], T => T
  | v :: m, T => force (addC W T v c) fun T' => addAll W c m T'

variable {W T v c i u : ℕ}

lemma col_lt : col W T v < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos W)

lemma testBit_col (hi : i < W) : (col W T v).testBit i = T.testBit (W * v + i) := by
  change ((T >>> (W * v)) % 2 ^ W).testBit i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hi]

lemma testBit_addC (hi : i < W) (hc : c < 2 ^ W) :
    (addC W T v c).testBit (W * u + i) = (T.testBit (W * u + i) ^^ (decide (u = v) && c.testBit i)) := by
  change (T ^^^ (c <<< (W * v))).testBit _ = _
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  congr 1
  rcases lt_trichotomy u v with h | h | h
  · have h1 : ¬ W * u + i ≥ W * v := by
      have : W * (u + 1) ≤ W * v := Nat.mul_le_mul_left _ h
      rw [Nat.mul_add] at this
      omega
    simp [h1, h.ne]
  · subst h
    simp
  · have h1 : W * v + W ≤ W * u := by
      have : W * (v + 1) ≤ W * u := Nat.mul_le_mul_left _ h
      rwa [Nat.mul_add, Nat.mul_one] at this
    have h2 : c.testBit (W * u + i - W * v) = false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [h2, h.ne']

lemma col_eq_zero (h : Nat.beq (col W T v) 0 = true) (hi : i < W) : T.testBit (W * v + i) = false := by
  rw [← testBit_col hi, Nat.eq_of_beq_eq_true h, Nat.zero_testBit]

end Tables

/-! ### The backward step -/

/-- One operation read backwards.  `tx`, `tz` are the tables of sites and `sx`, `sz` the tables of
registers of the two types of relations. -/
def backGate (W : ℕ) (g : Gate) (tx tz sx sz : ℕ) (k : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  match g with
  | .prep true v => cond (Nat.beq (col W tz v) 0)
      (force (addC W tx v (col W tx v)) fun tx' => k tx' tz sx sz) false
  | .prep false v => cond (Nat.beq (col W tx v) 0)
      (force (addC W tz v (col W tz v)) fun tz' => k tx tz' sx sz) false
  | .cx c t => force (addC W tx t (col W tx c)) fun tx' =>
      force (addC W tz c (col W tz t)) fun tz' => k tx' tz' sx sz
  | .m1 true v r => cond (Nat.beq (col W tz v) 0) (cond (Nat.beq (col W sz r) 0)
      (force (addC W tx v (col W sx r)) fun tx' =>
        force (addC W sx r (col W sx r)) fun sx' => k tx' tz sx' sz) false) false
  | .m1 false v r => cond (Nat.beq (col W tx v) 0) (cond (Nat.beq (col W sx r) 0)
      (force (addC W tz v (col W sz r)) fun tz' =>
        force (addC W sz r (col W sz r)) fun sz' => k tx tz' sx sz') false) false
  | .m2 true u v r => cond (Nat.beq (col W tz u) (col W tz v)) (cond (Nat.beq (col W sz r) 0)
      (force (addC W (addC W tx u (col W sx r)) v (col W sx r)) fun tx' =>
        force (addC W sx r (col W sx r)) fun sx' => k tx' tz sx' sz) false) false
  | .m2 false u v r => cond (Nat.beq (col W tx u) (col W tx v)) (cond (Nat.beq (col W sx r) 0)
      (force (addC W (addC W tz u (col W sz r)) v (col W sz r)) fun tz' =>
        force (addC W sz r (col W sz r)) fun sz' => k tx tz' sx sz') false) false
  | .fix true v m => force (addAll W (col W tz v) m sz) fun sz' => k tx tz sx sz'
  | .fix false v m => force (addAll W (col W tx v) m sx) fun sx' => k tx tz sx' sz

section Equations

variable (W tx tz sx sz : ℕ) (k : ℕ → ℕ → ℕ → ℕ → Bool)

lemma backGate_prep_plus (v : ℕ) : backGate W (.prep true v) tx tz sx sz k =
    cond (Nat.beq (col W tz v) 0)
      (force (addC W tx v (col W tx v)) fun tx' => k tx' tz sx sz) false := rfl

lemma backGate_prep_zero (v : ℕ) : backGate W (.prep false v) tx tz sx sz k =
    cond (Nat.beq (col W tx v) 0)
      (force (addC W tz v (col W tz v)) fun tz' => k tx tz' sx sz) false := rfl

lemma backGate_cx (c t : ℕ) : backGate W (.cx c t) tx tz sx sz k =
    force (addC W tx t (col W tx c)) fun tx' =>
      force (addC W tz c (col W tz t)) fun tz' => k tx' tz' sx sz := rfl

lemma backGate_mx (v r : ℕ) : backGate W (.m1 true v r) tx tz sx sz k =
    cond (Nat.beq (col W tz v) 0) (cond (Nat.beq (col W sz r) 0)
      (force (addC W tx v (col W sx r)) fun tx' =>
        force (addC W sx r (col W sx r)) fun sx' => k tx' tz sx' sz) false) false := rfl

lemma backGate_mz (v r : ℕ) : backGate W (.m1 false v r) tx tz sx sz k =
    cond (Nat.beq (col W tx v) 0) (cond (Nat.beq (col W sx r) 0)
      (force (addC W tz v (col W sz r)) fun tz' =>
        force (addC W sz r (col W sz r)) fun sz' => k tx tz' sx sz') false) false := rfl

lemma backGate_mxx (u v r : ℕ) : backGate W (.m2 true u v r) tx tz sx sz k =
    cond (Nat.beq (col W tz u) (col W tz v)) (cond (Nat.beq (col W sz r) 0)
      (force (addC W (addC W tx u (col W sx r)) v (col W sx r)) fun tx' =>
        force (addC W sx r (col W sx r)) fun sx' => k tx' tz sx' sz) false) false := rfl

lemma backGate_mzz (u v r : ℕ) : backGate W (.m2 false u v r) tx tz sx sz k =
    cond (Nat.beq (col W tx u) (col W tx v)) (cond (Nat.beq (col W sx r) 0)
      (force (addC W (addC W tz u (col W sz r)) v (col W sz r)) fun tz' =>
        force (addC W sz r (col W sz r)) fun sz' => k tx tz' sx sz') false) false := rfl

lemma backGate_fixX (v : ℕ) (m : List ℕ) : backGate W (.fix true v m) tx tz sx sz k =
    force (addAll W (col W tz v) m sz) fun sz' => k tx tz sx sz' := rfl

lemma backGate_fixZ (v : ℕ) (m : List ℕ) : backGate W (.fix false v m) tx tz sx sz k =
    force (addAll W (col W tx v) m sx) fun sx' => k tx tz sx' sz := rfl

end Equations

/-- A layer read backwards. -/
def backLayer (W : ℕ) : List Gate → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool
  | [], tx, tz, sx, sz, k => k tx tz sx sz
  | g :: l, tx, tz, sx, sz, k => backGate W g tx tz sx sz fun a b c d => backLayer W l a b c d k

/-- A program read backwards. -/
def backProg (W : ℕ) : List (List Gate) → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool
  | [], tx, tz, sx, sz, k => k tx tz sx sz
  | l :: P, tx, tz, sx, sz, k => backProg W P tx tz sx sz fun a b c d => backLayer W l a b c d k

/-! ### Soundness of the backward step -/

/-- A numbering of the sites. -/
structure Coding (V : Type) (N : ℕ) where
  /-- The number of a site. -/
  enc : V → ℕ
  /-- The site of a number. -/
  dec : ℕ → V
  enc_lt : ∀ v, enc v < N
  dec_enc : ∀ v, dec (enc v) = v
  enc_dec : ∀ i, i < N → enc (dec i) = i

/-- The numbering of `Fin N` by itself. -/
def finCoding (N : ℕ) [NeZero N] : Coding (Fin N) N where
  enc := Fin.val
  dec := Fin.ofNat N
  enc_lt := fun v => v.2
  dec_enc := fun v => by ext; simp
  enc_dec := fun i hi => by simp [Nat.mod_eq_of_lt hi]

section Sound

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {N : ℕ} (cd : Coding V N) (W R : ℕ)

/-- Row `i` of a table of sites. -/
def rowV (T i : ℕ) : V → Bool := fun v => T.testBit (W * cd.enc v + i)

/-- The sign of row `i` of a table of registers. -/
def sgn (S i : ℕ) (ρ : ℕ → ZMod 2) : ZMod 2 :=
  ∑ r ∈ Finset.range R, bif S.testBit (W * r + i) then ρ r else 0

/-- The relations of the tables hold for the matrix `A` and the registers `ρ`.  The input part of
row `i` is `ax i` or `az i`. -/
def Holds (ax az : ℕ → D → Bool) (tx tz sx sz : ℕ) (ρ : ℕ → ZMod 2)
    (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) : Prop :=
  ∀ i < W, RelX (rowV cd W tx i) (ax i) (sgn W R sx i ρ) A ∧
    RelZ (rowV cd W tz i) (az i) (sgn W R sz i ρ) A

variable {cd W R}

omit [Fintype V] [DecidableEq V] in
lemma dec_eq_iff {v : ℕ} (hv : v < N) (w : V) : cd.enc w = v ↔ w = cd.dec v :=
  ⟨fun h => by rw [← h, cd.dec_enc], fun h => by rw [h, cd.enc_dec v hv]⟩

lemma rowV_addC {T v c i : ℕ} (hi : i < W) (hv : v < N) (hc : c < 2 ^ W) (w : V) :
    rowV cd W (addC W T v c) i w = (rowV cd W T i w ^^ (decide (w = cd.dec v) && c.testBit i)) := by
  unfold rowV
  rw [testBit_addC hi hc]
  congr 2
  exact decide_eq_decide.mpr (dec_eq_iff hv w)

omit [Fintype V] [DecidableEq V] in
lemma rowV_dec {T v i : ℕ} (hv : v < N) : rowV cd W T i (cd.dec v) = T.testBit (W * v + i) := by
  unfold rowV
  rw [cd.enc_dec v hv]

lemma sgn_addC {S r c i : ℕ} (hi : i < W) (hr : r < R) (hc : c < 2 ^ W) (ρ : ℕ → ZMod 2) :
    sgn W R (addC W S r c) i ρ = sgn W R S i ρ + bif c.testBit i then ρ r else 0 := by
  unfold sgn
  have h1 : ∀ r', (bif (addC W S r c).testBit (W * r' + i) then ρ r' else 0) =
      (bif S.testBit (W * r' + i) then ρ r' else 0) +
        if r' = r then (bif c.testBit i then ρ r else 0) else 0 := by
    intro r'
    rw [testBit_addC hi hc]
    by_cases h : r' = r
    · subst h
      cases S.testBit (W * r' + i) <;> cases c.testBit i <;> simp [CharTwo.add_self_eq_zero]
    · simp [h]
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range R) r, if_pos (Finset.mem_range.mpr hr)]

lemma sgn_update {S r i : ℕ} (h : S.testBit (W * r + i) = false) (ρ : ℕ → ZMod 2) (o : ZMod 2) :
    sgn W R S i (Function.update ρ r o) = sgn W R S i ρ := by
  unfold sgn
  refine Finset.sum_congr rfl fun r' _ => ?_
  by_cases hr : r' = r
  · subst hr; rw [h]; rfl
  · rw [Function.update_of_ne hr]

lemma sgn_addAll {c i : ℕ} (hi : i < W) (hc : c < 2 ^ W) (ρ : ℕ → ZMod 2) :
    ∀ (m : List ℕ) (S : ℕ), (∀ r ∈ m, r < R) →
      sgn W R (addAll W c m S) i ρ = sgn W R S i ρ + bif c.testBit i then (m.map ρ).sum else 0
  | [], S, _ => by
    unfold addAll
    cases c.testBit i <;> simp
  | r :: m, S, h => by
    unfold addAll
    rw [force_eq, sgn_addAll hi hc ρ m _ fun r' hr => h r' (List.mem_cons_of_mem _ hr),
      sgn_addC hi (h r List.mem_cons_self) hc, List.map_cons, List.sum_cons]
    cases c.testBit i
    · simp
    · simp only [cond_true]; ring

/-- After a measurement the sign of a row that contains the register is the old sign plus the
outcome. -/
lemma sgn_measured {S r i : ℕ} (hi : i < W) (hr : r < R) (ρ : ℕ → ZMod 2) (o : ZMod 2) :
    sgn W R S i (Function.update ρ r o) =
      sgn W R (addC W S r (col W S r)) i ρ + bif S.testBit (W * r + i) then o else 0 := by
  have h1 : (addC W S r (col W S r)).testBit (W * r + i) = false := by
    rw [testBit_addC hi col_lt, testBit_col hi]; simp
  rw [← sgn_update h1 ρ o, sgn_addC hi hr col_lt, testBit_col hi, Function.update_self]
  cases S.testBit (W * r + i)
  · simp
  · simp only [cond_true]
    have := CharTwo.add_self_eq_zero o
    linear_combination -this

/-- Sites and registers of an operation are in the tables. -/
def Gate.InRange (N R : ℕ) : Gate → Prop
  | .prep _ v => v < N
  | .cx c t => c < N ∧ t < N
  | .m1 _ v r => v < N ∧ r < R
  | .m2 _ u v r => u < N ∧ v < N ∧ r < R
  | .fix _ v m => v < N ∧ ∀ r ∈ m, r < R

lemma ov_ind_single (b : V → Bool) (v : V) (h : b v = false) : ov b (ind {v}) = 0 := by
  rw [ov_ind, Finset.sum_singleton, h]; rfl

lemma ov_ind_pair (b : V → Bool) {u v : V} (huv : u ≠ v) (h : b u = b v) :
    ov b (ind {u, v}) = 0 := by
  rw [ov_ind, Finset.sum_pair huv, h]
  exact CharTwo.add_self_eq_zero _

/-- **Soundness of one backward step.** -/
theorem backGate_sound {g : Gate} (hg : g.Legal G cd.dec) (hr : g.InRange N R)
    {ax az : ℕ → D → Bool} {tx tz sx sz : ℕ} {k : ℕ → ℕ → ℕ → ℕ → Bool}
    (h : backGate W g tx tz sx sz k = true) :
    ∃ tx' tz' sx' sz', k tx' tz' sx' sz' = true ∧
      ∀ (ρ₀ ρ : ℕ → ZMod 2), (∀ x v m, g = .fix x v m → ∀ r ∈ m, ρ₀ r = ρ r) →
      ∀ (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) (o : Fin (gateOp cd.dec ρ₀ g).nOut)
        (a : Fin (gateOp cd.dec ρ₀ g).nKr),
        Holds cd W R ax az tx' tz' sx' sz' ρ A →
        Holds cd W R ax az tx tz sx sz (g.write o.val ρ)
          (embedOp (gateOp cd.dec ρ₀ g).sites ((gateOp cd.dec ρ₀ g).kraus o a) * A) := by
  cases g with
  | prep x v =>
    have hv : v < N := hr
    cases x
    · -- reset to `|0⟩`
      rw [backGate_prep_zero] at h
      cases h0 : Nat.beq (col W tx v) 0
      · rw [h0] at h; simp at h
      rw [h0, cond_true, force_eq] at h
      refine ⟨_, _, _, _, h, fun ρ₀ ρ _ A o a H i hi => ?_⟩
      have hA := act_prep false (cd.dec v) a A
      refine ⟨RelX.prep_zero hA ?_ (H i hi).1, RelZ.prep_zero hA ?_ (H i hi).2⟩
      · rw [rowV_dec hv]; exact col_eq_zero h0 hi
      · intro w
        rw [rowV_addC hi hv col_lt, testBit_col hi, rowV_dec hv]
    · rw [backGate_prep_plus] at h
      cases h0 : Nat.beq (col W tz v) 0
      · rw [h0] at h; simp at h
      rw [h0, cond_true, force_eq] at h
      refine ⟨_, _, _, _, h, fun ρ₀ ρ _ A o a H i hi => ?_⟩
      have hA := act_prep true (cd.dec v) a A
      refine ⟨RelX.prep_plus hA ?_ (H i hi).1, RelZ.prep_plus hA ?_ (H i hi).2⟩
      · intro w
        rw [rowV_addC hi hv col_lt, testBit_col hi, rowV_dec hv]
      · rw [rowV_dec hv]; exact col_eq_zero h0 hi
  | cx c t =>
    obtain ⟨hc, ht⟩ := hr
    rw [backGate_cx] at h
    rw [force_eq, force_eq] at h
    refine ⟨_, _, _, _, h, fun ρ₀ ρ _ A o a H i hi => ?_⟩
    have hne : cd.dec c ≠ cd.dec t := G.ne_of_adj hg
    have hA : ∀ x y, (embedOp (gateOp cd.dec ρ₀ (.cx c t)).sites
        ((gateOp cd.dec ρ₀ (.cx c t)).kraus o a) * A) x y =
        A (Function.update x (cd.dec t) (x (cd.dec t) + x (cd.dec c))) y := by
      intro x y
      have h1 : (gateOp cd.dec ρ₀ (.cx c t)).kraus o a =
          QOp.cnotOn ⟨cd.dec c, Finset.mem_insert_self _ _⟩
            ⟨cd.dec t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ := if_neg hne
      rw [h1]
      exact act_cx hne A x y
    refine ⟨RelX.cx hne hA ?_ (H i hi).1, RelZ.cx hne hA ?_ (H i hi).2⟩
    · intro w
      rw [rowV_addC hi ht col_lt, testBit_col hi, rowV_dec hc]
    · intro w
      rw [rowV_addC hi hc col_lt, testBit_col hi, rowV_dec ht]
  | m1 x v r =>
    obtain ⟨hv, hrR⟩ := hr
    cases x
    · rw [backGate_mz] at h
      cases h0 : Nat.beq (col W tx v) 0
      · rw [h0] at h; simp at h
      cases h1 : Nat.beq (col W sx r) 0
      · rw [h0, h1] at h; simp at h
      rw [h0, h1, cond_true, cond_true, force_eq, force_eq] at h
      refine ⟨_, _, _, _, h, fun ρ₀ ρ _ A o a H i hi => ?_⟩
      have hA := act_measZ {cd.dec v} ((o.val : ℕ) : ZMod 2) A
      refine ⟨RelX.measZ hA ?_ ?_, RelZ.measZ (e := sz.testBit (W * r + i)) hA ?_
        (sgn_measured hi hrR ρ _) (H i hi).2⟩
      · exact ov_ind_single _ _ (by rw [rowV_dec hv]; exact col_eq_zero h0 hi)
      · change RelX _ _ (sgn W R sx i (Function.update ρ r _)) A
        rw [sgn_update (col_eq_zero h1 hi)]
        exact (H i hi).1
      · intro w
        rw [rowV_addC hi hv col_lt, testBit_col hi]
        simp [ind]
    · rw [backGate_mx] at h
      cases h0 : Nat.beq (col W tz v) 0
      · rw [h0] at h; simp at h
      cases h1 : Nat.beq (col W sz r) 0
      · rw [h0, h1] at h; simp at h
      rw [h0, h1, cond_true, cond_true, force_eq, force_eq] at h
      refine ⟨_, _, _, _, h, fun ρ₀ ρ _ A o a H i hi => ?_⟩
      have hA := act_measX {cd.dec v} ((o.val : ℕ) : ZMod 2) A
      refine ⟨RelX.measX (e := sx.testBit (W * r + i)) hA ?_ (sgn_measured hi hrR ρ _) (H i hi).1,
        RelZ.measX hA ?_ ?_⟩
      · intro w
        rw [rowV_addC hi hv col_lt, testBit_col hi]
        simp [ind]
      · exact ov_ind_single _ _ (by rw [rowV_dec hv]; exact col_eq_zero h0 hi)
      · change RelZ _ _ (sgn W R sz i (Function.update ρ r _)) A
        rw [sgn_update (col_eq_zero h1 hi)]
        exact (H i hi).2
  | m2 x u v r =>
    obtain ⟨hu, hv, hrR⟩ := hr
    have hne : cd.dec u ≠ cd.dec v := G.ne_of_adj hg
    have hpair : ∀ (T c i : ℕ), i < W → c < 2 ^ W → ∀ w, rowV cd W (addC W (addC W T u c) v c) i w =
        (rowV cd W T i w ^^ (ind {cd.dec u, cd.dec v} w && c.testBit i)) := by
      intro T c i hi hc w
      rw [rowV_addC hi hv hc, rowV_addC hi hu hc, Bool.xor_assoc]
      congr 1
      unfold ind
      by_cases h1 : w = cd.dec u
      · have h2 : w ≠ cd.dec v := fun h => hne (h1.symm.trans h)
        simp [h1, hne]
      · by_cases h2 : w = cd.dec v
        · simp [h2, hne.symm]
        · simp [h1, h2]
    cases x
    · rw [backGate_mzz] at h
      cases h0 : Nat.beq (col W tx u) (col W tx v)
      · rw [h0] at h; simp at h
      cases h1 : Nat.beq (col W sx r) 0
      · rw [h0, h1] at h; simp at h
      rw [h0, h1, cond_true, cond_true, force_eq, force_eq] at h
      refine ⟨_, _, _, _, h, fun ρ₀ ρ _ A o a H i hi => ?_⟩
      have hA := act_measZ {cd.dec u, cd.dec v} ((o.val : ℕ) : ZMod 2) A
      refine ⟨RelX.measZ hA ?_ ?_, RelZ.measZ (e := sz.testBit (W * r + i)) hA ?_
        (sgn_measured hi hrR ρ _) (H i hi).2⟩
      · refine ov_ind_pair _ hne ?_
        rw [rowV_dec hu, rowV_dec hv, ← testBit_col hi, ← testBit_col hi,
          Nat.eq_of_beq_eq_true h0]
      · change RelX _ _ (sgn W R sx i (Function.update ρ r _)) A
        rw [sgn_update (col_eq_zero h1 hi)]
        exact (H i hi).1
      · intro w
        rw [hpair _ _ _ hi col_lt, testBit_col hi]
    · rw [backGate_mxx] at h
      cases h0 : Nat.beq (col W tz u) (col W tz v)
      · rw [h0] at h; simp at h
      cases h1 : Nat.beq (col W sz r) 0
      · rw [h0, h1] at h; simp at h
      rw [h0, h1, cond_true, cond_true, force_eq, force_eq] at h
      refine ⟨_, _, _, _, h, fun ρ₀ ρ _ A o a H i hi => ?_⟩
      have hA := act_measX {cd.dec u, cd.dec v} ((o.val : ℕ) : ZMod 2) A
      refine ⟨RelX.measX (e := sx.testBit (W * r + i)) hA ?_ (sgn_measured hi hrR ρ _) (H i hi).1,
        RelZ.measX hA ?_ ?_⟩
      · intro w
        rw [hpair _ _ _ hi col_lt, testBit_col hi]
      · refine ov_ind_pair _ hne ?_
        rw [rowV_dec hu, rowV_dec hv, ← testBit_col hi, ← testBit_col hi,
          Nat.eq_of_beq_eq_true h0]
      · change RelZ _ _ (sgn W R sz i (Function.update ρ r _)) A
        rw [sgn_update (col_eq_zero h1 hi)]
        exact (H i hi).2
  | fix x v m =>
    obtain ⟨hv, hm⟩ := hr
    have hsum : ∀ ρ₀ ρ : ℕ → ZMod 2, (∀ x' v' m', Gate.fix x v m = .fix x' v' m' →
        ∀ r ∈ m', ρ₀ r = ρ r) → (m.map ρ₀).sum = (m.map ρ).sum := by
      intro ρ₀ ρ h1
      congr 1
      exact List.map_congr_left fun r hr => h1 x v m rfl r hr
    cases x
    · rw [backGate_fixZ] at h
      rw [force_eq] at h
      refine ⟨_, _, _, _, h, fun ρ₀ ρ hρ A o a H i hi => ?_⟩
      have hA := act_fixZ (cd.dec v) (m.map ρ₀).sum A
      refine ⟨RelX.fixZ hA ?_ (H i hi).1, RelZ.fixZ hA (H i hi).2⟩
      change sgn W R sx i ρ = _
      rw [sgn_addAll hi col_lt ρ m sx hm, testBit_col hi, rowV_dec hv, hsum ρ₀ ρ hρ, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    · rw [backGate_fixX] at h
      rw [force_eq] at h
      refine ⟨_, _, _, _, h, fun ρ₀ ρ hρ A o a H i hi => ?_⟩
      have hA := act_fixX (cd.dec v) (m.map ρ₀).sum A
      refine ⟨RelX.fixX hA (H i hi).1, RelZ.fixX hA ?_ (H i hi).2⟩
      change sgn W R sz i ρ = _
      rw [sgn_addAll hi col_lt ρ m sz hm, testBit_col hi, rowV_dec hv, hsum ρ₀ ρ hρ, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]

/-- A measurement. -/
def Gate.isMeas : Gate → Bool
  | .m1 _ _ _ => true
  | .m2 _ _ _ _ => true
  | _ => false

/-- A conditioned Pauli gate. -/
def Gate.isFix : Gate → Bool
  | .fix _ _ _ => true
  | _ => false

lemma record_of_noMeas : ∀ (l : List Gate) (o : Fin l.length → ℕ) (ρ : ℕ → ZMod 2),
    (∀ g ∈ l, g.isMeas = false) → record l o ρ = ρ
  | [], _, _, _ => rfl
  | g :: l, o, ρ, h => by
    unfold record
    rw [record_of_noMeas l _ ρ fun g' hg => h g' (List.mem_cons_of_mem _ hg)]
    have := h g List.mem_cons_self
    cases g <;> first | rfl | simp [Gate.isMeas] at this

/-- **Soundness for a layer.**  A layer does not contain both measurements and conditioned gates. -/
theorem backLayer_sound {ax az : ℕ → D → Bool} : ∀ (l : List Gate) (_ : ∀ g ∈ l, g.Legal G cd.dec)
    (_ : ∀ g ∈ l, g.InRange N R)
    (_ : (∀ g ∈ l, g.isMeas = false) ∨ (∀ g ∈ l, g.isFix = false))
    {tx tz sx sz : ℕ} {k : ℕ → ℕ → ℕ → ℕ → Bool} (_ : backLayer W l tx tz sx sz k = true),
    ∃ tx' tz' sx' sz', k tx' tz' sx' sz' = true ∧
      ∀ (ρ₀ : ℕ → ZMod 2) (A : Matrix (V → Fin 2) (D → Fin 2) ℂ)
        (o : (i : Fin l.length) → Fin (gateOp cd.dec ρ₀ (l.get i)).nOut)
        (a : (i : Fin l.length) → Fin (gateOp cd.dec ρ₀ (l.get i)).nKr),
        Holds cd W R ax az tx' tz' sx' sz' ρ₀ A →
        Holds cd W R ax az tx tz sx sz (record l (fun i => (o i).val) ρ₀)
          ((List.ofFn fun i => embedOp (gateOp cd.dec ρ₀ (l.get i)).sites
            ((gateOp cd.dec ρ₀ (l.get i)).kraus (o i) (a i))).prod * A)
  | [], _, _, _, tx, tz, sx, sz, k, h => ⟨tx, tz, sx, sz, h, fun ρ₀ A o a H => by
      change Holds cd W R ax az tx tz sx sz ρ₀ (List.prod [] * A)
      rw [List.prod_nil, Matrix.one_mul]
      exact H⟩
  | g :: l, hL, hR, hP, tx, tz, sx, sz, k, h => by
    unfold backLayer at h
    obtain ⟨x1, z1, x2, z2, h1, H1⟩ := backGate_sound (ax := ax) (az := az)
      (hL g List.mem_cons_self) (hR g List.mem_cons_self) h
    obtain ⟨x3, z3, x4, z4, h2, H2⟩ := backLayer_sound (ax := ax) (az := az) l
      (fun g' hg => hL g' (List.mem_cons_of_mem _ hg)) (fun g' hg => hR g' (List.mem_cons_of_mem _ hg))
      (hP.imp (fun h' g' hg => h' g' (List.mem_cons_of_mem _ hg))
        fun h' g' hg => h' g' (List.mem_cons_of_mem _ hg)) h1
    refine ⟨x3, z3, x4, z4, h2, fun ρ₀ A o a H => ?_⟩
    have e1 := H2 ρ₀ A (fun i => o i.succ) (fun i => a i.succ) H
    have e2 := H1 ρ₀ (record l (fun i => (o i.succ).val) ρ₀) (fun x v m hgm r hr => by
      rcases hP with hP | hP
      · rw [record_of_noMeas l _ ρ₀ fun g' hg => hP g' (List.mem_cons_of_mem _ hg)]
      · have := hP g List.mem_cons_self
        rw [hgm] at this
        simp [Gate.isFix] at this) _ (o 0) (a 0) e1
    have e3 : (List.ofFn fun i : Fin (g :: l).length =>
        embedOp (gateOp cd.dec ρ₀ ((g :: l).get i)).sites
          ((gateOp cd.dec ρ₀ ((g :: l).get i)).kraus (o i) (a i))).prod =
        embedOp (gateOp cd.dec ρ₀ g).sites ((gateOp cd.dec ρ₀ g).kraus (o 0) (a 0)) *
          (List.ofFn fun i : Fin l.length => embedOp (gateOp cd.dec ρ₀ (l.get i)).sites
            ((gateOp cd.dec ρ₀ (l.get i)).kraus (o i.succ) (a i.succ))).prod := by
      change (List.ofFn fun i : Fin (l.length + 1) => _).prod = _
      rw [List.ofFn_succ, List.prod_cons]
      rfl
    rw [e3, Matrix.mul_assoc]
    exact e2

/-- **Soundness of the backward pass**, for every trajectory of the adaptive circuit. -/
theorem backProg_sound {Rp : Type} {rep : (ℕ → ZMod 2) → Rp} {ax az : ℕ → D → Bool} :
    ∀ (P : List (List Gate)) (hV : ∀ l ∈ P, LayerValid G cd.dec l)
    (_ : ∀ l ∈ P, ∀ g ∈ l, g.InRange N R)
    (_ : ∀ l ∈ P, (∀ g ∈ l, g.isMeas = false) ∨ (∀ g ∈ l, g.isFix = false))
    {tx tz sx sz : ℕ} {k : ℕ → ℕ → ℕ → ℕ → Bool} (_ : backProg W P tx tz sx sz k = true),
    ∃ tx' tz' sx' sz', k tx' tz' sx' sz' = true ∧
      ∀ (ρ : ℕ → ZMod 2) (A : Matrix (V → Fin 2) (D → Fin 2) ℂ),
        Holds cd W R ax az tx' tz' sx' sz' ρ A →
        ∀ β : (progTree G cd.dec rep P hV ρ).Traj, ∃ ρ' : ℕ → ZMod 2,
          (progTree G cd.dec rep P hV ρ).report β = rep ρ' ∧
          Holds cd W R ax az tx tz sx sz ρ' ((progTree G cd.dec rep P hV ρ).op β * A)
  | [], _, _, _, tx, tz, sx, sz, k, h => ⟨tx, tz, sx, sz, h, fun ρ A H β => ⟨ρ, rfl, by
      change Holds cd W R ax az tx tz sx sz ρ (1 * A)
      rw [Matrix.one_mul]
      exact H⟩⟩
  | l :: P, hV, hR, hP, tx, tz, sx, sz, k, h => by
    unfold backProg at h
    obtain ⟨x1, z1, x2, z2, h1, H1⟩ := backProg_sound (rep := rep) (ax := ax) (az := az) P
      (fun l' hl => hV l' (List.mem_cons_of_mem _ hl)) (fun l' hl => hR l' (List.mem_cons_of_mem _ hl))
      (fun l' hl => hP l' (List.mem_cons_of_mem _ hl)) h
    obtain ⟨x3, z3, x4, z4, h2, H2⟩ := backLayer_sound (ax := ax) (az := az) l
      (hV l List.mem_cons_self).legal (hR l List.mem_cons_self) (hP l List.mem_cons_self) h1
    refine ⟨x3, z3, x4, z4, h2, ?_⟩
    rintro ρ A H ⟨o, a, β⟩
    have e1 := H2 ρ A o a H
    obtain ⟨ρ', e2, e3⟩ := H1 _ _ e1 β
    refine ⟨ρ', e2, ?_⟩
    change Holds cd W R ax az tx tz sx sz ρ' ((progTree G cd.dec rep P _ _).op β *
      (layerOf G cd.dec ρ l _).op o a * A)
    rw [Matrix.mul_assoc]
    exact e3

end Sound

end C3
