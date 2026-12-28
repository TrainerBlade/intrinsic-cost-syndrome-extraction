import C3.New.LowerCertificate

/-!
# Rows of the table of verified circuits

`TableRow` contains everything that a row of the table in the supplementary section "Verified
circuits on fixed connectivity graphs" asserts: the parameters of the code, the number of sites, the
two lower bounds on `T₂` for every exact circuit on the graph with this placement, and an exact
circuit with the listed numbers of layers.  The circuit contains only preparations of `|0⟩` and
`|+⟩`, CNOT gates, projective measurements of Pauli operators on one or two sites and one-qubit
Clifford gates, and it prepares every ancilla qubit in a counted layer before its first two-qubit
operation.  Exactness is `HwCircuit.IsExact`, the equality of the full instrument with outcome
labels, which includes arbitrary inputs entangled with a reference and dependent lists of checks.

`tanner_row` derives a row on the Tanner graph from two kernel evaluations.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-- **A row of the table.**  `N` sites, `k` logical qubits, lower bounds `gen` for arbitrary
two-qubit operations and `two` for operator Schmidt rank at most two, and a circuit with `cnot`
layers with CNOT gates, `T` layers with two-qubit operations and `dep` layers in total. -/
structure TableRow {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (n k N gen two cnot T dep : ℕ) : Prop where
  /-- The checks commute. -/
  commuting : C.Commuting
  /-- The number of data qubits. -/
  data : Fintype.card D = n
  /-- The number of logical qubits. -/
  logical : C.k = k
  /-- The number of sites. -/
  sites : Fintype.card V = N
  /-- The lower bound for arbitrary two-qubit operations. -/
  general : ∀ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C → gen ≤ c.T2
  /-- The lower bound for operator Schmidt rank at most two. -/
  rank_two : ∀ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C →
    (c.AllPrims fun p => p.IsTwoQubit → RankLE 2 p) → two ≤ c.T2
  /-- The circuit. -/
  circuit : ∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C ∧ c.AllPrims ProgramGate ∧
    CountsPreparation c ∧ c.worstLayersWith QOp.IsCNOT = cnot ∧ c.T2 = T ∧ c.depth = dep

/-! ### The Tanner graph -/

section Tanner

variable {D : Type} [Fintype D]

/-- **The Tanner graph of a check list.**  Every check has its own ancilla site, which is adjacent to
the data qubits on which the check acts. -/
def tanner (C : PauliList D) : SimpleGraph (D ⊕ Fin C.r) where
  Adj u v := match u, v with
    | Sum.inl q, Sum.inr j => ∃ b, C.bin j (q, b) ≠ 0
    | Sum.inr j, Sum.inl q => ∃ b, C.bin j (q, b) ≠ 0
    | _, _ => False
  symm := ⟨fun u v h => by rcases u with q | j <;> rcases v with q' | j' <;> exact h⟩
  loopless := ⟨fun u h => by rcases u with q | j <;> exact h⟩

/-- The data qubits of the Tanner graph. -/
def tannerPos (C : PauliList D) : D ↪ D ⊕ Fin C.r := ⟨Sum.inl, Sum.inl_injective⟩

lemma tanner_ancilla (C : PauliList D) : AncillaEdges (tanner C) (tannerPos C) := by
  intro u v h
  rcases u with q | j
  · rcases v with q' | j'
    · exact h.elim
    · exact Or.inr fun q'' h' => by cases h'
  · exact Or.inl fun q'' h' => by cases h'

/-- The data qubits first, then the check qubits. -/
def sumCoding {n : ℕ} (r : ℕ) (cd : Coding D n) : Coding (D ⊕ Fin r) (n + r) where
  enc := Sum.elim cd.enc fun j => n + j
  dec := fun i => if i < n then Sum.inl (cd.dec i) else
    if h : i - n < r then Sum.inr ⟨i - n, h⟩ else Sum.inl (cd.dec 0)
  enc_lt := fun v => by
    rcases v with q | j
    · exact lt_of_lt_of_le (cd.enc_lt q) (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left j.2 n
  dec_enc := fun v => by
    rcases v with q | j
    · simp [cd.enc_lt q, cd.dec_enc]
    · have h : ¬ n + (j : ℕ) < n := by omega
      simp
  enc_dec := fun i hi => by
    by_cases h : i < n
    · rw [if_pos h]
      exact cd.enc_dec i h
    · rw [if_neg h, dif_pos (by omega)]
      change n + (i - n) = i
      omega

omit [Fintype D] in
lemma sumCoding_lt {n : ℕ} (r : ℕ) (cd : Coding D n) {i : ℕ} (h : i < n) :
    (sumCoding r cd).dec i = Sum.inl (cd.dec i) := if_pos h

omit [Fintype D] in
lemma sumCoding_ge {n : ℕ} (r : ℕ) (cd : Coding D n) {i : ℕ} (h : ¬ i < n) (h' : i - n < r) :
    (sumCoding r cd).dec i = Sum.inr ⟨i - n, h'⟩ := (if_neg h).trans (dif_pos h')

end Tanner

/-! ### Evaluation on the Tanner graph -/

/-- `f` holds for all bits of `m` below the last argument. -/
def rowAll (f : ℕ → Bool) (m : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 => cond (bitB m q) (cond (f q) (rowAll f m q) false) (rowAll f m q)

/-- `f` holds for all edges between the data qubits below `n` and the check qubits, numbered from the
last argument on. -/
def tannerAll (n : ℕ) (f : ℕ → ℕ → Bool) : List ℕ → List ℕ → ℕ → Bool
  | x :: xs, z :: zs, a => cond (rowAll (fun q => f q a) (Nat.lor x z) n)
      (tannerAll n f xs zs (Nat.succ a)) false
  | _, _, _ => true

lemma rowAll_sound {f : ℕ → Bool} {m : ℕ} : ∀ {n : ℕ}, rowAll f m n = true →
    ∀ q < n, m.testBit q = true → f q = true
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, q, hq, hm => by
    unfold rowAll at h
    rw [bitB_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h1 | rfl
    · cases h2 : m.testBit n
      · rw [h2, cond_false] at h
        exact rowAll_sound h q h1 hm
      · rw [h2, cond_true, cond_and] at h
        exact rowAll_sound h.2 q h1 hm
    · rw [hm, cond_true, cond_and] at h
      exact h.1

lemma tannerAll_sound {n : ℕ} {f : ℕ → ℕ → Bool} : ∀ {hx hz : List ℕ} {a : ℕ},
    tannerAll n f hx hz a = true → hx.length = hz.length → ∀ j < hx.length, ∀ q < n,
      ((hx.getD j 0).testBit q || (hz.getD j 0).testBit q) = true → f q (a + j) = true
  | [], _, _, _, _, j, hj, _, _, _ => by simp at hj
  | _ :: _, [], _, _, h, _, _, _, _, _ => by simp at h
  | x :: xs, z :: zs, a, h, hl, j, hj, q, hq, hb => by
    unfold tannerAll at h
    rw [cond_and] at h
    cases j with
    | zero =>
      refine rowAll_sound h.1 q hq ?_
      rw [lor_bit]
      exact hb
    | succ j =>
      have h1 := tannerAll_sound h.2 (by simpa using hl) j (by simpa using hj) q hq hb
      rwa [show a + (j + 1) = Nat.succ a + j by omega]

/-- Adjacency in the Tanner graph from the packed table of the rows. -/
def tannerE (n r A i j : ℕ) : Bool :=
  cond (Nat.ble (Nat.succ i) n)
    (cond (Nat.ble n j) (bitB A (Nat.add (Nat.mul r i) (Nat.sub j n))) false)
    (cond (Nat.ble (Nat.succ j) n) (bitB A (Nat.add (Nat.mul r j) (Nat.sub i n))) false)

/-- The test of a circuit on the Tanner graph.  The outcome of check `j` is in register `j`. -/
def tannerRun (n r κ : ℕ) (hx hz gx gz : List ℕ) (P : List (List Gate)) : Bool :=
  force (Nat.lor (pack r n hx 0) (pack r n hz 0)) fun A =>
    runCheck (tannerE n r A) (n + r) n r κ (κ + r) hx hz (List.range r) gx gz P

/-- The test of a lower bound on the Tanner graph. -/
def tannerLow (n r ρ b Y t : ℕ) (hx hz : List ℕ) (L : List (ℕ × ℕ)) : Bool :=
  lowCheck (fun f => tannerAll n f hx hz n) (n + r) n ρ b Y t (joinRows n hx hz) L

section Row

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The numbers of the data qubits are the numbers below `n`. -/
lemma coding_surj {V : Type} {n : ℕ} (cd : Coding V n) : ∀ i < n, ∃ q, cd.enc q = i :=
  fun i hi => ⟨cd.dec i, cd.enc_dec i hi⟩

omit [DecidableEq D] in
lemma coding_card {n : ℕ} (cd : Coding D n) : Fintype.card D = n := by
  have h1 := sum_range_eq cd.enc (fun u v h => by rw [← cd.dec_enc u, h, cd.dec_enc]) cd.enc_lt
    (coding_surj cd) fun _ => 1
  simpa using h1

omit [DecidableEq D] in
/-- The edges of the Tanner graph in terms of the masks. -/
lemma tanner_adj_iff {n r : ℕ} (cd : Coding D n) (kind : Fin r → Bool) (H : Fin r → D → ZMod 2)
    (σ : Fin r → ZMod 2) (hx hz : List ℕ)
    (hX : ∀ j : Fin r, kind j = false → H j = vecOf cd.enc (hx.getD j 0) ∧ hx.getD j 0 ≠ 0 ∧
      hz.getD j 0 = 0)
    (hZ : ∀ j : Fin r, kind j = true → H j = vecOf cd.enc (hz.getD j 0) ∧ hz.getD j 0 ≠ 0 ∧
      hx.getD j 0 = 0) (q : D) (j : Fin r) :
    (tanner (cssCode kind H σ)).Adj (Sum.inl q) (Sum.inr j) ↔
      ((hx.getD j 0).testBit (cd.enc q) || (hz.getD j 0).testBit (cd.enc q)) = true := by
  change (∃ b, (if b = (bif kind j then 1 else 0) then H j q else 0) ≠ 0) ↔ _
  have h1 : (∃ b : Fin 2, (if b = (bif kind j then 1 else 0) then H j q else 0) ≠ 0) ↔ H j q ≠ 0 :=
    ⟨fun ⟨b, hb⟩ => by
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb, fun h => ⟨_, by rw [if_pos rfl]; exact h⟩⟩
  rw [h1]
  cases hk : kind j
  · obtain ⟨h2, -, h3⟩ := hX j hk
    rw [h2, h3]
    unfold vecOf
    cases (hx.getD j 0).testBit (cd.enc q) <;> simp
  · obtain ⟨h2, -, h3⟩ := hZ j hk
    rw [h2, h3]
    unfold vecOf
    cases (hz.getD j 0).testBit (cd.enc q) <;> simp

omit [DecidableEq D] in
/-- The evaluated edges are edges of the Tanner graph. -/
lemma tannerE_sound {n r : ℕ} (cd : Coding D n) (kind : Fin r → Bool) (H : Fin r → D → ZMod 2)
    (σ : Fin r → ZMod 2) (hx hz : List ℕ) (hlx : hx.length = r) (hlz : hz.length = r)
    (hX : ∀ j : Fin r, kind j = false → H j = vecOf cd.enc (hx.getD j 0) ∧ hx.getD j 0 ≠ 0 ∧
      hz.getD j 0 = 0)
    (hZ : ∀ j : Fin r, kind j = true → H j = vecOf cd.enc (hz.getD j 0) ∧ hz.getD j 0 ≠ 0 ∧
      hx.getD j 0 = 0) (i j : ℕ) (hi : i < n + r) (hj : j < n + r)
    (hE : tannerE n r (Nat.lor (pack r n hx 0) (pack r n hz 0)) i j = true) :
    (tanner (cssCode kind H σ)).Adj ((sumCoding r cd).dec i) ((sumCoding r cd).dec j) := by
  have hadj := tanner_adj_iff cd kind H σ hx hz hX hZ
  have hbit : ∀ u i', i' < r → (Nat.lor (pack r n hx 0) (pack r n hz 0)).testBit (r * u + i') =
      (decide (u < n) && ((hx.getD i' 0).testBit u || (hz.getD i' 0).testBit u)) := by
    intro u i' hi'
    rw [lor_bit, testBit_pack hi' hx 0 (by omega), testBit_pack hi' hz 0 (by omega)]
    cases decide (u < n) <;> simp
  unfold tannerE at hE
  by_cases h1 : i < n
  · rw [show Nat.ble (Nat.succ i) n = true from ble_succ.mpr h1, cond_true, cond_and] at hE
    have h2 : n ≤ j := Nat.le_of_ble_eq_true hE.1
    have h3 : j - n < r := by omega
    have h4 := hE.2
    rw [bitB_eq] at h4
    change (Nat.lor _ _).testBit (r * i + (j - n)) = true at h4
    rw [hbit i (j - n) h3, Bool.and_eq_true] at h4
    refine (congrArg₂ (tanner (cssCode kind H σ)).Adj (sumCoding_lt r cd h1)
      (sumCoding_ge r cd (by omega) h3)).mpr ?_
    refine (hadj (cd.dec i) ⟨j - n, h3⟩).mpr ?_
    rw [cd.enc_dec i h1]
    exact h4.2
  · have h1' : Nat.ble (Nat.succ i) n = false := by
      rw [Bool.eq_false_iff]
      exact fun h => h1 (ble_succ.mp h)
    rw [h1', cond_false, cond_and] at hE
    have h2 : j < n := ble_succ.mp hE.1
    have h3 : i - n < r := by omega
    have h4 := hE.2
    rw [bitB_eq] at h4
    change (Nat.lor _ _).testBit (r * j + (i - n)) = true at h4
    rw [hbit j (i - n) h3, Bool.and_eq_true] at h4
    refine (congrArg₂ (tanner (cssCode kind H σ)).Adj (sumCoding_ge r cd h1 h3)
      (sumCoding_lt r cd h2)).mpr ?_
    refine ((hadj (cd.dec j) ⟨i - n, h3⟩).mpr ?_).symm
    rw [cd.enc_dec j h2]
    exact h4.2

omit [DecidableEq D] in
/-- `tannerAll` runs over all edges of the Tanner graph. -/
lemma tannerAll_edges {n r : ℕ} (cd : Coding D n) (kind : Fin r → Bool) (H : Fin r → D → ZMod 2)
    (σ : Fin r → ZMod 2) (hx hz : List ℕ) (hlx : hx.length = r) (hlz : hz.length = r)
    (hX : ∀ j : Fin r, kind j = false → H j = vecOf cd.enc (hx.getD j 0) ∧ hx.getD j 0 ≠ 0 ∧
      hz.getD j 0 = 0)
    (hZ : ∀ j : Fin r, kind j = true → H j = vecOf cd.enc (hz.getD j 0) ∧ hz.getD j 0 ≠ 0 ∧
      hx.getD j 0 = 0) (f : ℕ → ℕ → Bool) (hf : tannerAll n f hx hz n = true) (u v : D ⊕ Fin r)
    (huv : (tanner (cssCode kind H σ)).Adj u v) :
    f ((sumCoding r cd).enc u) ((sumCoding r cd).enc v) = true ∨
      f ((sumCoding r cd).enc v) ((sumCoding r cd).enc u) = true := by
  have hadj := tanner_adj_iff cd kind H σ hx hz hX hZ
  rcases u with q | j
  · rcases v with q' | j'
    · exact huv.elim
    · exact Or.inl (tannerAll_sound hf (by omega) j' (by have := j'.2; omega)
        _ (cd.enc_lt q) ((hadj q j').mp huv))
  · rcases v with q' | j'
    · exact Or.inr (tannerAll_sound hf (by omega) j (by have := j.2; omega)
        _ (cd.enc_lt q') ((hadj q' j).mp huv.symm))
    · exact huv.elim

/-- **The circuit on the Tanner graph from kernel evaluations.**  It is exact for every choice of the signs
of the checks, and every trajectory applies every CNOT gate of the program. -/
theorem tanner_circuit {n r κ : ℕ} (cd : Coding D n) (kind : Fin r → Bool) (H : Fin r → D → ZMod 2)
    (hx hz gx gz : List ℕ) (hlx : hx.length = r) (hlz : hz.length = r)
    (hX : ∀ j : Fin r, kind j = false → H j = vecOf cd.enc (hx.getD j 0) ∧ hx.getD j 0 ≠ 0 ∧
      hz.getD j 0 = 0)
    (hZ : ∀ j : Fin r, kind j = true → H j = vecOf cd.enc (hz.getD j 0) ∧ hz.getD j 0 ≠ 0 ∧
      hx.getD j 0 = 0)
    (hgx : gx.length ≤ κ) (hgz : gz.length ≤ κ) (hn : 0 < n)
    (r12 : rankN n hz + rankN n gx = n) (r34 : rankN n hx + rankN n gz = n)
    {P : List (List Gate)} (hrun : tannerRun n r κ hx hz gx gz P = true) (σ : Fin r → ZMod 2) :
    (cssCode kind H σ).Commuting ∧ ∃ c : HwCircuit (tanner (cssCode kind H σ))
        (tannerPos (cssCode kind H σ)) (Fin r → ZMod 2),
      HwCircuit.IsExact (cssCode kind H σ) c ∧ c.AllPrims ProgramGate ∧ CountsPreparation c ∧
      c.depth = P.length ∧ c.T2 = P.countP (fun l => l.any Gate.isTwo) ∧
      c.worstLayersWith QOp.IsCNOT = P.countP (fun l => l.any Gate.isCx) ∧
      ∀ (β : c.FTraj) (a b : ℕ), (∃ l ∈ P, Gate.cx a b ∈ l) →
        Applies {(sumCoding r cd).dec a, (sumCoding r cd).dec b} c.tree β.2.1 := by
  classical
  have hfin := fun rows => finrank_of_rankN hn cd.enc_lt (coding_surj cd) rows
  exact circuit_of_check (tanner (cssCode kind H σ)) (tannerPos (cssCode kind H σ)) (sumCoding r cd)
    cd.enc_lt (coding_surj cd) (tannerE n r (Nat.lor (pack r n hx 0) (pack r n hz 0)))
      (tannerE_sound cd kind H σ hx hz hlx hlz hX hZ)
    kind H hx hz (List.range r) gx gz hlx hlz List.length_range hX hZ hgx hgz
    ((congrArg₂ (· + ·) (hfin hz) (hfin gx)).trans r12)
    ((congrArg₂ (· + ·) (hfin hx) (hfin gz)).trans r34) P
    (by unfold tannerRun at hrun; rwa [force_eq] at hrun) σ

/-- **A row on the Tanner graph from kernel evaluations.**  The circuit is exact for every choice of
the signs of the checks, and the lower bounds hold for all signs too. -/
theorem tanner_row {n r κ : ℕ} (cd : Coding D n) (kind : Fin r → Bool) (H : Fin r → D → ZMod 2)
    (hx hz gx gz : List ℕ) (hlx : hx.length = r) (hlz : hz.length = r)
    (hX : ∀ j : Fin r, kind j = false → H j = vecOf cd.enc (hx.getD j 0) ∧ hx.getD j 0 ≠ 0 ∧
      hz.getD j 0 = 0)
    (hZ : ∀ j : Fin r, kind j = true → H j = vecOf cd.enc (hz.getD j 0) ∧ hz.getD j 0 ≠ 0 ∧
      hx.getD j 0 = 0)
    (hgx : gx.length ≤ κ) (hgz : gz.length ≤ κ) (hn : 0 < n)
    (r12 : rankN n hz + rankN n gx = n) (r34 : rankN n hx + rankN n gz = n)
    {P : List (List Gate)} (hrun : tannerRun n r κ hx hz gx gz P = true) {ρ : ℕ}
    (hr : rankN (n + n) (joinRows n hx hz) = ρ) {b₀ Y t : ℕ} {L : List (ℕ × ℕ)}
    (hlow : tannerLow n r ρ b₀ Y t hx hz L = true) (σ : Fin r → ZMod 2) :
    TableRow (tanner (cssCode kind H σ)) (tannerPos (cssCode kind H σ)) (cssCode kind H σ)
      n (n - ρ) (n + r) ((t + 4) / 2) (t + 1) (P.countP fun l => l.any Gate.isCx)
      (P.countP fun l => l.any Gate.isTwo) P.length := by
  classical
  set C := cssCode kind H σ with hCdef
  let cd' : Coding (D ⊕ Fin r) (n + r) := sumCoding r cd
  have hlt : ∀ q, cd'.enc (tannerPos C q) < n := cd.enc_lt
  have he : ∀ i < n, ∃ q, cd'.enc (tannerPos C q) = i := coding_surj cd
  obtain ⟨hC, c, h1, h2, h3, h4, h5, h6, -⟩ :=
    tanner_circuit cd kind H hx hz gx gz hlx hlz hX hZ hgx hgz hn r12 r34 hrun σ
  have hbin : ∀ j : Fin C.r, C.bin j =
      vecOf (pairCode n fun q => cd'.enc (tannerPos C q)) ((joinRows n hx hz).getD j 0) :=
    css_bin cd.enc_lt kind H σ hx hz hlx hlz hX hZ
  have hl : (joinRows n hx hz).length = C.r := (joinRows_length n hx hz (by omega)).trans hlx
  have low := fun c' hex => lower_of_check (G := tanner C) (pos := tannerPos C) hn cd' hlt he C hC
    (joinRows n hx hz) hl hbin hr _ (tannerAll_edges cd kind H σ hx hz hlx hlz hX hZ) hlow c' hex
  refine ⟨hC, coding_card cd, (css_k he (coding_card cd) C _ hl hbin hn cd.enc_lt hr).2, coding_card cd',
    fun c' hex => ?_, fun c' hex => (low c' hex).1, c, h1, h2, h3, h6, h5, h4⟩
  have := (low c' hex).2 (tanner_ancilla C)
  omega

end Row

/-! ### Codes given by masks -/

/-- Each check is a product of `X` or a product of `Z`, and not the identity. -/
def okRows : List ℕ → List ℕ → Bool
  | x :: xs, z :: zs => cond (Bool.xor (Nat.beq x 0) (Nat.beq z 0)) (okRows xs zs) false
  | [], [] => true
  | _, _ => false

lemma okRows_sound : ∀ {hx hz : List ℕ}, okRows hx hz = true → hx.length = hz.length ∧
    ∀ j < hx.length, (hx.getD j 0 = 0 ∧ hz.getD j 0 ≠ 0) ∨ (hx.getD j 0 ≠ 0 ∧ hz.getD j 0 = 0)
  | [], [], _ => ⟨rfl, fun j hj => by simp at hj⟩
  | [], _ :: _, h => by simp [okRows] at h
  | _ :: _, [], h => by simp [okRows] at h
  | x :: xs, z :: zs, h => by
    unfold okRows at h
    rw [cond_and] at h
    obtain ⟨h1, h2⟩ := okRows_sound h.2
    refine ⟨by simp [h1], fun j hj => ?_⟩
    cases j with
    | zero =>
      have h3 := h.1
      change (x = 0 ∧ z ≠ 0) ∨ (x ≠ 0 ∧ z = 0)
      cases hx0 : Nat.beq x 0
      · have h5 : x ≠ 0 := Nat.ne_of_beq_eq_false hx0
        cases hz0 : Nat.beq z 0
        · rw [hx0, hz0] at h3; simp at h3
        · exact Or.inr ⟨h5, Nat.eq_of_beq_eq_true hz0⟩
      · have h5 : x = 0 := Nat.eq_of_beq_eq_true hx0
        cases hz0 : Nat.beq z 0
        · exact Or.inl ⟨h5, Nat.ne_of_beq_eq_false hz0⟩
        · rw [hx0, hz0] at h3; simp at h3
    | succ j => exact h2 j (by simpa using hj)

/-- The type of check `j`, `true` for a product of `Z`. -/
def maskKind (hx : List ℕ) (r : ℕ) : Fin r → Bool := fun j => Nat.beq (hx.getD j 0) 0

/-- The support of check `j`. -/
def maskRow (hx hz : List ℕ) (n r : ℕ) : Fin r → Fin n → ZMod 2 :=
  fun j => vecOf Fin.val (hx.getD j 0 ||| hz.getD j 0)

/-- **The code with the given masks**: bit `q` of `hx` or `hz` says whether the check acts on the data
qubit `q`. -/
def maskCode (n r : ℕ) (hx hz : List ℕ) (σ : Fin r → ZMod 2) : PauliList (Fin n) :=
  cssCode (maskKind hx r) (maskRow hx hz n r) σ

/-- A row on the Tanner graph of a code given by masks. -/
theorem mask_row {n r κ : ℕ} [NeZero n] (hx hz gx gz : List ℕ) (hl : hx.length = r)
    (hok : okRows hx hz = true)
    (hg : gx.length ≤ κ ∧ gz.length ≤ κ) {ρ : ℕ}
    (hr : rankN n hz + rankN n gx = n ∧ rankN n hx + rankN n gz = n ∧
      rankN (n + n) (joinRows n hx hz) = ρ)
    {P : List (List Gate)} (hrun : tannerRun n r κ hx hz gx gz P = true) {b₀ Y t : ℕ} {L : List (ℕ × ℕ)}
    (hlow : tannerLow n r ρ b₀ Y t hx hz L = true) (σ : Fin r → ZMod 2) :
    TableRow (tanner (maskCode n r hx hz σ)) (tannerPos (maskCode n r hx hz σ))
      (maskCode n r hx hz σ) n (n - ρ) (n + r) ((t + 4) / 2) (t + 1)
      (P.countP fun l => l.any Gate.isCx) (P.countP fun l => l.any Gate.isTwo) P.length := by
  obtain ⟨h1, h2⟩ := okRows_sound hok
  refine tanner_row (finCoding n) _ _ hx hz gx gz hl (h1.symm.trans hl) (fun j hj => ?_)
    (fun j hj => ?_) hg.1 hg.2 (Nat.pos_of_neZero n) hr.1 hr.2.1 hrun hr.2.2 hlow σ
  · have h3 : hx.getD j 0 ≠ 0 := Nat.ne_of_beq_eq_false hj
    rcases h2 j (by omega) with h4 | h4
    · exact absurd h4.1 h3
    · refine ⟨?_, h4⟩
      unfold maskRow
      rw [h4.2, Nat.or_zero]
      rfl
  · have h3 : hx.getD j 0 = 0 := Nat.eq_of_beq_eq_true hj
    rcases h2 j (by omega) with h4 | h4
    · refine ⟨?_, h4.2, h4.1⟩
      unfold maskRow
      rw [h4.1, Nat.zero_or]
      rfl
    · exact absurd h3 h4.1

end C3
