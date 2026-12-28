import C3.New.TableCodes
import C3.New.Theorem18
import C3.New.HgpParameters

/-!
# Rows on the grids with attached qubits

The numbering of the sites is the one of the archived circuits: the data qubits, the check qubits of
the `X` checks and of the `Z` checks, which are all attached, and then the routing qubits row by row.
The lower bounds are Theorem 18.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-- The routing qubit, as `m x + y` with `m = ℓ + 3`, to which the attached qubit with number `i` is
joined. -/
def spot (ℓ i : ℕ) : ℕ :=
  cond (Nat.ble (Nat.succ i) (ℓ * ℓ)) (i / ℓ * (ℓ + 3) + i % ℓ)
    (cond (Nat.ble (Nat.succ i) (ℓ * ℓ + 9))
      ((ℓ + (i - ℓ * ℓ) / 3) * (ℓ + 3) + (ℓ + (i - ℓ * ℓ) % 3))
      (cond (Nat.ble (Nat.succ i) (ℓ * ℓ + 9 + 3 * ℓ))
        ((ℓ + (i - (ℓ * ℓ + 9)) / ℓ) * (ℓ + 3) + (i - (ℓ * ℓ + 9)) % ℓ)
        ((i - (ℓ * ℓ + 9 + 3 * ℓ)) / 3 * (ℓ + 3) + (ℓ + (i - (ℓ * ℓ + 9 + 3 * ℓ)) % 3))))

/-- The number of a site. -/
def gridEnc (ℓ : ℕ) (v : GridSite (ℓ + 3)) : ℕ :=
  bif v.2 then
    cond (Nat.ble (Nat.succ v.1.1) ℓ)
      (cond (Nat.ble (Nat.succ v.1.2) ℓ) (v.1.1 * ℓ + v.1.2)
        (ℓ * ℓ + 9 + 3 * ℓ + (3 * v.1.1 + (v.1.2 - ℓ))))
      (cond (Nat.ble (Nat.succ v.1.2) ℓ) (ℓ * ℓ + 9 + ((v.1.1 - ℓ) * ℓ + v.1.2))
        (ℓ * ℓ + (3 * (v.1.1 - ℓ) + (v.1.2 - ℓ))))
  else (ℓ + 3) * (ℓ + 3) + ((ℓ + 3) * v.1.1 + v.1.2)

/-- The site with a given number. -/
def gridDec (ℓ i : ℕ) : GridSite (ℓ + 3) :=
  cond (Nat.ble (Nat.succ i) ((ℓ + 3) * (ℓ + 3)))
    ((Fin.ofNat (ℓ + 3) (spot ℓ i / (ℓ + 3)), Fin.ofNat (ℓ + 3) (spot ℓ i % (ℓ + 3))), true)
    ((Fin.ofNat (ℓ + 3) ((i - (ℓ + 3) * (ℓ + 3)) / (ℓ + 3)),
      Fin.ofNat (ℓ + 3) ((i - (ℓ + 3) * (ℓ + 3)) % (ℓ + 3))), false)

/-- Neighboring routing qubits. -/
def near (m a b : ℕ) : Bool :=
  cond (Nat.beq b (Nat.add a m)) true (cond (Nat.beq a (Nat.add b m)) true
    (cond (Nat.beq b (Nat.succ a)) (Nat.ble 1 (Nat.mod b m))
      (cond (Nat.beq a (Nat.succ b)) (Nat.ble 1 (Nat.mod a m)) false)))

/-- Adjacency of two numbers. -/
def gridE (ℓ i j : ℕ) : Bool :=
  force (Nat.mul (ℓ + 3) (ℓ + 3)) fun M =>
  cond (Nat.ble (Nat.succ i) M)
    (cond (Nat.ble (Nat.succ j) M) false (Nat.beq (spot ℓ i) (Nat.sub j M)))
    (cond (Nat.ble (Nat.succ j) M) (Nat.beq (spot ℓ j) (Nat.sub i M))
      (near (ℓ + 3) (Nat.sub i M) (Nat.sub j M)))

/-- Adjacency in the grid with attached qubits is decidable. -/
instance attachedDecidable (m : ℕ) : DecidableRel (attachedGrid m).Adj := fun u v =>
  decidable_of_iff ((u.2 = false ∧ v.2 = false ∧
    ((u.1.2 = v.1.2 ∧ ((u.1.1 : ℕ) + 1 = v.1.1 ∨ (v.1.1 : ℕ) + 1 = u.1.1)) ∨
      (u.1.1 = v.1.1 ∧ ((u.1.2 : ℕ) + 1 = v.1.2 ∨ (v.1.2 : ℕ) + 1 = u.1.2)))) ∨
    (u.1 = v.1 ∧ u.2 ≠ v.2))
    (or_congr_left (and_congr_right fun _ => and_congr_right fun _ =>
      (IntrinsicCost.Audit.gridGraph_adj_iff u.1 v.1).symm))

/-- The numbering of the sites for `ℓ = 6`. -/
def gridCoding6 : Coding (GridSite 9) 162 where
  enc := gridEnc 6
  dec := gridDec 6
  enc_lt := by decide +kernel
  dec_enc := by decide +kernel
  enc_dec := by
    have h : ∀ i : Fin 162, gridEnc 6 (gridDec 6 i) = i := by decide +kernel
    exact fun i hi => h ⟨i, hi⟩

/-- The numbering of the sites for `ℓ = 7`. -/
def gridCoding7 : Coding (GridSite 10) 200 where
  enc := gridEnc 7
  dec := gridDec 7
  enc_lt := by decide +kernel
  dec_enc := by decide +kernel
  enc_dec := by
    have h : ∀ i : Fin 200, gridEnc 7 (gridDec 7 i) = i := by decide +kernel
    exact fun i hi => h ⟨i, hi⟩

lemma gridE6 (i j : ℕ) (hi : i < 162) (hj : j < 162) (h : gridE 6 i j = true) :
    (attachedGrid 9).Adj (gridCoding6.dec i) (gridCoding6.dec j) := by
  have h' : ∀ i j : Fin 162, gridE 6 i j = true → (attachedGrid 9).Adj (gridDec 6 i) (gridDec 6 j) := by
    decide +kernel
  exact h' ⟨i, hi⟩ ⟨j, hj⟩ h

lemma gridE7 (i j : ℕ) (hi : i < 200) (hj : j < 200) (h : gridE 7 i j = true) :
    (attachedGrid 10).Adj (gridCoding7.dec i) (gridCoding7.dec j) := by
  have h' : ∀ i j : Fin 200, gridE 7 i j = true → (attachedGrid 10).Adj (gridDec 7 i) (gridDec 7 j) := by
    decide +kernel
  exact h' ⟨i, hi⟩ ⟨j, hj⟩ h

/-- **A row on a grid with attached qubits.**  The lower bounds come from Theorem 18. -/
theorem grid_row (ℓ : ℕ) (hℓ : ℓ = 6 ∨ ℓ = 7) {N n R κ : ℕ} (cd : Coding (GridSite (ℓ + 3)) N)
    (hn : 0 < n) (hlt : ∀ q, cd.enc (hgpPos ℓ q) < n) (he : ∀ i < n, ∃ q, cd.enc (hgpPos ℓ q) = i)
    (hE : ∀ i j, i < N → j < N → gridE ℓ i j = true →
      (attachedGrid (ℓ + 3)).Adj (cd.dec i) (cd.dec j))
    (hx hz regs gx gz : List ℕ) (hl : hx.length = 3 * ℓ + ℓ * 3) (hlr : regs.length = 3 * ℓ + ℓ * 3)
    (hok : okRows hx hz = true) (hkind : ∀ j, hgpKind ℓ j = Nat.beq (hx.getD j 0) 0)
    (hH : ∀ j q, hgpRow ℓ j q = vecOf (fun q => cd.enc (hgpPos ℓ q)) (hx.getD j 0 ||| hz.getD j 0) q)
    (hg : gx.length ≤ κ ∧ gz.length ≤ κ)
    (hr : rankN n hz + rankN n gx = n ∧ rankN n hx + rankN n gz = n)
    {P : List (List Gate)}
    (hrun : runCheck (gridE ℓ) N n R κ (κ + (3 * ℓ + ℓ * 3)) hx hz regs gx gz P = true)
    (hI : (hgp ℓ).Indep) (hd : Fintype.card (HD ℓ) = n) {k : ℕ} (hk : (hgp ℓ).k = k)
    (σ : Fin (3 * ℓ + ℓ * 3) → ZMod 2) :
    TableRow (attachedGrid (ℓ + 3)) (hgpPos ℓ) (hgpS ℓ σ) n k N 7 11
      (P.countP fun l => l.any Gate.isCx) (P.countP fun l => l.any Gate.isTwo) P.length := by
  classical
  have hfin := fun rows => finrank_of_rankN hn hlt he rows
  obtain ⟨h1, h2⟩ := okRows_sound hok
  obtain ⟨hC, c, e1, e2, e3, e4, e5, e6, -⟩ := circuit_of_check (attachedGrid (ℓ + 3)) (hgpPos ℓ) cd hlt
    he (gridE ℓ) hE (hgpKind ℓ) (hgpRow ℓ) hx hz regs gx gz hl (h1.symm.trans hl) hlr
    (fun j hj => by
      rw [hkind] at hj
      have h3 : hx.getD j 0 ≠ 0 := Nat.ne_of_beq_eq_false hj
      rcases h2 j (by omega) with h4 | h4
      · exact absurd h4.1 h3
      · refine ⟨funext fun q => ?_, h4⟩
        rw [hH, h4.2, Nat.or_zero])
    (fun j hj => by
      rw [hkind] at hj
      have h3 : hx.getD j 0 = 0 := Nat.eq_of_beq_eq_true hj
      rcases h2 j (by omega) with h4 | h4
      · refine ⟨funext fun q => ?_, h4.2, h4.1⟩
        rw [hH, h4.1, Nat.zero_or]
      · exact absurd h3 h4.1)
    hg.1 hg.2 ((congrArg₂ (· + ·) (hfin hz) (hfin gx)).trans hr.1)
    ((congrArg₂ (· + ·) (hfin hx) (hfin gz)).trans hr.2) P hrun σ
  have low := fun c' hex => theorem_18 ℓ hℓ (hgpS ℓ σ) hC hI rfl c' hex
  exact ⟨hC, hd, hk, coding_card cd, fun c' hex => (low c' hex).2.2.1, fun c' hex => (low c' hex).1,
    c, e1, e2, e3, e6, e5, e4⟩

end C3
