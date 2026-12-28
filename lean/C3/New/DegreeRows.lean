import C3.New.DegreeOptimal
import C3.New.RowSurface3
import C3.New.RowSurface5
import C3.New.RowSteane7
import C3.New.RowColor19
import C3.New.RowColor37
import C3.New.RowLp40
import C3.New.RowHgp45
import C3.New.RowHgp58

/-!
# The codes whose number of CNOT layers equals the maximum degree

For the two surface codes, the lifted product code, the two hypergraph product codes on their Tanner graphs,
the Steane code and the two color codes, the archived circuit has as many layers of CNOT gates as the maximum
degree of the Tanner graph of the given checks.  This number is the minimum among the circuits that apply a
CNOT gate on every edge of that Tanner graph (`DegreeOptimal`).  The degrees are `4, 4, 6, 6, 6, 4, 6, 8`.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-- The minimum for the rotated surface code of distance three. -/
theorem surface3_degree (σ : Fin 8 → ZMod 2) :
    DegreeOptimal (maskCode 9 8 Surface3.hx Surface3.hz σ) 4 :=
  degree_optimal_of (n := 9) (r := 8) (finCoding 9) (maskKind Surface3.hx 8) (maskRow Surface3.hx Surface3.hz 9 8)
    Surface3.hx Surface3.hz Surface3.gx Surface3.gz rfl (by decide +kernel) (fun _ => rfl) (fun _ _ => rfl) (by decide +kernel)
    ⟨Surface3.ranks.1, Surface3.ranks.2.1⟩ Surface3.run (by decide +kernel) Surface3.counts.1
    (Or.inl ⟨4, by norm_num, by decide +kernel⟩) σ

/-- The minimum for the rotated surface code of distance five. -/
theorem surface5_degree (σ : Fin 24 → ZMod 2) :
    DegreeOptimal (maskCode 25 24 Surface5.hx Surface5.hz σ) 4 :=
  degree_optimal_of (n := 25) (r := 24) (finCoding 25) (maskKind Surface5.hx 24) (maskRow Surface5.hx Surface5.hz 25 24)
    Surface5.hx Surface5.hz Surface5.gx Surface5.gz rfl (by decide +kernel) (fun _ => rfl) (fun _ _ => rfl) (by decide +kernel)
    ⟨Surface5.ranks.1, Surface5.ranks.2.1⟩ Surface5.run (by decide +kernel) Surface5.counts.1
    (Or.inl ⟨6, by norm_num, by decide +kernel⟩) σ

/-- The minimum for the Steane code. -/
theorem steane_degree (σ : Fin 6 → ZMod 2) :
    DegreeOptimal (maskCode 7 6 Steane7.hx Steane7.hz σ) 6 :=
  degree_optimal_of (n := 7) (r := 6) (finCoding 7) (maskKind Steane7.hx 6) (maskRow Steane7.hx Steane7.hz 7 6)
    Steane7.hx Steane7.hz Steane7.gx Steane7.gz rfl (by decide +kernel) (fun _ => rfl) (fun _ _ => rfl) (by decide +kernel)
    ⟨Steane7.ranks.1, Steane7.ranks.2.1⟩ Steane7.run (by decide +kernel) Steane7.counts.1
    (Or.inl ⟨6, by norm_num, by decide +kernel⟩) σ

/-- The minimum for the color code with 19 data qubits. -/
theorem color19_degree (σ : Fin 18 → ZMod 2) :
    DegreeOptimal (maskCode 19 18 Color19.hx Color19.hz σ) 6 :=
  degree_optimal_of (n := 19) (r := 18) (finCoding 19) (maskKind Color19.hx 18) (maskRow Color19.hx Color19.hz 19 18)
    Color19.hx Color19.hz Color19.gx Color19.gz rfl (by decide +kernel) (fun _ => rfl) (fun _ _ => rfl) (by decide +kernel)
    ⟨Color19.ranks.1, Color19.ranks.2.1⟩ Color19.run (by decide +kernel) Color19.counts.1
    (Or.inl ⟨2, by norm_num, by decide +kernel⟩) σ

/-- The minimum for the color code with 37 data qubits. -/
theorem color37_degree (σ : Fin 36 → ZMod 2) :
    DegreeOptimal (maskCode 37 36 Color37.hx Color37.hz σ) 6 :=
  degree_optimal_of (n := 37) (r := 36) (finCoding 37) (maskKind Color37.hx 36) (maskRow Color37.hx Color37.hz 37 36)
    Color37.hx Color37.hz Color37.gx Color37.gz rfl (by decide +kernel) (fun _ => rfl) (fun _ _ => rfl) (by decide +kernel)
    ⟨Color37.ranks.1, Color37.ranks.2.1⟩ Color37.run (by decide +kernel) Color37.counts.1
    (Or.inl ⟨2, by norm_num, by decide +kernel⟩) σ

/-- The minimum for the lifted product code. -/
theorem lp40_degree (σ : Fin 40 → ZMod 2) : DegreeOptimal (lpCode σ) 4 :=
  degree_optimal_of (n := 40) (r := 40) lpCoding lpKind lpRow
    Lp40.hx Lp40.hz Lp40.gx Lp40.gz rfl (by decide +kernel) Lp40.checks.1 Lp40.checks.2 (by decide +kernel)
    ⟨Lp40.ranks.1, Lp40.ranks.2.1⟩ Lp40.run (by decide +kernel) Lp40.counts.1
    (Or.inl ⟨0, by norm_num, by decide +kernel⟩) σ

/-- The minimum for the hypergraph product code with 45 data qubits. -/
theorem hgp45_degree (σ : Fin (3 * 6 + 6 * 3) → ZMod 2) : DegreeOptimal (hgpS 6 σ) 6 :=
  degree_optimal_of (n := 45) (r := 3 * 6 + 6 * 3) (hgpCoding 6) (hgpKind 6) (hgpRow 6)
    Hgp45.hx Hgp45.hz Hgp45.gx Hgp45.gz rfl (by decide +kernel) Hgp45.checks.1 Hgp45.checks.2 (by decide +kernel)
    ⟨Hgp45.ranks.1, Hgp45.ranks.2.1⟩ Hgp45.run (by decide +kernel) Hgp45.counts.1
    (Or.inl ⟨36, by norm_num, by decide +kernel⟩) σ

/-- The minimum for the hypergraph product code with 58 data qubits. -/
theorem hgp58_degree (σ : Fin (3 * 7 + 7 * 3) → ZMod 2) : DegreeOptimal (hgpS 7 σ) 8 :=
  degree_optimal_of (n := 58) (r := 3 * 7 + 7 * 3) (hgpCoding 7) (hgpKind 7) (hgpRow 7)
    Hgp58.hx Hgp58.hz Hgp58.gx Hgp58.gz rfl (by decide +kernel) Hgp58.checks.1 Hgp58.checks.2 (by decide +kernel)
    ⟨Hgp58.ranks.1, Hgp58.ranks.2.1⟩ Hgp58.run (by decide +kernel) Hgp58.counts.1
    (Or.inl ⟨49, by norm_num, by decide +kernel⟩) σ

end C3
