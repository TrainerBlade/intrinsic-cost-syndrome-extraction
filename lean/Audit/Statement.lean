import Mathlib
import IntrinsicCost

/-!
# The definitions behind the statement of Theorem 25

A proof assistant checks proofs, not the meaning of definitions.  The commands below list, module by
module and in reading order, every definition of this project and of the Formalpedia modules on
which the *statement* of a theorem depends, directly or through other definitions.  Whoever wants to
know what the theorem says has to read these definitions, Mathlib aside, and nothing else.
Structure fields and the auxiliary declarations of the compiler are not listed separately.  The
build fails when a list changes.
-/

namespace IntrinsicCost.Audit

open Lean Elab Command

/-- The definitions of this project on which the statement of the theorem `thm` depends. -/
def statementDefs (thm : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let own (c : Name) : Bool := match env.getModuleIdxFor? c with
    | some i => [`IntrinsicCost, `Definitions].contains env.header.moduleNames[i.toNat]!.getRoot
    | none => true
  let some info := env.find? thm | throwError "unknown theorem {thm}"
  let mut stack := info.type.getUsedConstants.filter own
  let mut seen : NameSet := {}
  let mut found : Array Name := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | throwError "unknown constant {c}"
    stack := stack ++ info.type.getUsedConstants.filter own
    match info with
    | .defnInfo v => stack := stack ++ v.value.getUsedConstants.filter own; found := found.push c
    | .opaqueInfo v => stack := stack ++ v.value.getUsedConstants.filter own; found := found.push c
    | .inductInfo v => stack := stack ++ v.ctors.toArray; found := found.push c
    | .axiomInfo _ => throwError "the statement depends on the axiom {c}"
    | _ => pure ()
  return found.filter fun c =>
    !(c.isInternalDetail || isAuxRecursor env c || env.isProjectionFn c ||
      c.getPrefix.isInternalDetail || isAuxRecursor env c.getPrefix)

/-- Print the definitions in `defs`, one line for each module. -/
def report (defs : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut rows : Array (Nat × Nat × Name) := #[]
  for c in defs do
    let some i := env.getModuleIdxFor? c | throwError "no module for {c}"
    let line := ((← findDeclarationRanges? c).map (·.range.pos.line)).getD 0
    rows := rows.push (i.toNat, line, c)
  let sorted := rows.qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.1 < y.2.1)
  let mut out := ""
  let mut last := env.header.moduleNames.size
  for (i, _, c) in sorted do
    if i != last then
      out := out ++ s!"\n{(env.header.moduleNames[i]!.componentsRev.head!)}:"
      last := i
    let short := c.replacePrefix `IntrinsicCutCost .anonymous
    out := out ++ s!" {short.replacePrefix `IntrinsicCost .anonymous}"
  logInfo m!"{defs.size} definitions{out}"

/-- info: 44 definitions
Def_IntrinsicCutCost_Quantum: restrictCfg embedOp pauli1
Def_IntrinsicCutCost_Stabilizer: BinVec symp bsupp pauliOp PauliList PauliList.Commuting
  PauliList.space PauliList.check PauliList.proj PauliList.Indep PauliList.k PauliList.IsLogical
  PauliList.distance PauliList.WeightLE PauliList.IncidenceLE
Def_IntrinsicCutCost_Circuit: QOp GLayer GLayer.Out GLayer.KIdx GLayer.op GTree GTree.Traj
  GTree.instFintypeTraj GTree.op GTree.report GTree.layers HwLocal Anc fullCfg HwCircuit
  HwCircuit.FTraj HwCircuit.K HwCircuit.report HwCircuit.IsExact HwCircuit.depth
Def_IntrinsicCutCost_Clifford: gridGraph
Generators: stabGroup SameGroup
Theorem25: exactDepths Dmin HasBoundedGenerators -/
#guard_msgs (whitespace := lax) in
run_cmd report (← statementDefs `IntrinsicCost.theorem_25)

/-! Additional definitions behind the version with counted ancilla preparation. -/

/-- info: 6 definitions
Def_IntrinsicCutCost_Circuit: QOp.IsTwoQubit
CountedPreparation: IsPreparation PreparedFirst CountsPreparation exactDepthsPrep DminPrep -/
#guard_msgs (whitespace := lax) in
run_cmd do
  let main ← statementDefs `IntrinsicCost.theorem_25
  report ((← statementDefs `IntrinsicCost.theorem_25_counted).filter (!main.contains ·))

/-! Additional definitions behind the version for a fixed fidelity. -/

/-- info: 7 definitions
Def_IntrinsicCutCost_Quantum: hsqrt fidelity vecOp
Def_IntrinsicCutCost_Approx: approxOut idealOut
Fidelity: fidelityDepths DminFid -/
#guard_msgs (whitespace := lax) in
run_cmd do
  let main ← statementDefs `IntrinsicCost.theorem_25
  report ((← statementDefs `IntrinsicCost.theorem_25_fidelity).filter (!main.contains ·))

/-! Additional definitions behind Theorem 26. -/

/-- info: 8 definitions
Def_IntrinsicCutCost_Circuit: QOp.KrausProp QOp.IsPauliMeas QOp.IsCliffordUnitary QOp.ket0
Tree: BasicGate Elementary
Exact: IsBasic
GridCompiler: gridConst -/
#guard_msgs (whitespace := lax) in
run_cmd do
  let main ← statementDefs `IntrinsicCost.theorem_25
  report ((← statementDefs `IntrinsicCost.grid_extraction).filter (!main.contains ·))

end IntrinsicCost.Audit
