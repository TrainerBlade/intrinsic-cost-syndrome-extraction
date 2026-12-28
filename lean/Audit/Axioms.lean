import Mathlib
import IntrinsicCost
import Audit.Parameters
import Audit.NonVacuity

/-!
# Axiom report

The build of this file fails when a theorem below depends on anything except `propext`,
`Classical.choice` and `Quot.sound`.  The last command walks through every declaration of the
project and everything it uses, down to Lean core, without the axiom lists stored in the compiled
files.
-/

section Theorems

/-- info: 'IntrinsicCost.finite_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.finite_lower_bound

/-- info: 'IntrinsicCost.finite_lower_bound_ceil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.finite_lower_bound_ceil

/-- info: 'IntrinsicCost.asymptotic_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.asymptotic_lower_bound

/-- info: 'IntrinsicCost.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.lower_bound

/-- info: 'IntrinsicCost.grid_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.grid_extraction

/-- info: 'IntrinsicCutCost.theorem_7_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCutCost.theorem_7_2

/-- info: 'IntrinsicCost.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.upper_bound

/-- info: 'IntrinsicCost.theorem_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.theorem_25

/-- info: 'IntrinsicCost.theorem_25_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.theorem_25_explicit

/-- info: 'IntrinsicCost.theorem_25_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.theorem_25_family

/-- info: 'IntrinsicCost.theorem_25_isTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.theorem_25_isTheta

/-- info: 'IntrinsicCost.theorem_25_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.theorem_25_product

/-- info: 'IntrinsicCost.theorem_25_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.theorem_25_power

/-- info: 'IntrinsicCost.theorem_25_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.theorem_25_generators

/-- info: 'IntrinsicCost.theorem_25_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.theorem_25_counted

/-- info: 'IntrinsicCost.upper_bound_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.upper_bound_counted

/-- info: 'IntrinsicCost.theorem_25_fidelity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.theorem_25_fidelity

/-- info: 'IntrinsicCost.lower_bound_fidelity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.lower_bound_fidelity

/-- info: 'IntrinsicCost.fidelity_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.fidelity_of_exact

/-- info: 'IntrinsicCost.quadratic_sites_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.quadratic_sites_necessary

/-- info: 'IntrinsicCost.quadratic_sites_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.quadratic_sites_sufficient

/-- info: 'IntrinsicCost.exact_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.exact_transfer

/-- info: 'IntrinsicCost.Audit.trace_proj_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.Audit.trace_proj_zero

/-- info: 'IntrinsicCost.Audit.distance_eq_symplectic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.Audit.distance_eq_symplectic

/-- info: 'IntrinsicCost.Audit.distance_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.Audit.distance_le_card

/-- info: 'IntrinsicCost.Audit.code422_theorem_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.Audit.code422_theorem_25

/-- info: 'IntrinsicCost.Audit.distance_hypothesis_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IntrinsicCost.Audit.distance_hypothesis_needed

end Theorems

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let kenv := env.toKernelEnv
  let roots : List Name := [`IntrinsicCost, `Audit, `Definitions]
  let mut stack : Array Name := #[]
  let mut modules : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    if roots.contains env.header.moduleNames[i]!.getRoot then
      modules := modules + 1
      for c in env.header.moduleData[i]!.constNames do
        if (kenv.find? c).any (·.isUnsafe) then throwError "unsafe declaration {c}"
        stack := stack.push c
  let own := stack.size
  let mut seen : NameHashSet := {}
  let mut axioms : Array Name := #[]
  let mut theorems : Nat := 0
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := kenv.find? c | throwError "unknown constant {c}"
    stack := stack ++ info.type.getUsedConstants
    match info with
    | .axiomInfo _ => axioms := axioms.push c
    | .defnInfo v => stack := stack ++ v.value.getUsedConstants
    | .thmInfo v => theorems := theorems + 1; stack := stack ++ v.value.getUsedConstants
    | .opaqueInfo v => stack := stack ++ v.value.getUsedConstants
    | .inductInfo v => stack := stack ++ v.ctors.toArray
    | _ => pure ()
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := axioms.filter fun a => !allowed.contains a
  unless bad.isEmpty do throwError "unexpected axioms: {bad}"
  logInfo m!"{own} declarations in {modules} project modules; {seen.size} declarations reached, {theorems} of them theorems with their proofs; axioms used: {axioms.qsort Name.lt}"
