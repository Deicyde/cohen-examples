/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
import CohenExamples

/-!
# Axiom audit

Checks that every declaration of the `CohenExamples` library depends on no axiom other than
`propext`, `Classical.choice` and `Quot.sound`. This rules out `sorry`, `admit`, `native_decide`
and new axioms. Run it after `lake build` with

```
lake env lean scripts/AxiomAudit.lean
```

It fails with an error that names each offending declaration.
-/

open Lean Elab Command

/-- The axioms that the examples may use. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Checks the axioms of every declaration in a module of the `CohenExamples` library. -/
elab "#audit_axioms" : command => do
  let env ← getEnv
  let modules := env.header.moduleNames
  let owned := env.constants.map₁.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | some idx => if (`CohenExamples).isPrefixOf modules[idx.toNat]! then acc.push name else acc
    | none => acc
  let mut bad : Array MessageData := #[]
  for name in owned do
    for ax in ← liftCoreM (collectAxioms name) do
      unless allowedAxioms.contains ax do
        bad := bad.push m!"{name} uses {ax}"
  if owned.isEmpty then
    throwError "no declaration of the CohenExamples library was found"
  unless bad.isEmpty do
    let lines := MessageData.joinSep bad.toList Format.line
    throwError m!"{bad.size} disallowed axiom uses:{indentD lines}"
  logInfo m!"{owned.size} declarations of CohenExamples use only {allowedAxioms}"

#audit_axioms
