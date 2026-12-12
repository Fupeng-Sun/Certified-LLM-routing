import CertifiedEnsembles

/-!
# Audit of the formalization

Run with `lake env lean Audit.lean` after `lake build`. The command below visits every
declaration of the project (including private helpers and auxiliary definitions that Lean
generates) and collects the axioms on which it depends. It reports an error if any declaration
depends on an axiom other than the three standard axioms of Lean and Mathlib (`propext`,
`Classical.choice`, `Quot.sound`). In particular, it reports every declaration that still
depends on `sorryAx`, the axiom behind `sorry`.

Results that the paper cites from the literature are not axioms here: they enter the
formalization as explicit hypotheses of the theorems that use them (`EBSInequality` for
Lemma A.1 and `EmpBernsteinIID` for Lemma B.2), so they appear in the statements and are not
assumed globally.
-/

open Lean Elab Command

/-- Whether `n` is a declaration of this project, possibly private. -/
def isProjectDecl (n : Name) : Bool :=
  let n' := (privateToUserName? n).getD n
  (`CertifiedEnsembles).isPrefixOf n'

elab "#audit_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut bad : Array MessageData := #[]
  for (n, _) in env.constants.map₁.toList do
    if isProjectDecl n then
      count := count + 1
      let axs ← liftCoreM <| Lean.collectAxioms n
      let extra := axs.filter (fun a => !allowed.contains a)
      if !extra.isEmpty then
        bad := bad.push m!"{n}: {extra.toList}"
  if bad.isEmpty then
    logInfo m!"{count} declarations checked: every one depends only on propext, \
      Classical.choice and Quot.sound."
  else
    logError m!"{bad.size} of {count} declarations depend on further axioms:\n\
      {MessageData.joinSep bad.toList "\n"}"

#audit_axioms
