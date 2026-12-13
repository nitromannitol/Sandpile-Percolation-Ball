import SandpilePercolationBall

/-!
Prints the axioms used by the headline theorem and fails unless they are among
`propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean scripts/CheckAxioms.lean`.
-/

open Lean Elab Command in
run_cmd do
  let name := ``SandpileBall.sandpile_limit_ball
  let axioms ← collectAxioms name
  logInfo m!"{name} depends on axioms: {axioms.toList}"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := axioms.toList.filter (fun a => !allowed.contains a)
  unless bad.isEmpty do
    throwError m!"{name} depends on disallowed axioms: {bad}"
