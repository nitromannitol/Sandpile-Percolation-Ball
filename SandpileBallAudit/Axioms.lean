import SandpilePercolationBall
import SandpileBallAudit.Ball.Solution

/-!
# Axiom report

Prints the axioms of Theorem 1.1, `SandpileBall.sandpile_limit_ball`, and of its comparator
solution, `SandpileBallAudit.Ball.sandpile_limit_ball`, and fails unless they are among
`propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean SandpileBallAudit/Axioms.lean`.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SandpileBall.sandpile_limit_ball, ``SandpileBallAudit.Ball.sandpile_limit_ball] do
    let axioms ← collectAxioms name
    logInfo m!"{name} depends on axioms: {axioms.toList}"
    let bad := axioms.toList.filter (fun a => !allowed.contains a)
    unless bad.isEmpty do
      throwError m!"{name} depends on disallowed axioms: {bad}"
