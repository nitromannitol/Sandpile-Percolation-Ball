import SandpilePercolationBall
import SandpileBallAudit.Ball.Solution
import SandpileBallAudit.Zd.Solution

/-!
# Axiom report

Prints the axioms of Theorem 1.1 (`SandpileBall.sandpile_limit_ball`), Theorem 1.2
(`SandpileBall.sandpileZdWholeStatement`) and its form along subsequences
(`SandpileBall.sandpileZdStatement`), and the comparator solutions
(`SandpileBallAudit.Ball.sandpile_limit_ball`, `SandpileBallAudit.Zd.sandpile_zd` and
`SandpileBallAudit.Zd.sandpile_zd_whole`), and fails
unless they are among `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean SandpileBallAudit/Axioms.lean`.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SandpileBall.sandpile_limit_ball, ``SandpileBallAudit.Ball.sandpile_limit_ball,
      ``SandpileBall.sandpileZdStatement, ``SandpileBallAudit.Zd.sandpile_zd,
      ``SandpileBall.sandpileZdWholeStatement, ``SandpileBallAudit.Zd.sandpile_zd_whole] do
    let axioms ← collectAxioms name
    logInfo m!"{name} depends on axioms: {axioms.toList}"
    let bad := axioms.toList.filter (fun a => !allowed.contains a)
    unless bad.isEmpty do
      throwError m!"{name} depends on disallowed axioms: {bad}"
