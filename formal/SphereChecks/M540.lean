import Lean
import SphereTasks.Part5
import SphereProofs.M540

open Sphere.Tasks

example : M536 → M538 → M540 := @Sphere.Proofs.verifiedM540
#print axioms Sphere.Proofs.verifiedM540
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM540 | throwError "not a theorem Sphere.Proofs.verifiedM540"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M536"
    unless d.isConstOf `Sphere.Tasks.M536 do throwError "wrong parameter M536"
    let .forallE _ d t .default := t | throwError "expected explicit binder M538"
    unless d.isConstOf `Sphere.Tasks.M538 do throwError "wrong parameter M538"
    unless t.isConstOf `Sphere.Tasks.M540 do throwError "wrong final target M540"
