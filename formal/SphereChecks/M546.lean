import Lean
import SphereTasks.Part5
import SphereProofs.M546

open Sphere.Tasks

example : M536 → M546 := @Sphere.Proofs.verifiedM546
#print axioms Sphere.Proofs.verifiedM546
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM546 | throwError "not a theorem Sphere.Proofs.verifiedM546"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M536"
    unless d.isConstOf `Sphere.Tasks.M536 do throwError "wrong parameter M536"
    unless t.isConstOf `Sphere.Tasks.M546 do throwError "wrong final target M546"
