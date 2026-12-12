import Lean
import SphereTasks.Part5
import SphereProofs.M511

open Sphere.Tasks

example : M508 → M510 → M511 := @Sphere.Proofs.verifiedM511
#print axioms Sphere.Proofs.verifiedM511
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM511 | throwError "not a theorem Sphere.Proofs.verifiedM511"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M508"
    unless d.isConstOf `Sphere.Tasks.M508 do throwError "wrong parameter M508"
    let .forallE _ d t .default := t | throwError "expected explicit binder M510"
    unless d.isConstOf `Sphere.Tasks.M510 do throwError "wrong parameter M510"
    unless t.isConstOf `Sphere.Tasks.M511 do throwError "wrong final target M511"
