import Lean
import SphereTasks.Part5
import SphereProofs.M512

open Sphere.Tasks

example : M508 → M511 → M512 := @Sphere.Proofs.verifiedM512
#print axioms Sphere.Proofs.verifiedM512
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM512 | throwError "not a theorem Sphere.Proofs.verifiedM512"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M508"
    unless d.isConstOf `Sphere.Tasks.M508 do throwError "wrong parameter M508"
    let .forallE _ d t .default := t | throwError "expected explicit binder M511"
    unless d.isConstOf `Sphere.Tasks.M511 do throwError "wrong parameter M511"
    unless t.isConstOf `Sphere.Tasks.M512 do throwError "wrong final target M512"
