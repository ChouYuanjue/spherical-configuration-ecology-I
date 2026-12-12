import Lean
import SphereTasks.Part5
import SphereProofs.M547

open Sphere.Tasks

example : M535 → M547 := @Sphere.Proofs.verifiedM547
#print axioms Sphere.Proofs.verifiedM547
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM547 | throwError "not a theorem Sphere.Proofs.verifiedM547"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M535"
    unless d.isConstOf `Sphere.Tasks.M535 do throwError "wrong parameter M535"
    unless t.isConstOf `Sphere.Tasks.M547 do throwError "wrong final target M547"
