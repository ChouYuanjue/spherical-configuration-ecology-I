import Lean
import SphereTasks.Part7
import SphereProofs.M736

open Sphere.Tasks

example : M735 → M736 := @Sphere.Proofs.verifiedM736
#print axioms Sphere.Proofs.verifiedM736
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM736 | throwError "not a theorem Sphere.Proofs.verifiedM736"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M735"
    unless d.isConstOf `Sphere.Tasks.M735 do throwError "wrong parameter M735"
    unless t.isConstOf `Sphere.Tasks.M736 do throwError "wrong final target M736"
