import Lean
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M718

open Sphere.Tasks

example : M717 → M401 → M718 := @Sphere.Proofs.verifiedM718
#print axioms Sphere.Proofs.verifiedM718
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM718 | throwError "not a theorem Sphere.Proofs.verifiedM718"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M717"
    unless d.isConstOf `Sphere.Tasks.M717 do throwError "wrong parameter M717"
    let .forallE _ d t .default := t | throwError "expected explicit binder M401"
    unless d.isConstOf `Sphere.Tasks.M401 do throwError "wrong parameter M401"
    unless t.isConstOf `Sphere.Tasks.M718 do throwError "wrong final target M718"
