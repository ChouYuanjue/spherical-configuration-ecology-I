import Lean
import SphereTasks.Part4
import SphereProofs.M424

open Sphere.Tasks

example : M416 → M423 → M424 := @Sphere.Proofs.verifiedM424
#print axioms Sphere.Proofs.verifiedM424
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM424 | throwError "not a theorem Sphere.Proofs.verifiedM424"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M416"
    unless d.isConstOf `Sphere.Tasks.M416 do throwError "wrong parameter M416"
    let .forallE _ d t .default := t | throwError "expected explicit binder M423"
    unless d.isConstOf `Sphere.Tasks.M423 do throwError "wrong parameter M423"
    unless t.isConstOf `Sphere.Tasks.M424 do throwError "wrong final target M424"
