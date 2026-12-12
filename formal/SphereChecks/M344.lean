import Lean
import SphereTasks.Part3
import SphereProofs.M344

open Sphere.Tasks

example : M343 → M307 → M344 := @Sphere.Proofs.verifiedM344
#print axioms Sphere.Proofs.verifiedM344
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM344 | throwError "not a theorem Sphere.Proofs.verifiedM344"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M343"
    unless d.isConstOf `Sphere.Tasks.M343 do throwError "wrong parameter M343"
    let .forallE _ d t .default := t | throwError "expected explicit binder M307"
    unless d.isConstOf `Sphere.Tasks.M307 do throwError "wrong parameter M307"
    unless t.isConstOf `Sphere.Tasks.M344 do throwError "wrong final target M344"
