import Lean
import SphereTasks.Part1B
import SphereTasks.Part4
import SphereProofs.M453

open Sphere.Tasks

example : M125 → M453 := @Sphere.Proofs.verifiedM453
#print axioms Sphere.Proofs.verifiedM453
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM453 | throwError "not a theorem Sphere.Proofs.verifiedM453"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    unless t.isConstOf `Sphere.Tasks.M453 do throwError "wrong final target M453"
