import Lean
import SphereTasks.Part1B
import SphereTasks.Part4
import SphereProofs.M402

open Sphere.Tasks

example : M401 → M126 → M402 := @Sphere.Proofs.verifiedM402
#print axioms Sphere.Proofs.verifiedM402
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM402 | throwError "not a theorem Sphere.Proofs.verifiedM402"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M401"
    unless d.isConstOf `Sphere.Tasks.M401 do throwError "wrong parameter M401"
    let .forallE _ d t .default := t | throwError "expected explicit binder M126"
    unless d.isConstOf `Sphere.Tasks.M126 do throwError "wrong parameter M126"
    unless t.isConstOf `Sphere.Tasks.M402 do throwError "wrong final target M402"
