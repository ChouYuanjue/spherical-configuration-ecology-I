import Lean
import SphereTasks.Part1B
import SphereProofs.M137

open Sphere.Tasks

example : M136 → M137 := @Sphere.Proofs.verifiedM137
#print axioms Sphere.Proofs.verifiedM137
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM137 | throwError "not a theorem Sphere.Proofs.verifiedM137"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M136"
    unless d.isConstOf `Sphere.Tasks.M136 do throwError "wrong parameter M136"
    unless t.isConstOf `Sphere.Tasks.M137 do throwError "wrong final target M137"
