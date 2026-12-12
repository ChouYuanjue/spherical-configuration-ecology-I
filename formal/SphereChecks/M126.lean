import Lean
import SphereTasks.Part1B
import SphereProofs.M126

open Sphere.Tasks

example : M125 → M126 := @Sphere.Proofs.verifiedM126
#print axioms Sphere.Proofs.verifiedM126
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM126 | throwError "not a theorem Sphere.Proofs.verifiedM126"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    unless t.isConstOf `Sphere.Tasks.M126 do throwError "wrong final target M126"
