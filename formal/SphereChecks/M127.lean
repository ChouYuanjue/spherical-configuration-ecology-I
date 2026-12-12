import Lean
import SphereTasks.Part1B
import SphereProofs.M127

open Sphere.Tasks

example : M126 → M127 := @Sphere.Proofs.verifiedM127
#print axioms Sphere.Proofs.verifiedM127
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM127 | throwError "not a theorem Sphere.Proofs.verifiedM127"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M126"
    unless d.isConstOf `Sphere.Tasks.M126 do throwError "wrong parameter M126"
    unless t.isConstOf `Sphere.Tasks.M127 do throwError "wrong final target M127"
