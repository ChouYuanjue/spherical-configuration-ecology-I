import Lean
import SphereTasks.Part1B
import SphereProofs.M122

open Sphere.Tasks

example : M121 → M122 := @Sphere.Proofs.verifiedM122
#print axioms Sphere.Proofs.verifiedM122
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM122 | throwError "not a theorem Sphere.Proofs.verifiedM122"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    unless t.isConstOf `Sphere.Tasks.M122 do throwError "wrong final target M122"
