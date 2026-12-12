import Lean
import SphereTasks.Part1B
import SphereProofs.M130

open Sphere.Tasks

example : M129 → M130 := @Sphere.Proofs.verifiedM130
#print axioms Sphere.Proofs.verifiedM130
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM130 | throwError "not a theorem Sphere.Proofs.verifiedM130"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M129"
    unless d.isConstOf `Sphere.Tasks.M129 do throwError "wrong parameter M129"
    unless t.isConstOf `Sphere.Tasks.M130 do throwError "wrong final target M130"
