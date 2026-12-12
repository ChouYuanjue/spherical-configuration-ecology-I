import Lean
import SphereTasks.Part1TamCases
import SphereTasks.Part5
import SphereProofs.M190

open Sphere.Tasks

example : M517 → M190 := @Sphere.Proofs.verifiedM190
#print axioms Sphere.Proofs.verifiedM190
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM190 | throwError "not a theorem Sphere.Proofs.verifiedM190"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M517"
    unless d.isConstOf `Sphere.Tasks.M517 do throwError "wrong parameter M517"
    unless t.isConstOf `Sphere.Tasks.M190 do throwError "wrong final target M190"
