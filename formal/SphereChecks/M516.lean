import Lean
import SphereTasks.Part5
import SphereProofs.M516

open Sphere.Tasks

example : M515 → M516 := @Sphere.Proofs.verifiedM516
#print axioms Sphere.Proofs.verifiedM516
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM516 | throwError "not a theorem Sphere.Proofs.verifiedM516"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M515"
    unless d.isConstOf `Sphere.Tasks.M515 do throwError "wrong parameter M515"
    unless t.isConstOf `Sphere.Tasks.M516 do throwError "wrong final target M516"
