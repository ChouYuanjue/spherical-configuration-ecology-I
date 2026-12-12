import Lean
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M720

open Sphere.Tasks

example : M415 → M720 := @Sphere.Proofs.verifiedM720
#print axioms Sphere.Proofs.verifiedM720
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM720 | throwError "not a theorem Sphere.Proofs.verifiedM720"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M415"
    unless d.isConstOf `Sphere.Tasks.M415 do throwError "wrong parameter M415"
    unless t.isConstOf `Sphere.Tasks.M720 do throwError "wrong final target M720"
