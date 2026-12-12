import Lean
import SphereTasks.Part8AB
import SphereProofs.M822

open Sphere.Tasks

example : M821 → M822 := @Sphere.Proofs.verifiedM822
#print axioms Sphere.Proofs.verifiedM822
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM822 | throwError "not a theorem Sphere.Proofs.verifiedM822"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M821"
    unless d.isConstOf `Sphere.Tasks.M821 do throwError "wrong parameter M821"
    unless t.isConstOf `Sphere.Tasks.M822 do throwError "wrong final target M822"
