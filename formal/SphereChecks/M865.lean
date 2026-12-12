import Lean
import SphereTasks.Part1B
import SphereTasks.Part8C
import SphereProofs.M865

open Sphere.Tasks

example : M129 → M865 := @Sphere.Proofs.verifiedM865
#print axioms Sphere.Proofs.verifiedM865
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM865 | throwError "not a theorem Sphere.Proofs.verifiedM865"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M129"
    unless d.isConstOf `Sphere.Tasks.M129 do throwError "wrong parameter M129"
    unless t.isConstOf `Sphere.Tasks.M865 do throwError "wrong final target M865"
