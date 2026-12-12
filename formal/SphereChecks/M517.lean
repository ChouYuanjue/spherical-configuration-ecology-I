import Lean
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereProofs.M517

open Sphere.Tasks

example : M101 → M517 := @Sphere.Proofs.verifiedM517
#print axioms Sphere.Proofs.verifiedM517
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM517 | throwError "not a theorem Sphere.Proofs.verifiedM517"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    unless t.isConstOf `Sphere.Tasks.M517 do throwError "wrong final target M517"
