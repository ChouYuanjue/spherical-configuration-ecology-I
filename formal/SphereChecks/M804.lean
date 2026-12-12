import Lean
import SphereTasks.Part1A
import SphereTasks.Part8AB
import SphereProofs.M804

open Sphere.Tasks

example : M101 → M804 := @Sphere.Proofs.verifiedM804
#print axioms Sphere.Proofs.verifiedM804
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM804 | throwError "not a theorem Sphere.Proofs.verifiedM804"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    unless t.isConstOf `Sphere.Tasks.M804 do throwError "wrong final target M804"
