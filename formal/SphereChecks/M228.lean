import Lean
import SphereTasks.Part2
import SphereProofs.M228

open Sphere.Tasks

example : M205 → M228 := @Sphere.Proofs.verifiedM228
#print axioms Sphere.Proofs.verifiedM228
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM228 | throwError "not a theorem Sphere.Proofs.verifiedM228"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M205"
    unless d.isConstOf `Sphere.Tasks.M205 do throwError "wrong parameter M205"
    unless t.isConstOf `Sphere.Tasks.M228 do throwError "wrong final target M228"
