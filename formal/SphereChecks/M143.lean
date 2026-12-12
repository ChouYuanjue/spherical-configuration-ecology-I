import Lean
import SphereTasks.Part1B
import SphereProofs.M143

open Sphere.Tasks

example : M142 → M143 := @Sphere.Proofs.verifiedM143
#print axioms Sphere.Proofs.verifiedM143
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM143 | throwError "not a theorem Sphere.Proofs.verifiedM143"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M142"
    unless d.isConstOf `Sphere.Tasks.M142 do throwError "wrong parameter M142"
    unless t.isConstOf `Sphere.Tasks.M143 do throwError "wrong final target M143"
