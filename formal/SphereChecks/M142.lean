import Lean
import SphereTasks.Part1B
import SphereProofs.M142

open Sphere.Tasks

example : M141 → M142 := @Sphere.Proofs.verifiedM142
#print axioms Sphere.Proofs.verifiedM142
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM142 | throwError "not a theorem Sphere.Proofs.verifiedM142"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M141"
    unless d.isConstOf `Sphere.Tasks.M141 do throwError "wrong parameter M141"
    unless t.isConstOf `Sphere.Tasks.M142 do throwError "wrong final target M142"
