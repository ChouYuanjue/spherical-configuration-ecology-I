import Lean
import SphereTasks.Part1B
import SphereTasks.Part8C
import SphereProofs.M854

open Sphere.Tasks

example : M852 → M130 → M854 := @Sphere.Proofs.verifiedM854
#print axioms Sphere.Proofs.verifiedM854
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM854 | throwError "not a theorem Sphere.Proofs.verifiedM854"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M852"
    unless d.isConstOf `Sphere.Tasks.M852 do throwError "wrong parameter M852"
    let .forallE _ d t .default := t | throwError "expected explicit binder M130"
    unless d.isConstOf `Sphere.Tasks.M130 do throwError "wrong parameter M130"
    unless t.isConstOf `Sphere.Tasks.M854 do throwError "wrong final target M854"
