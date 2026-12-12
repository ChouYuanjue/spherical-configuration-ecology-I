import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part5
import SphereProofs.M579

open Sphere.Tasks

example : M122 → M351 → M578 → M579 := @Sphere.Proofs.verifiedM579
#print axioms Sphere.Proofs.verifiedM579
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM579 | throwError "not a theorem Sphere.Proofs.verifiedM579"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    let .forallE _ d t .default := t | throwError "expected explicit binder M351"
    unless d.isConstOf `Sphere.Tasks.M351 do throwError "wrong parameter M351"
    let .forallE _ d t .default := t | throwError "expected explicit binder M578"
    unless d.isConstOf `Sphere.Tasks.M578 do throwError "wrong parameter M578"
    unless t.isConstOf `Sphere.Tasks.M579 do throwError "wrong final target M579"
