import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part8AB
import SphereProofs.M828

open Sphere.Tasks

example : M827 → M351 → M122 → M828 := @Sphere.Proofs.verifiedM828
#print axioms Sphere.Proofs.verifiedM828
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM828 | throwError "not a theorem Sphere.Proofs.verifiedM828"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M827"
    unless d.isConstOf `Sphere.Tasks.M827 do throwError "wrong parameter M827"
    let .forallE _ d t .default := t | throwError "expected explicit binder M351"
    unless d.isConstOf `Sphere.Tasks.M351 do throwError "wrong parameter M351"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    unless t.isConstOf `Sphere.Tasks.M828 do throwError "wrong final target M828"
