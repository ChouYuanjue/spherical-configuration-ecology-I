import Lean
import SphereTasks.Part5
import SphereProofs.M530

open Sphere.Tasks

example : M526 → M529 → M523 → M530 := @Sphere.Proofs.verifiedM530
#print axioms Sphere.Proofs.verifiedM530
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM530 | throwError "not a theorem Sphere.Proofs.verifiedM530"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M526"
    unless d.isConstOf `Sphere.Tasks.M526 do throwError "wrong parameter M526"
    let .forallE _ d t .default := t | throwError "expected explicit binder M529"
    unless d.isConstOf `Sphere.Tasks.M529 do throwError "wrong parameter M529"
    let .forallE _ d t .default := t | throwError "expected explicit binder M523"
    unless d.isConstOf `Sphere.Tasks.M523 do throwError "wrong parameter M523"
    unless t.isConstOf `Sphere.Tasks.M530 do throwError "wrong final target M530"
