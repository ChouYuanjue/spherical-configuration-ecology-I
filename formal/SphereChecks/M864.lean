import Lean
import SphereTasks.Part8C
import SphereProofs.M864

open Sphere.Tasks

example : M862 → M863 → M855 → M854 → M864 := @Sphere.Proofs.verifiedM864
#print axioms Sphere.Proofs.verifiedM864
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM864 | throwError "not a theorem Sphere.Proofs.verifiedM864"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M862"
    unless d.isConstOf `Sphere.Tasks.M862 do throwError "wrong parameter M862"
    let .forallE _ d t .default := t | throwError "expected explicit binder M863"
    unless d.isConstOf `Sphere.Tasks.M863 do throwError "wrong parameter M863"
    let .forallE _ d t .default := t | throwError "expected explicit binder M855"
    unless d.isConstOf `Sphere.Tasks.M855 do throwError "wrong parameter M855"
    let .forallE _ d t .default := t | throwError "expected explicit binder M854"
    unless d.isConstOf `Sphere.Tasks.M854 do throwError "wrong parameter M854"
    unless t.isConstOf `Sphere.Tasks.M864 do throwError "wrong final target M864"
