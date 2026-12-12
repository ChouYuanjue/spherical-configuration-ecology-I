import Lean
import SphereTasks.Part1B
import SphereTasks.Part4
import SphereTasks.Part8AB
import SphereProofs.M814

open Sphere.Tasks

example : M811 → M812 → M813 → M403 → M121 → M122 → M814 := @Sphere.Proofs.verifiedM814
#print axioms Sphere.Proofs.verifiedM814
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM814 | throwError "not a theorem Sphere.Proofs.verifiedM814"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M811"
    unless d.isConstOf `Sphere.Tasks.M811 do throwError "wrong parameter M811"
    let .forallE _ d t .default := t | throwError "expected explicit binder M812"
    unless d.isConstOf `Sphere.Tasks.M812 do throwError "wrong parameter M812"
    let .forallE _ d t .default := t | throwError "expected explicit binder M813"
    unless d.isConstOf `Sphere.Tasks.M813 do throwError "wrong parameter M813"
    let .forallE _ d t .default := t | throwError "expected explicit binder M403"
    unless d.isConstOf `Sphere.Tasks.M403 do throwError "wrong parameter M403"
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    unless t.isConstOf `Sphere.Tasks.M814 do throwError "wrong final target M814"
