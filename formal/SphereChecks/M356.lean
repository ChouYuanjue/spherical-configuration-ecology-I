import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereProofs.M356

open Sphere.Tasks

example : M350 → M351 → M352 → M354 → M355 → M122 → M356 := @Sphere.Proofs.verifiedM356
#print axioms Sphere.Proofs.verifiedM356
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM356 | throwError "not a theorem Sphere.Proofs.verifiedM356"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M350"
    unless d.isConstOf `Sphere.Tasks.M350 do throwError "wrong parameter M350"
    let .forallE _ d t .default := t | throwError "expected explicit binder M351"
    unless d.isConstOf `Sphere.Tasks.M351 do throwError "wrong parameter M351"
    let .forallE _ d t .default := t | throwError "expected explicit binder M352"
    unless d.isConstOf `Sphere.Tasks.M352 do throwError "wrong parameter M352"
    let .forallE _ d t .default := t | throwError "expected explicit binder M354"
    unless d.isConstOf `Sphere.Tasks.M354 do throwError "wrong parameter M354"
    let .forallE _ d t .default := t | throwError "expected explicit binder M355"
    unless d.isConstOf `Sphere.Tasks.M355 do throwError "wrong parameter M355"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    unless t.isConstOf `Sphere.Tasks.M356 do throwError "wrong final target M356"
