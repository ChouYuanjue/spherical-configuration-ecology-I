import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereProofs.M325

open Sphere.Tasks

example : M320 → M322 → M323 → M324 → M146 → M310 → M325 := @Sphere.Proofs.verifiedM325
#print axioms Sphere.Proofs.verifiedM325
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM325 | throwError "not a theorem Sphere.Proofs.verifiedM325"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M320"
    unless d.isConstOf `Sphere.Tasks.M320 do throwError "wrong parameter M320"
    let .forallE _ d t .default := t | throwError "expected explicit binder M322"
    unless d.isConstOf `Sphere.Tasks.M322 do throwError "wrong parameter M322"
    let .forallE _ d t .default := t | throwError "expected explicit binder M323"
    unless d.isConstOf `Sphere.Tasks.M323 do throwError "wrong parameter M323"
    let .forallE _ d t .default := t | throwError "expected explicit binder M324"
    unless d.isConstOf `Sphere.Tasks.M324 do throwError "wrong parameter M324"
    let .forallE _ d t .default := t | throwError "expected explicit binder M146"
    unless d.isConstOf `Sphere.Tasks.M146 do throwError "wrong parameter M146"
    let .forallE _ d t .default := t | throwError "expected explicit binder M310"
    unless d.isConstOf `Sphere.Tasks.M310 do throwError "wrong parameter M310"
    unless t.isConstOf `Sphere.Tasks.M325 do throwError "wrong final target M325"
