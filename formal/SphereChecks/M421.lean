import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part4
import SphereProofs.M421

open Sphere.Tasks

example : M416 → M417 → M418 → M420 → M326 → M333 → M122 → M421 := @Sphere.Proofs.verifiedM421
#print axioms Sphere.Proofs.verifiedM421
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM421 | throwError "not a theorem Sphere.Proofs.verifiedM421"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M416"
    unless d.isConstOf `Sphere.Tasks.M416 do throwError "wrong parameter M416"
    let .forallE _ d t .default := t | throwError "expected explicit binder M417"
    unless d.isConstOf `Sphere.Tasks.M417 do throwError "wrong parameter M417"
    let .forallE _ d t .default := t | throwError "expected explicit binder M418"
    unless d.isConstOf `Sphere.Tasks.M418 do throwError "wrong parameter M418"
    let .forallE _ d t .default := t | throwError "expected explicit binder M420"
    unless d.isConstOf `Sphere.Tasks.M420 do throwError "wrong parameter M420"
    let .forallE _ d t .default := t | throwError "expected explicit binder M326"
    unless d.isConstOf `Sphere.Tasks.M326 do throwError "wrong parameter M326"
    let .forallE _ d t .default := t | throwError "expected explicit binder M333"
    unless d.isConstOf `Sphere.Tasks.M333 do throwError "wrong parameter M333"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    unless t.isConstOf `Sphere.Tasks.M421 do throwError "wrong final target M421"
