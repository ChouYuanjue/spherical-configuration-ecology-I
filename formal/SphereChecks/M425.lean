import Lean
import SphereTasks.Part1B
import SphereTasks.Part4
import SphereProofs.M425

open Sphere.Tasks

example : M420 → M421 → M422 → M416 → M122 → M425 := @Sphere.Proofs.verifiedM425
#print axioms Sphere.Proofs.verifiedM425
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM425 | throwError "not a theorem Sphere.Proofs.verifiedM425"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M420"
    unless d.isConstOf `Sphere.Tasks.M420 do throwError "wrong parameter M420"
    let .forallE _ d t .default := t | throwError "expected explicit binder M421"
    unless d.isConstOf `Sphere.Tasks.M421 do throwError "wrong parameter M421"
    let .forallE _ d t .default := t | throwError "expected explicit binder M422"
    unless d.isConstOf `Sphere.Tasks.M422 do throwError "wrong parameter M422"
    let .forallE _ d t .default := t | throwError "expected explicit binder M416"
    unless d.isConstOf `Sphere.Tasks.M416 do throwError "wrong parameter M416"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    unless t.isConstOf `Sphere.Tasks.M425 do throwError "wrong final target M425"
