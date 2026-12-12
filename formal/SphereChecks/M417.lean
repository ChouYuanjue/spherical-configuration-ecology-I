import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part4
import SphereProofs.M417

open Sphere.Tasks

example : M304 → M121 → M417 := @Sphere.Proofs.verifiedM417
#print axioms Sphere.Proofs.verifiedM417
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM417 | throwError "not a theorem Sphere.Proofs.verifiedM417"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M304"
    unless d.isConstOf `Sphere.Tasks.M304 do throwError "wrong parameter M304"
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    unless t.isConstOf `Sphere.Tasks.M417 do throwError "wrong final target M417"
