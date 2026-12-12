import Lean
import SphereTasks.Part2
import SphereTasks.Part4
import SphereProofs.M434

open Sphere.Tasks

example : M433 → M407 → M201 → M434 := @Sphere.Proofs.verifiedM434
#print axioms Sphere.Proofs.verifiedM434
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM434 | throwError "not a theorem Sphere.Proofs.verifiedM434"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M433"
    unless d.isConstOf `Sphere.Tasks.M433 do throwError "wrong parameter M433"
    let .forallE _ d t .default := t | throwError "expected explicit binder M407"
    unless d.isConstOf `Sphere.Tasks.M407 do throwError "wrong parameter M407"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    unless t.isConstOf `Sphere.Tasks.M434 do throwError "wrong final target M434"
