import Lean
import SphereTasks.Part2
import SphereTasks.Part4
import SphereProofs.M442

open Sphere.Tasks

example : M441 → M434 → M202 → M201 → M442 := @Sphere.Proofs.verifiedM442
#print axioms Sphere.Proofs.verifiedM442
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM442 | throwError "not a theorem Sphere.Proofs.verifiedM442"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M441"
    unless d.isConstOf `Sphere.Tasks.M441 do throwError "wrong parameter M441"
    let .forallE _ d t .default := t | throwError "expected explicit binder M434"
    unless d.isConstOf `Sphere.Tasks.M434 do throwError "wrong parameter M434"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    unless t.isConstOf `Sphere.Tasks.M442 do throwError "wrong final target M442"
