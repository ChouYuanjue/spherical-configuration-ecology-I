import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4
import SphereProofs.M411

open Sphere.Tasks

example : M410 → M126 → M202 → M201 → M411 := @Sphere.Proofs.verifiedM411
#print axioms Sphere.Proofs.verifiedM411
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM411 | throwError "not a theorem Sphere.Proofs.verifiedM411"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M410"
    unless d.isConstOf `Sphere.Tasks.M410 do throwError "wrong parameter M410"
    let .forallE _ d t .default := t | throwError "expected explicit binder M126"
    unless d.isConstOf `Sphere.Tasks.M126 do throwError "wrong parameter M126"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    unless t.isConstOf `Sphere.Tasks.M411 do throwError "wrong final target M411"
