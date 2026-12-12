import Lean
import SphereTasks.Part1A
import SphereTasks.Part4
import SphereProofs.M447

open Sphere.Tasks

example : M445 → M446 → M405 → M102 → M447 := @Sphere.Proofs.verifiedM447
#print axioms Sphere.Proofs.verifiedM447
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM447 | throwError "not a theorem Sphere.Proofs.verifiedM447"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M445"
    unless d.isConstOf `Sphere.Tasks.M445 do throwError "wrong parameter M445"
    let .forallE _ d t .default := t | throwError "expected explicit binder M446"
    unless d.isConstOf `Sphere.Tasks.M446 do throwError "wrong parameter M446"
    let .forallE _ d t .default := t | throwError "expected explicit binder M405"
    unless d.isConstOf `Sphere.Tasks.M405 do throwError "wrong parameter M405"
    let .forallE _ d t .default := t | throwError "expected explicit binder M102"
    unless d.isConstOf `Sphere.Tasks.M102 do throwError "wrong parameter M102"
    unless t.isConstOf `Sphere.Tasks.M447 do throwError "wrong final target M447"
