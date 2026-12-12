import Lean
import SphereTasks.Part1A
import SphereTasks.Part4
import SphereProofs.M462

open Sphere.Tasks

example : M434 → M437 → M440 → M102 → M462 := @Sphere.Proofs.verifiedM462
#print axioms Sphere.Proofs.verifiedM462
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM462 | throwError "not a theorem Sphere.Proofs.verifiedM462"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M434"
    unless d.isConstOf `Sphere.Tasks.M434 do throwError "wrong parameter M434"
    let .forallE _ d t .default := t | throwError "expected explicit binder M437"
    unless d.isConstOf `Sphere.Tasks.M437 do throwError "wrong parameter M437"
    let .forallE _ d t .default := t | throwError "expected explicit binder M440"
    unless d.isConstOf `Sphere.Tasks.M440 do throwError "wrong parameter M440"
    let .forallE _ d t .default := t | throwError "expected explicit binder M102"
    unless d.isConstOf `Sphere.Tasks.M102 do throwError "wrong parameter M102"
    unless t.isConstOf `Sphere.Tasks.M462 do throwError "wrong final target M462"
