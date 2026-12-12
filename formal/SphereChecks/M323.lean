import Lean
import SphereTasks.Part1A
import SphereTasks.Part3
import SphereProofs.M323

open Sphere.Tasks

example : M322 → M101 → M301 → M323 := @Sphere.Proofs.verifiedM323
#print axioms Sphere.Proofs.verifiedM323
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM323 | throwError "not a theorem Sphere.Proofs.verifiedM323"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M322"
    unless d.isConstOf `Sphere.Tasks.M322 do throwError "wrong parameter M322"
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    let .forallE _ d t .default := t | throwError "expected explicit binder M301"
    unless d.isConstOf `Sphere.Tasks.M301 do throwError "wrong parameter M301"
    unless t.isConstOf `Sphere.Tasks.M323 do throwError "wrong final target M323"
