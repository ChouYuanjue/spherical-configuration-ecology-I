import Lean
import SphereTasks.Part1A
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereProofs.M310

open Sphere.Tasks

example : M309 → M129 → M130 → M101 → M310 := @Sphere.Proofs.verifiedM310
#print axioms Sphere.Proofs.verifiedM310
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM310 | throwError "not a theorem Sphere.Proofs.verifiedM310"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M309"
    unless d.isConstOf `Sphere.Tasks.M309 do throwError "wrong parameter M309"
    let .forallE _ d t .default := t | throwError "expected explicit binder M129"
    unless d.isConstOf `Sphere.Tasks.M129 do throwError "wrong parameter M129"
    let .forallE _ d t .default := t | throwError "expected explicit binder M130"
    unless d.isConstOf `Sphere.Tasks.M130 do throwError "wrong parameter M130"
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    unless t.isConstOf `Sphere.Tasks.M310 do throwError "wrong final target M310"
