import Lean
import SphereTasks.Part3
import SphereProofs.M324

open Sphere.Tasks

example : M321 → M302 → M320 → M324 := @Sphere.Proofs.verifiedM324
#print axioms Sphere.Proofs.verifiedM324
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM324 | throwError "not a theorem Sphere.Proofs.verifiedM324"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M321"
    unless d.isConstOf `Sphere.Tasks.M321 do throwError "wrong parameter M321"
    let .forallE _ d t .default := t | throwError "expected explicit binder M302"
    unless d.isConstOf `Sphere.Tasks.M302 do throwError "wrong parameter M302"
    let .forallE _ d t .default := t | throwError "expected explicit binder M320"
    unless d.isConstOf `Sphere.Tasks.M320 do throwError "wrong parameter M320"
    unless t.isConstOf `Sphere.Tasks.M324 do throwError "wrong final target M324"
