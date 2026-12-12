import Lean
import SphereTasks.Part5
import SphereProofs.M522

open Sphere.Tasks

example : M518 → M520 → M521 → M522 := @Sphere.Proofs.verifiedM522
#print axioms Sphere.Proofs.verifiedM522
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM522 | throwError "not a theorem Sphere.Proofs.verifiedM522"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M518"
    unless d.isConstOf `Sphere.Tasks.M518 do throwError "wrong parameter M518"
    let .forallE _ d t .default := t | throwError "expected explicit binder M520"
    unless d.isConstOf `Sphere.Tasks.M520 do throwError "wrong parameter M520"
    let .forallE _ d t .default := t | throwError "expected explicit binder M521"
    unless d.isConstOf `Sphere.Tasks.M521 do throwError "wrong parameter M521"
    unless t.isConstOf `Sphere.Tasks.M522 do throwError "wrong final target M522"
