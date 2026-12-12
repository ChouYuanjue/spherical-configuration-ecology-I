import Lean
import SphereTasks.Part3
import SphereProofs.M333

open Sphere.Tasks

example : M326 → M327 → M328 → M330 → M331 → M332 → M333 := @Sphere.Proofs.verifiedM333
#print axioms Sphere.Proofs.verifiedM333
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM333 | throwError "not a theorem Sphere.Proofs.verifiedM333"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M326"
    unless d.isConstOf `Sphere.Tasks.M326 do throwError "wrong parameter M326"
    let .forallE _ d t .default := t | throwError "expected explicit binder M327"
    unless d.isConstOf `Sphere.Tasks.M327 do throwError "wrong parameter M327"
    let .forallE _ d t .default := t | throwError "expected explicit binder M328"
    unless d.isConstOf `Sphere.Tasks.M328 do throwError "wrong parameter M328"
    let .forallE _ d t .default := t | throwError "expected explicit binder M330"
    unless d.isConstOf `Sphere.Tasks.M330 do throwError "wrong parameter M330"
    let .forallE _ d t .default := t | throwError "expected explicit binder M331"
    unless d.isConstOf `Sphere.Tasks.M331 do throwError "wrong parameter M331"
    let .forallE _ d t .default := t | throwError "expected explicit binder M332"
    unless d.isConstOf `Sphere.Tasks.M332 do throwError "wrong parameter M332"
    unless t.isConstOf `Sphere.Tasks.M333 do throwError "wrong final target M333"
