import Lean
import SphereTasks.Part3
import SphereProofs.M318

open Sphere.Tasks

example : M315 → M316 → M317 → M318 := @Sphere.Proofs.verifiedM318
#print axioms Sphere.Proofs.verifiedM318
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM318 | throwError "not a theorem Sphere.Proofs.verifiedM318"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M315"
    unless d.isConstOf `Sphere.Tasks.M315 do throwError "wrong parameter M315"
    let .forallE _ d t .default := t | throwError "expected explicit binder M316"
    unless d.isConstOf `Sphere.Tasks.M316 do throwError "wrong parameter M316"
    let .forallE _ d t .default := t | throwError "expected explicit binder M317"
    unless d.isConstOf `Sphere.Tasks.M317 do throwError "wrong parameter M317"
    unless t.isConstOf `Sphere.Tasks.M318 do throwError "wrong final target M318"
