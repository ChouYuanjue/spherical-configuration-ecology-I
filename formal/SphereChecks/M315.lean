import Lean
import SphereTasks.Part3
import SphereProofs.M315

open Sphere.Tasks

example : M311 → M313 → M314 → M303 → M320 → M315 := @Sphere.Proofs.verifiedM315
#print axioms Sphere.Proofs.verifiedM315
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM315 | throwError "not a theorem Sphere.Proofs.verifiedM315"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M311"
    unless d.isConstOf `Sphere.Tasks.M311 do throwError "wrong parameter M311"
    let .forallE _ d t .default := t | throwError "expected explicit binder M313"
    unless d.isConstOf `Sphere.Tasks.M313 do throwError "wrong parameter M313"
    let .forallE _ d t .default := t | throwError "expected explicit binder M314"
    unless d.isConstOf `Sphere.Tasks.M314 do throwError "wrong parameter M314"
    let .forallE _ d t .default := t | throwError "expected explicit binder M303"
    unless d.isConstOf `Sphere.Tasks.M303 do throwError "wrong parameter M303"
    let .forallE _ d t .default := t | throwError "expected explicit binder M320"
    unless d.isConstOf `Sphere.Tasks.M320 do throwError "wrong parameter M320"
    unless t.isConstOf `Sphere.Tasks.M315 do throwError "wrong final target M315"
