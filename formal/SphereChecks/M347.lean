import Lean
import SphereTasks.Part3
import SphereProofs.M347

open Sphere.Tasks

example : M332 → M334 → M335 → M341 → M342 → M345 → M346 → M347 := @Sphere.Proofs.verifiedM347
#print axioms Sphere.Proofs.verifiedM347
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM347 | throwError "not a theorem Sphere.Proofs.verifiedM347"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M332"
    unless d.isConstOf `Sphere.Tasks.M332 do throwError "wrong parameter M332"
    let .forallE _ d t .default := t | throwError "expected explicit binder M334"
    unless d.isConstOf `Sphere.Tasks.M334 do throwError "wrong parameter M334"
    let .forallE _ d t .default := t | throwError "expected explicit binder M335"
    unless d.isConstOf `Sphere.Tasks.M335 do throwError "wrong parameter M335"
    let .forallE _ d t .default := t | throwError "expected explicit binder M341"
    unless d.isConstOf `Sphere.Tasks.M341 do throwError "wrong parameter M341"
    let .forallE _ d t .default := t | throwError "expected explicit binder M342"
    unless d.isConstOf `Sphere.Tasks.M342 do throwError "wrong parameter M342"
    let .forallE _ d t .default := t | throwError "expected explicit binder M345"
    unless d.isConstOf `Sphere.Tasks.M345 do throwError "wrong parameter M345"
    let .forallE _ d t .default := t | throwError "expected explicit binder M346"
    unless d.isConstOf `Sphere.Tasks.M346 do throwError "wrong parameter M346"
    unless t.isConstOf `Sphere.Tasks.M347 do throwError "wrong final target M347"
