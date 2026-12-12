import Lean
import SphereTasks.Part3
import SphereProofs.M342

open Sphere.Tasks

example : M336 → M337 → M338 → M339 → M340 → M342 := @Sphere.Proofs.verifiedM342
#print axioms Sphere.Proofs.verifiedM342
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM342 | throwError "not a theorem Sphere.Proofs.verifiedM342"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M336"
    unless d.isConstOf `Sphere.Tasks.M336 do throwError "wrong parameter M336"
    let .forallE _ d t .default := t | throwError "expected explicit binder M337"
    unless d.isConstOf `Sphere.Tasks.M337 do throwError "wrong parameter M337"
    let .forallE _ d t .default := t | throwError "expected explicit binder M338"
    unless d.isConstOf `Sphere.Tasks.M338 do throwError "wrong parameter M338"
    let .forallE _ d t .default := t | throwError "expected explicit binder M339"
    unless d.isConstOf `Sphere.Tasks.M339 do throwError "wrong parameter M339"
    let .forallE _ d t .default := t | throwError "expected explicit binder M340"
    unless d.isConstOf `Sphere.Tasks.M340 do throwError "wrong parameter M340"
    unless t.isConstOf `Sphere.Tasks.M342 do throwError "wrong final target M342"
