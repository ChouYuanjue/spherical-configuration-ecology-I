import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereProofs.M322

open Sphere.Tasks

example : M309 → M310 → M320 → M129 → M322 := @Sphere.Proofs.verifiedM322
#print axioms Sphere.Proofs.verifiedM322
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM322 | throwError "not a theorem Sphere.Proofs.verifiedM322"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M309"
    unless d.isConstOf `Sphere.Tasks.M309 do throwError "wrong parameter M309"
    let .forallE _ d t .default := t | throwError "expected explicit binder M310"
    unless d.isConstOf `Sphere.Tasks.M310 do throwError "wrong parameter M310"
    let .forallE _ d t .default := t | throwError "expected explicit binder M320"
    unless d.isConstOf `Sphere.Tasks.M320 do throwError "wrong parameter M320"
    let .forallE _ d t .default := t | throwError "expected explicit binder M129"
    unless d.isConstOf `Sphere.Tasks.M129 do throwError "wrong parameter M129"
    unless t.isConstOf `Sphere.Tasks.M322 do throwError "wrong final target M322"
