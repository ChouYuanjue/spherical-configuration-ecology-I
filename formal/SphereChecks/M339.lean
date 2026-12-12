import Lean
import SphereTasks.Part3
import SphereProofs.M339

open Sphere.Tasks

example : M334 → M335 → M337 → M338 → M339 := @Sphere.Proofs.verifiedM339
#print axioms Sphere.Proofs.verifiedM339
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM339 | throwError "not a theorem Sphere.Proofs.verifiedM339"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M334"
    unless d.isConstOf `Sphere.Tasks.M334 do throwError "wrong parameter M334"
    let .forallE _ d t .default := t | throwError "expected explicit binder M335"
    unless d.isConstOf `Sphere.Tasks.M335 do throwError "wrong parameter M335"
    let .forallE _ d t .default := t | throwError "expected explicit binder M337"
    unless d.isConstOf `Sphere.Tasks.M337 do throwError "wrong parameter M337"
    let .forallE _ d t .default := t | throwError "expected explicit binder M338"
    unless d.isConstOf `Sphere.Tasks.M338 do throwError "wrong parameter M338"
    unless t.isConstOf `Sphere.Tasks.M339 do throwError "wrong final target M339"
