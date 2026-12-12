import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereProofs.M349

open Sphere.Tasks

example : M347 → M348 → M122 → M349 := @Sphere.Proofs.verifiedM349
#print axioms Sphere.Proofs.verifiedM349
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM349 | throwError "not a theorem Sphere.Proofs.verifiedM349"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M347"
    unless d.isConstOf `Sphere.Tasks.M347 do throwError "wrong parameter M347"
    let .forallE _ d t .default := t | throwError "expected explicit binder M348"
    unless d.isConstOf `Sphere.Tasks.M348 do throwError "wrong parameter M348"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    unless t.isConstOf `Sphere.Tasks.M349 do throwError "wrong final target M349"
