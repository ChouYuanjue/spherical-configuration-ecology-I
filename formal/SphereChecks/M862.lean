import Lean
import SphereTasks.Part8C
import SphereProofs.M862

open Sphere.Tasks

example : M854 → M855 → M862 := @Sphere.Proofs.verifiedM862
#print axioms Sphere.Proofs.verifiedM862
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM862 | throwError "not a theorem Sphere.Proofs.verifiedM862"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M854"
    unless d.isConstOf `Sphere.Tasks.M854 do throwError "wrong parameter M854"
    let .forallE _ d t .default := t | throwError "expected explicit binder M855"
    unless d.isConstOf `Sphere.Tasks.M855 do throwError "wrong parameter M855"
    unless t.isConstOf `Sphere.Tasks.M862 do throwError "wrong final target M862"
