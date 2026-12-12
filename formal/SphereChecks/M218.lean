import Lean
import SphereTasks.Part2
import SphereProofs.M218

open Sphere.Tasks

example : M201 → M202 → M218 := @Sphere.Proofs.verifiedM218
#print axioms Sphere.Proofs.verifiedM218
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM218 | throwError "not a theorem Sphere.Proofs.verifiedM218"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M218 do throwError "wrong final target M218"
