import Lean
import SphereTasks.Part1TamAngles
import SphereProofs.M172

open Sphere.Tasks

example : M170 → M178 → M171 → M172 := @Sphere.Proofs.verifiedM172
#print axioms Sphere.Proofs.verifiedM172
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM172 | throwError "not a theorem Sphere.Proofs.verifiedM172"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M170"
    unless d.isConstOf `Sphere.Tasks.M170 do throwError "wrong parameter M170"
    let .forallE _ d t .default := t | throwError "expected explicit binder M178"
    unless d.isConstOf `Sphere.Tasks.M178 do throwError "wrong parameter M178"
    let .forallE _ d t .default := t | throwError "expected explicit binder M171"
    unless d.isConstOf `Sphere.Tasks.M171 do throwError "wrong parameter M171"
    unless t.isConstOf `Sphere.Tasks.M172 do throwError "wrong final target M172"
