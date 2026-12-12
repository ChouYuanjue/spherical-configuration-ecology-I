import Lean
import SphereTasks.Part1TamAngles
import SphereProofs.M177

open Sphere.Tasks

example : M170 → M173 → M174 → M176 → M177 := @Sphere.Proofs.verifiedM177
#print axioms Sphere.Proofs.verifiedM177
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM177 | throwError "not a theorem Sphere.Proofs.verifiedM177"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M170"
    unless d.isConstOf `Sphere.Tasks.M170 do throwError "wrong parameter M170"
    let .forallE _ d t .default := t | throwError "expected explicit binder M173"
    unless d.isConstOf `Sphere.Tasks.M173 do throwError "wrong parameter M173"
    let .forallE _ d t .default := t | throwError "expected explicit binder M174"
    unless d.isConstOf `Sphere.Tasks.M174 do throwError "wrong parameter M174"
    let .forallE _ d t .default := t | throwError "expected explicit binder M176"
    unless d.isConstOf `Sphere.Tasks.M176 do throwError "wrong parameter M176"
    unless t.isConstOf `Sphere.Tasks.M177 do throwError "wrong final target M177"
