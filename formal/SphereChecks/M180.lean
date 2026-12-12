import Lean
import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamCases
import SphereProofs.M180

open Sphere.Tasks

example : M170 → M171 → M178 → M179 → M180 := @Sphere.Proofs.verifiedM180
#print axioms Sphere.Proofs.verifiedM180
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM180 | throwError "not a theorem Sphere.Proofs.verifiedM180"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M170"
    unless d.isConstOf `Sphere.Tasks.M170 do throwError "wrong parameter M170"
    let .forallE _ d t .default := t | throwError "expected explicit binder M171"
    unless d.isConstOf `Sphere.Tasks.M171 do throwError "wrong parameter M171"
    let .forallE _ d t .default := t | throwError "expected explicit binder M178"
    unless d.isConstOf `Sphere.Tasks.M178 do throwError "wrong parameter M178"
    let .forallE _ d t .default := t | throwError "expected explicit binder M179"
    unless d.isConstOf `Sphere.Tasks.M179 do throwError "wrong parameter M179"
    unless t.isConstOf `Sphere.Tasks.M180 do throwError "wrong final target M180"
