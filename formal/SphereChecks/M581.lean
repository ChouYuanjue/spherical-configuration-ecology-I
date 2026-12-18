import Lean
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereTasks.CubeDeficit
import SphereProofs.M581

open Sphere.Tasks

example : M125 → M576 → M577 → M580 → M581 := @Sphere.Proofs.verifiedM581
#print axioms Sphere.Proofs.verifiedM581
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM581 | throwError "not a theorem Sphere.Proofs.verifiedM581"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    let .forallE _ d t .default := t | throwError "expected explicit binder M576"
    unless d.isConstOf `Sphere.Tasks.M576 do throwError "wrong parameter M576"
    let .forallE _ d t .default := t | throwError "expected explicit binder M577"
    unless d.isConstOf `Sphere.Tasks.M577 do throwError "wrong parameter M577"
    let .forallE _ d t .default := t | throwError "expected explicit binder M580"
    unless d.isConstOf `Sphere.Tasks.M580 do throwError "wrong parameter M580"
    unless t.isConstOf `Sphere.Tasks.M581 do throwError "wrong final target M581"
