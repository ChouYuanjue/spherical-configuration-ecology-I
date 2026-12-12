import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part5
import SphereProofs.M577

open Sphere.Tasks

example : M124 → M351 → M575 → M576 → M577 := @Sphere.Proofs.verifiedM577
#print axioms Sphere.Proofs.verifiedM577
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM577 | throwError "not a theorem Sphere.Proofs.verifiedM577"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M124"
    unless d.isConstOf `Sphere.Tasks.M124 do throwError "wrong parameter M124"
    let .forallE _ d t .default := t | throwError "expected explicit binder M351"
    unless d.isConstOf `Sphere.Tasks.M351 do throwError "wrong parameter M351"
    let .forallE _ d t .default := t | throwError "expected explicit binder M575"
    unless d.isConstOf `Sphere.Tasks.M575 do throwError "wrong parameter M575"
    let .forallE _ d t .default := t | throwError "expected explicit binder M576"
    unless d.isConstOf `Sphere.Tasks.M576 do throwError "wrong parameter M576"
    unless t.isConstOf `Sphere.Tasks.M577 do throwError "wrong final target M577"
