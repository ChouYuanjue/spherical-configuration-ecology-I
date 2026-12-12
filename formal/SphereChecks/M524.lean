import Lean
import SphereTasks.Part5
import SphereProofs.M524

open Sphere.Tasks

example : M523 → M524 := @Sphere.Proofs.verifiedM524
#print axioms Sphere.Proofs.verifiedM524
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM524 | throwError "not a theorem Sphere.Proofs.verifiedM524"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M523"
    unless d.isConstOf `Sphere.Tasks.M523 do throwError "wrong parameter M523"
    unless t.isConstOf `Sphere.Tasks.M524 do throwError "wrong final target M524"
