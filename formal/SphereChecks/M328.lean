import Lean
import SphereTasks.Part3
import SphereProofs.M328

open Sphere.Tasks

example : M304 → M305 → M328 := @Sphere.Proofs.verifiedM328
#print axioms Sphere.Proofs.verifiedM328
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM328 | throwError "not a theorem Sphere.Proofs.verifiedM328"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M304"
    unless d.isConstOf `Sphere.Tasks.M304 do throwError "wrong parameter M304"
    let .forallE _ d t .default := t | throwError "expected explicit binder M305"
    unless d.isConstOf `Sphere.Tasks.M305 do throwError "wrong parameter M305"
    unless t.isConstOf `Sphere.Tasks.M328 do throwError "wrong final target M328"
