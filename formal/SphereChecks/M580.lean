import Lean
import SphereTasks.Part3
import SphereTasks.Part5
import SphereProofs.M580

open Sphere.Tasks

example : M351 → M572 → M576 → M580 := @Sphere.Proofs.verifiedM580
#print axioms Sphere.Proofs.verifiedM580
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM580 | throwError "not a theorem Sphere.Proofs.verifiedM580"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M351"
    unless d.isConstOf `Sphere.Tasks.M351 do throwError "wrong parameter M351"
    let .forallE _ d t .default := t | throwError "expected explicit binder M572"
    unless d.isConstOf `Sphere.Tasks.M572 do throwError "wrong parameter M572"
    let .forallE _ d t .default := t | throwError "expected explicit binder M576"
    unless d.isConstOf `Sphere.Tasks.M576 do throwError "wrong parameter M576"
    unless t.isConstOf `Sphere.Tasks.M580 do throwError "wrong final target M580"
