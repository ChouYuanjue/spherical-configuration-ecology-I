import Lean
import SphereTasks.Part3
import SphereProofs.M319

open Sphere.Tasks

example : M303 → M319 := @Sphere.Proofs.verifiedM319
#print axioms Sphere.Proofs.verifiedM319
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM319 | throwError "not a theorem Sphere.Proofs.verifiedM319"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M303"
    unless d.isConstOf `Sphere.Tasks.M303 do throwError "wrong parameter M303"
    unless t.isConstOf `Sphere.Tasks.M319 do throwError "wrong final target M319"
