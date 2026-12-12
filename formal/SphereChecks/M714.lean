import Lean
import SphereTasks.Part7
import SphereProofs.M714

open Sphere.Tasks

example : M711 → M714 := @Sphere.Proofs.verifiedM714
#print axioms Sphere.Proofs.verifiedM714
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM714 | throwError "not a theorem Sphere.Proofs.verifiedM714"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M711"
    unless d.isConstOf `Sphere.Tasks.M711 do throwError "wrong parameter M711"
    unless t.isConstOf `Sphere.Tasks.M714 do throwError "wrong final target M714"
