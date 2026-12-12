import Lean
import SphereTasks.Part7
import SphereProofs.M713

open Sphere.Tasks

example : M711 → M713 := @Sphere.Proofs.verifiedM713
#print axioms Sphere.Proofs.verifiedM713
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM713 | throwError "not a theorem Sphere.Proofs.verifiedM713"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M711"
    unless d.isConstOf `Sphere.Tasks.M711 do throwError "wrong parameter M711"
    unless t.isConstOf `Sphere.Tasks.M713 do throwError "wrong final target M713"
