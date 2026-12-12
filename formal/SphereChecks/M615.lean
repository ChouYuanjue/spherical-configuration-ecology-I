import Lean
import SphereTasks.Part6
import SphereProofs.M615

open Sphere.Tasks

example : M613 → M615 := @Sphere.Proofs.verifiedM615
#print axioms Sphere.Proofs.verifiedM615
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM615 | throwError "not a theorem Sphere.Proofs.verifiedM615"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M613"
    unless d.isConstOf `Sphere.Tasks.M613 do throwError "wrong parameter M613"
    unless t.isConstOf `Sphere.Tasks.M615 do throwError "wrong final target M615"
