import Lean
import SphereTasks.Part3
import SphereTasks.Part7
import SphereProofs.M717

open Sphere.Tasks

example : M716 → M320 → M717 := @Sphere.Proofs.verifiedM717
#print axioms Sphere.Proofs.verifiedM717
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM717 | throwError "not a theorem Sphere.Proofs.verifiedM717"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M716"
    unless d.isConstOf `Sphere.Tasks.M716 do throwError "wrong parameter M716"
    let .forallE _ d t .default := t | throwError "expected explicit binder M320"
    unless d.isConstOf `Sphere.Tasks.M320 do throwError "wrong parameter M320"
    unless t.isConstOf `Sphere.Tasks.M717 do throwError "wrong final target M717"
