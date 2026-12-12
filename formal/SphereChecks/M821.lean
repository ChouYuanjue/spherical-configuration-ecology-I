import Lean
import SphereTasks.Part7
import SphereTasks.Part8AB
import SphereProofs.M821

open Sphere.Tasks

example : M701 → M821 := @Sphere.Proofs.verifiedM821
#print axioms Sphere.Proofs.verifiedM821
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM821 | throwError "not a theorem Sphere.Proofs.verifiedM821"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M701"
    unless d.isConstOf `Sphere.Tasks.M701 do throwError "wrong parameter M701"
    unless t.isConstOf `Sphere.Tasks.M821 do throwError "wrong final target M821"
