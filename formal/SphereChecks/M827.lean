import Lean
import SphereTasks.Part7
import SphereTasks.Part8AB
import SphereProofs.M827

open Sphere.Tasks

example : M701 → M827 := @Sphere.Proofs.verifiedM827
#print axioms Sphere.Proofs.verifiedM827
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM827 | throwError "not a theorem Sphere.Proofs.verifiedM827"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M701"
    unless d.isConstOf `Sphere.Tasks.M701 do throwError "wrong parameter M701"
    unless t.isConstOf `Sphere.Tasks.M827 do throwError "wrong final target M827"
