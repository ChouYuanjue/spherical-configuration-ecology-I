import Lean
import SphereTasks.Part8C
import SphereProofs.M869

open Sphere.Tasks

example : M868 → M869 := @Sphere.Proofs.verifiedM869
#print axioms Sphere.Proofs.verifiedM869
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM869 | throwError "not a theorem Sphere.Proofs.verifiedM869"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M868"
    unless d.isConstOf `Sphere.Tasks.M868 do throwError "wrong parameter M868"
    unless t.isConstOf `Sphere.Tasks.M869 do throwError "wrong final target M869"
