import Lean
import SphereTasks.Part8C
import SphereProofs.M870

open Sphere.Tasks

example : M868 → M869 → M870 := @Sphere.Proofs.verifiedM870
#print axioms Sphere.Proofs.verifiedM870
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM870 | throwError "not a theorem Sphere.Proofs.verifiedM870"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M868"
    unless d.isConstOf `Sphere.Tasks.M868 do throwError "wrong parameter M868"
    let .forallE _ d t .default := t | throwError "expected explicit binder M869"
    unless d.isConstOf `Sphere.Tasks.M869 do throwError "wrong parameter M869"
    unless t.isConstOf `Sphere.Tasks.M870 do throwError "wrong final target M870"
