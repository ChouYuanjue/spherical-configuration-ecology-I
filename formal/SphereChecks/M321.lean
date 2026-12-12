import Lean
import SphereTasks.Part3
import SphereProofs.M321

open Sphere.Tasks

example : M302 → M303 → M320 → M321 := @Sphere.Proofs.verifiedM321
#print axioms Sphere.Proofs.verifiedM321
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM321 | throwError "not a theorem Sphere.Proofs.verifiedM321"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M302"
    unless d.isConstOf `Sphere.Tasks.M302 do throwError "wrong parameter M302"
    let .forallE _ d t .default := t | throwError "expected explicit binder M303"
    unless d.isConstOf `Sphere.Tasks.M303 do throwError "wrong parameter M303"
    let .forallE _ d t .default := t | throwError "expected explicit binder M320"
    unless d.isConstOf `Sphere.Tasks.M320 do throwError "wrong parameter M320"
    unless t.isConstOf `Sphere.Tasks.M321 do throwError "wrong final target M321"
