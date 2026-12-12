import Lean
import SphereTasks.Part1A
import SphereTasks.Part3
import SphereProofs.M303

open Sphere.Tasks

example : M301 → M101 → M303 := @Sphere.Proofs.verifiedM303
#print axioms Sphere.Proofs.verifiedM303
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM303 | throwError "not a theorem Sphere.Proofs.verifiedM303"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M301"
    unless d.isConstOf `Sphere.Tasks.M301 do throwError "wrong parameter M301"
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    unless t.isConstOf `Sphere.Tasks.M303 do throwError "wrong final target M303"
