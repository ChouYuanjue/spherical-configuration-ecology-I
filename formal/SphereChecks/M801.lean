import Lean
import SphereTasks.Part2
import SphereTasks.Part8AB
import SphereProofs.M801

open Sphere.Tasks

example : M201 → M202 → M801 := @Sphere.Proofs.verifiedM801
#print axioms Sphere.Proofs.verifiedM801
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM801 | throwError "not a theorem Sphere.Proofs.verifiedM801"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M801 do throwError "wrong final target M801"
