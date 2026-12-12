import Lean
import SphereTasks.Part1A
import SphereTasks.Part3
import SphereProofs.M348

open Sphere.Tasks

example : M102 → M348 := @Sphere.Proofs.verifiedM348
#print axioms Sphere.Proofs.verifiedM348
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM348 | throwError "not a theorem Sphere.Proofs.verifiedM348"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M102"
    unless d.isConstOf `Sphere.Tasks.M102 do throwError "wrong parameter M102"
    unless t.isConstOf `Sphere.Tasks.M348 do throwError "wrong final target M348"
