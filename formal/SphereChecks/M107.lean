import Lean
import SphereTasks.Part1A
import SphereProofs.M107

open Sphere.Tasks

example : M102 → M107 := @Sphere.Proofs.verifiedM107
#print axioms Sphere.Proofs.verifiedM107
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM107 | throwError "not a theorem Sphere.Proofs.verifiedM107"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M102"
    unless d.isConstOf `Sphere.Tasks.M102 do throwError "wrong parameter M102"
    unless t.isConstOf `Sphere.Tasks.M107 do throwError "wrong final target M107"
