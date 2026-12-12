import Lean
import SphereTasks.Part1A
import SphereProofs.M109

open Sphere.Tasks

example : M102 → M109 := @Sphere.Proofs.verifiedM109
#print axioms Sphere.Proofs.verifiedM109
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM109 | throwError "not a theorem Sphere.Proofs.verifiedM109"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M102"
    unless d.isConstOf `Sphere.Tasks.M102 do throwError "wrong parameter M102"
    unless t.isConstOf `Sphere.Tasks.M109 do throwError "wrong final target M109"
