import Lean
import SphereTasks.Part1A
import SphereProofs.M105

open Sphere.Tasks

example : M102 → M105 := @Sphere.Proofs.verifiedM105
#print axioms Sphere.Proofs.verifiedM105
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM105 | throwError "not a theorem Sphere.Proofs.verifiedM105"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M102"
    unless d.isConstOf `Sphere.Tasks.M102 do throwError "wrong parameter M102"
    unless t.isConstOf `Sphere.Tasks.M105 do throwError "wrong final target M105"
