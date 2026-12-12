import Lean
import SphereTasks.Part1A
import SphereProofs.M110

open Sphere.Tasks

example : M101 → M102 → M110 := @Sphere.Proofs.verifiedM110
#print axioms Sphere.Proofs.verifiedM110
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM110 | throwError "not a theorem Sphere.Proofs.verifiedM110"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    let .forallE _ d t .default := t | throwError "expected explicit binder M102"
    unless d.isConstOf `Sphere.Tasks.M102 do throwError "wrong parameter M102"
    unless t.isConstOf `Sphere.Tasks.M110 do throwError "wrong final target M110"
