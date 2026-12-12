import Lean
import SphereTasks.Part8C
import SphereProofs.M861

open Sphere.Tasks

example : M852 → M855 → M861 := @Sphere.Proofs.verifiedM861
#print axioms Sphere.Proofs.verifiedM861
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM861 | throwError "not a theorem Sphere.Proofs.verifiedM861"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M852"
    unless d.isConstOf `Sphere.Tasks.M852 do throwError "wrong parameter M852"
    let .forallE _ d t .default := t | throwError "expected explicit binder M855"
    unless d.isConstOf `Sphere.Tasks.M855 do throwError "wrong parameter M855"
    unless t.isConstOf `Sphere.Tasks.M861 do throwError "wrong final target M861"
