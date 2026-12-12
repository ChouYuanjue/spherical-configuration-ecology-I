import Lean
import SphereTasks.Part1B
import SphereProofs.M146

open Sphere.Tasks

example : M144 → M145 → M146 := @Sphere.Proofs.verifiedM146
#print axioms Sphere.Proofs.verifiedM146
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM146 | throwError "not a theorem Sphere.Proofs.verifiedM146"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M144"
    unless d.isConstOf `Sphere.Tasks.M144 do throwError "wrong parameter M144"
    let .forallE _ d t .default := t | throwError "expected explicit binder M145"
    unless d.isConstOf `Sphere.Tasks.M145 do throwError "wrong parameter M145"
    unless t.isConstOf `Sphere.Tasks.M146 do throwError "wrong final target M146"
