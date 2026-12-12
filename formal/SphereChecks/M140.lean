import Lean
import SphereTasks.Part1B
import SphereProofs.M140

open Sphere.Tasks

example : M132 → M140 := @Sphere.Proofs.verifiedM140
#print axioms Sphere.Proofs.verifiedM140
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM140 | throwError "not a theorem Sphere.Proofs.verifiedM140"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M132"
    unless d.isConstOf `Sphere.Tasks.M132 do throwError "wrong parameter M132"
    unless t.isConstOf `Sphere.Tasks.M140 do throwError "wrong final target M140"
