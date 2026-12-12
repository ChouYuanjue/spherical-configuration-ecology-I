import Lean
import SphereTasks.Part2
import SphereProofs.M210

open Sphere.Tasks

example : M209 → M203 → M210 := @Sphere.Proofs.verifiedM210
#print axioms Sphere.Proofs.verifiedM210
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM210 | throwError "not a theorem Sphere.Proofs.verifiedM210"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M209"
    unless d.isConstOf `Sphere.Tasks.M209 do throwError "wrong parameter M209"
    let .forallE _ d t .default := t | throwError "expected explicit binder M203"
    unless d.isConstOf `Sphere.Tasks.M203 do throwError "wrong parameter M203"
    unless t.isConstOf `Sphere.Tasks.M210 do throwError "wrong final target M210"
