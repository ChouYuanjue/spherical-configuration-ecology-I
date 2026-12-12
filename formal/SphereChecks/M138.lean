import Lean
import SphereTasks.Part1B
import SphereProofs.M138

open Sphere.Tasks

example : M130 → M137 → M138 := @Sphere.Proofs.verifiedM138
#print axioms Sphere.Proofs.verifiedM138
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM138 | throwError "not a theorem Sphere.Proofs.verifiedM138"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M130"
    unless d.isConstOf `Sphere.Tasks.M130 do throwError "wrong parameter M130"
    let .forallE _ d t .default := t | throwError "expected explicit binder M137"
    unless d.isConstOf `Sphere.Tasks.M137 do throwError "wrong parameter M137"
    unless t.isConstOf `Sphere.Tasks.M138 do throwError "wrong final target M138"
