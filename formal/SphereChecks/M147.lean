import Lean
import SphereTasks.Part1B
import SphereProofs.M147

open Sphere.Tasks

example : M138 → M147 := @Sphere.Proofs.verifiedM147
#print axioms Sphere.Proofs.verifiedM147
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM147 | throwError "not a theorem Sphere.Proofs.verifiedM147"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M138"
    unless d.isConstOf `Sphere.Tasks.M138 do throwError "wrong parameter M138"
    unless t.isConstOf `Sphere.Tasks.M147 do throwError "wrong final target M147"
