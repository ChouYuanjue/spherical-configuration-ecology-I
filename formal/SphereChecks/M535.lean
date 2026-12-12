import Lean
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereProofs.M535

open Sphere.Tasks

example : M125 → M534 → M535 := @Sphere.Proofs.verifiedM535
#print axioms Sphere.Proofs.verifiedM535
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM535 | throwError "not a theorem Sphere.Proofs.verifiedM535"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    let .forallE _ d t .default := t | throwError "expected explicit binder M534"
    unless d.isConstOf `Sphere.Tasks.M534 do throwError "wrong parameter M534"
    unless t.isConstOf `Sphere.Tasks.M535 do throwError "wrong final target M535"
