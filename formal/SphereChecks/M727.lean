import Lean
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M727

open Sphere.Tasks

example : M411 → M415 → M727 := @Sphere.Proofs.verifiedM727
#print axioms Sphere.Proofs.verifiedM727
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM727 | throwError "not a theorem Sphere.Proofs.verifiedM727"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M411"
    unless d.isConstOf `Sphere.Tasks.M411 do throwError "wrong parameter M411"
    let .forallE _ d t .default := t | throwError "expected explicit binder M415"
    unless d.isConstOf `Sphere.Tasks.M415 do throwError "wrong parameter M415"
    unless t.isConstOf `Sphere.Tasks.M727 do throwError "wrong final target M727"
