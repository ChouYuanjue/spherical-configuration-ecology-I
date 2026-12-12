import Lean
import SphereTasks.Part1B
import SphereTasks.Part4
import SphereProofs.M457

open Sphere.Tasks

example : M453 → M454 → M456 → M125 → M457 := @Sphere.Proofs.verifiedM457
#print axioms Sphere.Proofs.verifiedM457
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM457 | throwError "not a theorem Sphere.Proofs.verifiedM457"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M453"
    unless d.isConstOf `Sphere.Tasks.M453 do throwError "wrong parameter M453"
    let .forallE _ d t .default := t | throwError "expected explicit binder M454"
    unless d.isConstOf `Sphere.Tasks.M454 do throwError "wrong parameter M454"
    let .forallE _ d t .default := t | throwError "expected explicit binder M456"
    unless d.isConstOf `Sphere.Tasks.M456 do throwError "wrong parameter M456"
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    unless t.isConstOf `Sphere.Tasks.M457 do throwError "wrong final target M457"
