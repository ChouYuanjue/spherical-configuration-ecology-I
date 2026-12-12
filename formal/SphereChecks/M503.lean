import Lean
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereProofs.M503

open Sphere.Tasks

example : M129 → M130 → M503 := @Sphere.Proofs.verifiedM503
#print axioms Sphere.Proofs.verifiedM503
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM503 | throwError "not a theorem Sphere.Proofs.verifiedM503"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M129"
    unless d.isConstOf `Sphere.Tasks.M129 do throwError "wrong parameter M129"
    let .forallE _ d t .default := t | throwError "expected explicit binder M130"
    unless d.isConstOf `Sphere.Tasks.M130 do throwError "wrong parameter M130"
    unless t.isConstOf `Sphere.Tasks.M503 do throwError "wrong final target M503"
