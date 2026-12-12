import Lean
import SphereTasks.Part2
import SphereTasks.Part8E
import SphereProofs.M829

open Sphere.Tasks

example : M201 → M202 → M829 := @Sphere.Proofs.verifiedM829
#print axioms Sphere.Proofs.verifiedM829
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM829 | throwError "not a theorem Sphere.Proofs.verifiedM829"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M829 do throwError "wrong final target M829"
