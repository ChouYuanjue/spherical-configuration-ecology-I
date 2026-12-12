import Lean
import SphereTasks.Part2
import SphereTasks.Part5
import SphereProofs.M560

open Sphere.Tasks

example : M201 → M556 → M558 → M559 → M560 := @Sphere.Proofs.verifiedM560
#print axioms Sphere.Proofs.verifiedM560
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM560 | throwError "not a theorem Sphere.Proofs.verifiedM560"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M556"
    unless d.isConstOf `Sphere.Tasks.M556 do throwError "wrong parameter M556"
    let .forallE _ d t .default := t | throwError "expected explicit binder M558"
    unless d.isConstOf `Sphere.Tasks.M558 do throwError "wrong parameter M558"
    let .forallE _ d t .default := t | throwError "expected explicit binder M559"
    unless d.isConstOf `Sphere.Tasks.M559 do throwError "wrong parameter M559"
    unless t.isConstOf `Sphere.Tasks.M560 do throwError "wrong final target M560"
