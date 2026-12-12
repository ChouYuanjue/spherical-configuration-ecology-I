import Lean
import SphereTasks.Part2
import SphereTasks.Part7
import SphereProofs.M706

open Sphere.Tasks

example : M701 → M202 → M201 → M706 := @Sphere.Proofs.verifiedM706
#print axioms Sphere.Proofs.verifiedM706
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM706 | throwError "not a theorem Sphere.Proofs.verifiedM706"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M701"
    unless d.isConstOf `Sphere.Tasks.M701 do throwError "wrong parameter M701"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    unless t.isConstOf `Sphere.Tasks.M706 do throwError "wrong final target M706"
