import Lean
import SphereTasks.Part2
import SphereTasks.Part4
import SphereProofs.M445

open Sphere.Tasks

example : M443 → M444 → M410 → M202 → M201 → M445 := @Sphere.Proofs.verifiedM445
#print axioms Sphere.Proofs.verifiedM445
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM445 | throwError "not a theorem Sphere.Proofs.verifiedM445"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M443"
    unless d.isConstOf `Sphere.Tasks.M443 do throwError "wrong parameter M443"
    let .forallE _ d t .default := t | throwError "expected explicit binder M444"
    unless d.isConstOf `Sphere.Tasks.M444 do throwError "wrong parameter M444"
    let .forallE _ d t .default := t | throwError "expected explicit binder M410"
    unless d.isConstOf `Sphere.Tasks.M410 do throwError "wrong parameter M410"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    unless t.isConstOf `Sphere.Tasks.M445 do throwError "wrong final target M445"
