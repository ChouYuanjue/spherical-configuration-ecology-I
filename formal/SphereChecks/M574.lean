import Lean
import SphereTasks.Part3
import SphereTasks.Part5
import SphereProofs.M574

open Sphere.Tasks

example : M356 → M569 → M572 → M573 → M574 := @Sphere.Proofs.verifiedM574
#print axioms Sphere.Proofs.verifiedM574
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM574 | throwError "not a theorem Sphere.Proofs.verifiedM574"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M356"
    unless d.isConstOf `Sphere.Tasks.M356 do throwError "wrong parameter M356"
    let .forallE _ d t .default := t | throwError "expected explicit binder M569"
    unless d.isConstOf `Sphere.Tasks.M569 do throwError "wrong parameter M569"
    let .forallE _ d t .default := t | throwError "expected explicit binder M572"
    unless d.isConstOf `Sphere.Tasks.M572 do throwError "wrong parameter M572"
    let .forallE _ d t .default := t | throwError "expected explicit binder M573"
    unless d.isConstOf `Sphere.Tasks.M573 do throwError "wrong parameter M573"
    unless t.isConstOf `Sphere.Tasks.M574 do throwError "wrong final target M574"
