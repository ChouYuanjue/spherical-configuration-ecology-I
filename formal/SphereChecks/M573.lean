import Lean
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereProofs.M573

open Sphere.Tasks

example : M122 → M569 → M570 → M571 → M572 → M573 := @Sphere.Proofs.verifiedM573
#print axioms Sphere.Proofs.verifiedM573
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM573 | throwError "not a theorem Sphere.Proofs.verifiedM573"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    let .forallE _ d t .default := t | throwError "expected explicit binder M569"
    unless d.isConstOf `Sphere.Tasks.M569 do throwError "wrong parameter M569"
    let .forallE _ d t .default := t | throwError "expected explicit binder M570"
    unless d.isConstOf `Sphere.Tasks.M570 do throwError "wrong parameter M570"
    let .forallE _ d t .default := t | throwError "expected explicit binder M571"
    unless d.isConstOf `Sphere.Tasks.M571 do throwError "wrong parameter M571"
    let .forallE _ d t .default := t | throwError "expected explicit binder M572"
    unless d.isConstOf `Sphere.Tasks.M572 do throwError "wrong parameter M572"
    unless t.isConstOf `Sphere.Tasks.M573 do throwError "wrong final target M573"
