import Lean
import SphereTasks.Part3
import SphereTasks.Part5
import SphereProofs.M575

open Sphere.Tasks

example : M353 → M569 → M573 → M574 → M575 := @Sphere.Proofs.verifiedM575
#print axioms Sphere.Proofs.verifiedM575
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM575 | throwError "not a theorem Sphere.Proofs.verifiedM575"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M353"
    unless d.isConstOf `Sphere.Tasks.M353 do throwError "wrong parameter M353"
    let .forallE _ d t .default := t | throwError "expected explicit binder M569"
    unless d.isConstOf `Sphere.Tasks.M569 do throwError "wrong parameter M569"
    let .forallE _ d t .default := t | throwError "expected explicit binder M573"
    unless d.isConstOf `Sphere.Tasks.M573 do throwError "wrong parameter M573"
    let .forallE _ d t .default := t | throwError "expected explicit binder M574"
    unless d.isConstOf `Sphere.Tasks.M574 do throwError "wrong parameter M574"
    unless t.isConstOf `Sphere.Tasks.M575 do throwError "wrong final target M575"
