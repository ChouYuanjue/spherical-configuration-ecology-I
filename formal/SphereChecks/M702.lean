import Lean
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M702

open Sphere.Tasks

example : M410 → M437 → M466 → M702 := @Sphere.Proofs.verifiedM702
#print axioms Sphere.Proofs.verifiedM702
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM702 | throwError "not a theorem Sphere.Proofs.verifiedM702"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M410"
    unless d.isConstOf `Sphere.Tasks.M410 do throwError "wrong parameter M410"
    let .forallE _ d t .default := t | throwError "expected explicit binder M437"
    unless d.isConstOf `Sphere.Tasks.M437 do throwError "wrong parameter M437"
    let .forallE _ d t .default := t | throwError "expected explicit binder M466"
    unless d.isConstOf `Sphere.Tasks.M466 do throwError "wrong parameter M466"
    unless t.isConstOf `Sphere.Tasks.M702 do throwError "wrong final target M702"
