import Lean
import SphereTasks.Part4
import SphereProofs.M443

open Sphere.Tasks

example : M441 → M437 → M443 := @Sphere.Proofs.verifiedM443
#print axioms Sphere.Proofs.verifiedM443
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM443 | throwError "not a theorem Sphere.Proofs.verifiedM443"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M441"
    unless d.isConstOf `Sphere.Tasks.M441 do throwError "wrong parameter M441"
    let .forallE _ d t .default := t | throwError "expected explicit binder M437"
    unless d.isConstOf `Sphere.Tasks.M437 do throwError "wrong parameter M437"
    unless t.isConstOf `Sphere.Tasks.M443 do throwError "wrong final target M443"
