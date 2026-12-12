import Lean
import SphereTasks.Part4
import SphereProofs.M441

open Sphere.Tasks

example : M410 → M441 := @Sphere.Proofs.verifiedM441
#print axioms Sphere.Proofs.verifiedM441
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM441 | throwError "not a theorem Sphere.Proofs.verifiedM441"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M410"
    unless d.isConstOf `Sphere.Tasks.M410 do throwError "wrong parameter M410"
    unless t.isConstOf `Sphere.Tasks.M441 do throwError "wrong final target M441"
