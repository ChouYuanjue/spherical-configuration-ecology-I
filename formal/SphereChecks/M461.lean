import Lean
import SphereTasks.Part4
import SphereProofs.M461

open Sphere.Tasks

example : M411 → M461 := @Sphere.Proofs.verifiedM461
#print axioms Sphere.Proofs.verifiedM461
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM461 | throwError "not a theorem Sphere.Proofs.verifiedM461"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M411"
    unless d.isConstOf `Sphere.Tasks.M411 do throwError "wrong parameter M411"
    unless t.isConstOf `Sphere.Tasks.M461 do throwError "wrong final target M461"
