import Lean
import SphereTasks.Part3
import SphereProofs.M335

open Sphere.Tasks

example : M334 → M301 → M335 := @Sphere.Proofs.verifiedM335
#print axioms Sphere.Proofs.verifiedM335
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM335 | throwError "not a theorem Sphere.Proofs.verifiedM335"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M334"
    unless d.isConstOf `Sphere.Tasks.M334 do throwError "wrong parameter M334"
    let .forallE _ d t .default := t | throwError "expected explicit binder M301"
    unless d.isConstOf `Sphere.Tasks.M301 do throwError "wrong parameter M301"
    unless t.isConstOf `Sphere.Tasks.M335 do throwError "wrong final target M335"
