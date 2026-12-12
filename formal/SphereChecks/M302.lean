import Lean
import SphereTasks.Part3
import SphereProofs.M302

open Sphere.Tasks

example : M301 → M302 := @Sphere.Proofs.verifiedM302
#print axioms Sphere.Proofs.verifiedM302
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM302 | throwError "not a theorem Sphere.Proofs.verifiedM302"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M301"
    unless d.isConstOf `Sphere.Tasks.M301 do throwError "wrong parameter M301"
    unless t.isConstOf `Sphere.Tasks.M302 do throwError "wrong final target M302"
