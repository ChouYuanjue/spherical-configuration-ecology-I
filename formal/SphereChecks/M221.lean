import Lean
import SphereTasks.Part2
import SphereProofs.M221

open Sphere.Tasks

example : M217 → M221 := @Sphere.Proofs.verifiedM221
#print axioms Sphere.Proofs.verifiedM221
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM221 | throwError "not a theorem Sphere.Proofs.verifiedM221"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M217"
    unless d.isConstOf `Sphere.Tasks.M217 do throwError "wrong parameter M217"
    unless t.isConstOf `Sphere.Tasks.M221 do throwError "wrong final target M221"
