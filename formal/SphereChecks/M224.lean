import Lean
import SphereTasks.Part2
import SphereProofs.M224

open Sphere.Tasks

example : M210 → M217 → M224 := @Sphere.Proofs.verifiedM224
#print axioms Sphere.Proofs.verifiedM224
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM224 | throwError "not a theorem Sphere.Proofs.verifiedM224"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M210"
    unless d.isConstOf `Sphere.Tasks.M210 do throwError "wrong parameter M210"
    let .forallE _ d t .default := t | throwError "expected explicit binder M217"
    unless d.isConstOf `Sphere.Tasks.M217 do throwError "wrong parameter M217"
    unless t.isConstOf `Sphere.Tasks.M224 do throwError "wrong final target M224"
