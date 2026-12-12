import Lean
import SphereTasks.Part1TamBase
import SphereProofs.M151

open Sphere.Tasks

example : M150 → M151 := @Sphere.Proofs.verifiedM151
#print axioms Sphere.Proofs.verifiedM151
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM151 | throwError "not a theorem Sphere.Proofs.verifiedM151"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M150"
    unless d.isConstOf `Sphere.Tasks.M150 do throwError "wrong parameter M150"
    unless t.isConstOf `Sphere.Tasks.M151 do throwError "wrong final target M151"
