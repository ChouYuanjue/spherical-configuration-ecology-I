import Lean
import SphereTasks.Part5
import SphereProofs.M550

open Sphere.Tasks

example : M538 → M550 := @Sphere.Proofs.verifiedM550
#print axioms Sphere.Proofs.verifiedM550
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM550 | throwError "not a theorem Sphere.Proofs.verifiedM550"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M538"
    unless d.isConstOf `Sphere.Tasks.M538 do throwError "wrong parameter M538"
    unless t.isConstOf `Sphere.Tasks.M550 do throwError "wrong final target M550"
