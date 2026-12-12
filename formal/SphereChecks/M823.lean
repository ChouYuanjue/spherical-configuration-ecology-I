import Lean
import SphereTasks.Part8AB
import SphereProofs.M823

open Sphere.Tasks

example : M821 → M822 → M823 := @Sphere.Proofs.verifiedM823
#print axioms Sphere.Proofs.verifiedM823
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM823 | throwError "not a theorem Sphere.Proofs.verifiedM823"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M821"
    unless d.isConstOf `Sphere.Tasks.M821 do throwError "wrong parameter M821"
    let .forallE _ d t .default := t | throwError "expected explicit binder M822"
    unless d.isConstOf `Sphere.Tasks.M822 do throwError "wrong parameter M822"
    unless t.isConstOf `Sphere.Tasks.M823 do throwError "wrong final target M823"
