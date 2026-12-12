import Lean
import SphereTasks.Part8C
import SphereProofs.M873

open Sphere.Tasks

example : M871 → M872 → M873 := @Sphere.Proofs.verifiedM873
#print axioms Sphere.Proofs.verifiedM873
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM873 | throwError "not a theorem Sphere.Proofs.verifiedM873"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M871"
    unless d.isConstOf `Sphere.Tasks.M871 do throwError "wrong parameter M871"
    let .forallE _ d t .default := t | throwError "expected explicit binder M872"
    unless d.isConstOf `Sphere.Tasks.M872 do throwError "wrong parameter M872"
    unless t.isConstOf `Sphere.Tasks.M873 do throwError "wrong final target M873"
