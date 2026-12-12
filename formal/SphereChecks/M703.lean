import Lean
import SphereTasks.Part7
import SphereProofs.M703

open Sphere.Tasks

example : M701 → M703 := @Sphere.Proofs.verifiedM703
#print axioms Sphere.Proofs.verifiedM703
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM703 | throwError "not a theorem Sphere.Proofs.verifiedM703"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M701"
    unless d.isConstOf `Sphere.Tasks.M701 do throwError "wrong parameter M701"
    unless t.isConstOf `Sphere.Tasks.M703 do throwError "wrong final target M703"
