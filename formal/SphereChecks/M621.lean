import Lean
import SphereTasks.Part6
import SphereProofs.M621

open Sphere.Tasks

example : M610 → M616 → M621 := @Sphere.Proofs.verifiedM621
#print axioms Sphere.Proofs.verifiedM621
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM621 | throwError "not a theorem Sphere.Proofs.verifiedM621"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M610"
    unless d.isConstOf `Sphere.Tasks.M610 do throwError "wrong parameter M610"
    let .forallE _ d t .default := t | throwError "expected explicit binder M616"
    unless d.isConstOf `Sphere.Tasks.M616 do throwError "wrong parameter M616"
    unless t.isConstOf `Sphere.Tasks.M621 do throwError "wrong final target M621"
