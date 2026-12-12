import Lean
import SphereTasks.Part3
import SphereProofs.M345

open Sphere.Tasks

example : M343 → M344 → M336 → M338 → M345 := @Sphere.Proofs.verifiedM345
#print axioms Sphere.Proofs.verifiedM345
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM345 | throwError "not a theorem Sphere.Proofs.verifiedM345"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M343"
    unless d.isConstOf `Sphere.Tasks.M343 do throwError "wrong parameter M343"
    let .forallE _ d t .default := t | throwError "expected explicit binder M344"
    unless d.isConstOf `Sphere.Tasks.M344 do throwError "wrong parameter M344"
    let .forallE _ d t .default := t | throwError "expected explicit binder M336"
    unless d.isConstOf `Sphere.Tasks.M336 do throwError "wrong parameter M336"
    let .forallE _ d t .default := t | throwError "expected explicit binder M338"
    unless d.isConstOf `Sphere.Tasks.M338 do throwError "wrong parameter M338"
    unless t.isConstOf `Sphere.Tasks.M345 do throwError "wrong final target M345"
