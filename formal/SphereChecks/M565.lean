import Lean
import SphereTasks.Part5
import SphereProofs.M565

open Sphere.Tasks

example : M556 → M564 → M565 := @Sphere.Proofs.verifiedM565
#print axioms Sphere.Proofs.verifiedM565
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM565 | throwError "not a theorem Sphere.Proofs.verifiedM565"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M556"
    unless d.isConstOf `Sphere.Tasks.M556 do throwError "wrong parameter M556"
    let .forallE _ d t .default := t | throwError "expected explicit binder M564"
    unless d.isConstOf `Sphere.Tasks.M564 do throwError "wrong parameter M564"
    unless t.isConstOf `Sphere.Tasks.M565 do throwError "wrong final target M565"
