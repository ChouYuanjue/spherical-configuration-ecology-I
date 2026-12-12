import Lean
import SphereTasks.Part5
import SphereProofs.M571

open Sphere.Tasks

example : M569 → M570 → M571 := @Sphere.Proofs.verifiedM571
#print axioms Sphere.Proofs.verifiedM571
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM571 | throwError "not a theorem Sphere.Proofs.verifiedM571"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M569"
    unless d.isConstOf `Sphere.Tasks.M569 do throwError "wrong parameter M569"
    let .forallE _ d t .default := t | throwError "expected explicit binder M570"
    unless d.isConstOf `Sphere.Tasks.M570 do throwError "wrong parameter M570"
    unless t.isConstOf `Sphere.Tasks.M571 do throwError "wrong final target M571"
