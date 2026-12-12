import Lean
import SphereTasks.Part6
import SphereProofs.M624

open Sphere.Tasks

example : M606 → M610 → M613 → M621 → M624 := @Sphere.Proofs.verifiedM624
#print axioms Sphere.Proofs.verifiedM624
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM624 | throwError "not a theorem Sphere.Proofs.verifiedM624"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M606"
    unless d.isConstOf `Sphere.Tasks.M606 do throwError "wrong parameter M606"
    let .forallE _ d t .default := t | throwError "expected explicit binder M610"
    unless d.isConstOf `Sphere.Tasks.M610 do throwError "wrong parameter M610"
    let .forallE _ d t .default := t | throwError "expected explicit binder M613"
    unless d.isConstOf `Sphere.Tasks.M613 do throwError "wrong parameter M613"
    let .forallE _ d t .default := t | throwError "expected explicit binder M621"
    unless d.isConstOf `Sphere.Tasks.M621 do throwError "wrong parameter M621"
    unless t.isConstOf `Sphere.Tasks.M624 do throwError "wrong final target M624"
