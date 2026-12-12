import Lean
import SphereTasks.Part5
import SphereTasks.Part5C
import SphereProofs.M557

open Sphere.Tasks

example : M592 → M593 → M594 → M595 → M557 := @Sphere.Proofs.verifiedM557
#print axioms Sphere.Proofs.verifiedM557
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM557 | throwError "not a theorem Sphere.Proofs.verifiedM557"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M592"
    unless d.isConstOf `Sphere.Tasks.M592 do throwError "wrong parameter M592"
    let .forallE _ d t .default := t | throwError "expected explicit binder M593"
    unless d.isConstOf `Sphere.Tasks.M593 do throwError "wrong parameter M593"
    let .forallE _ d t .default := t | throwError "expected explicit binder M594"
    unless d.isConstOf `Sphere.Tasks.M594 do throwError "wrong parameter M594"
    let .forallE _ d t .default := t | throwError "expected explicit binder M595"
    unless d.isConstOf `Sphere.Tasks.M595 do throwError "wrong parameter M595"
    unless t.isConstOf `Sphere.Tasks.M557 do throwError "wrong final target M557"
