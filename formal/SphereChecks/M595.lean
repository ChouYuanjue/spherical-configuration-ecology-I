import Lean
import SphereTasks.Part1A
import SphereTasks.Part5C
import SphereProofs.M595

open Sphere.Tasks

example : M594 → M101 → M595 := @Sphere.Proofs.verifiedM595
#print axioms Sphere.Proofs.verifiedM595
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM595 | throwError "not a theorem Sphere.Proofs.verifiedM595"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M594"
    unless d.isConstOf `Sphere.Tasks.M594 do throwError "wrong parameter M594"
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    unless t.isConstOf `Sphere.Tasks.M595 do throwError "wrong final target M595"
