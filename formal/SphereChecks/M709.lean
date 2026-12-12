import Lean
import SphereTasks.Part1B
import SphereTasks.Part7
import SphereProofs.M709

open Sphere.Tasks

example : M704 → M708 → M126 → M709 := @Sphere.Proofs.verifiedM709
#print axioms Sphere.Proofs.verifiedM709
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM709 | throwError "not a theorem Sphere.Proofs.verifiedM709"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M704"
    unless d.isConstOf `Sphere.Tasks.M704 do throwError "wrong parameter M704"
    let .forallE _ d t .default := t | throwError "expected explicit binder M708"
    unless d.isConstOf `Sphere.Tasks.M708 do throwError "wrong parameter M708"
    let .forallE _ d t .default := t | throwError "expected explicit binder M126"
    unless d.isConstOf `Sphere.Tasks.M126 do throwError "wrong parameter M126"
    unless t.isConstOf `Sphere.Tasks.M709 do throwError "wrong final target M709"
