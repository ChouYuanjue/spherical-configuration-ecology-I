import Lean
import SphereTasks.Part1A
import SphereTasks.Part2
import SphereTasks.Part6
import SphereProofs.M607

open Sphere.Tasks

example : M106 → M606 → M211 → M607 := @Sphere.Proofs.verifiedM607
#print axioms Sphere.Proofs.verifiedM607
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM607 | throwError "not a theorem Sphere.Proofs.verifiedM607"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M106"
    unless d.isConstOf `Sphere.Tasks.M106 do throwError "wrong parameter M106"
    let .forallE _ d t .default := t | throwError "expected explicit binder M606"
    unless d.isConstOf `Sphere.Tasks.M606 do throwError "wrong parameter M606"
    let .forallE _ d t .default := t | throwError "expected explicit binder M211"
    unless d.isConstOf `Sphere.Tasks.M211 do throwError "wrong parameter M211"
    unless t.isConstOf `Sphere.Tasks.M607 do throwError "wrong final target M607"
