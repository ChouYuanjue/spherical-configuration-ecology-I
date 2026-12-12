import Lean
import SphereTasks.Finals
import SphereTasks.Part1A
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M903

open Sphere.Tasks

example : M901 → M902 → M466 → M709 → M104 → M105 → M103 → M903 := @Sphere.Proofs.verifiedM903
#print axioms Sphere.Proofs.verifiedM903
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM903 | throwError "not a theorem Sphere.Proofs.verifiedM903"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M901"
    unless d.isConstOf `Sphere.Tasks.M901 do throwError "wrong parameter M901"
    let .forallE _ d t .default := t | throwError "expected explicit binder M902"
    unless d.isConstOf `Sphere.Tasks.M902 do throwError "wrong parameter M902"
    let .forallE _ d t .default := t | throwError "expected explicit binder M466"
    unless d.isConstOf `Sphere.Tasks.M466 do throwError "wrong parameter M466"
    let .forallE _ d t .default := t | throwError "expected explicit binder M709"
    unless d.isConstOf `Sphere.Tasks.M709 do throwError "wrong parameter M709"
    let .forallE _ d t .default := t | throwError "expected explicit binder M104"
    unless d.isConstOf `Sphere.Tasks.M104 do throwError "wrong parameter M104"
    let .forallE _ d t .default := t | throwError "expected explicit binder M105"
    unless d.isConstOf `Sphere.Tasks.M105 do throwError "wrong parameter M105"
    let .forallE _ d t .default := t | throwError "expected explicit binder M103"
    unless d.isConstOf `Sphere.Tasks.M103 do throwError "wrong parameter M103"
    unless t.isConstOf `Sphere.Tasks.M903 do throwError "wrong final target M903"
