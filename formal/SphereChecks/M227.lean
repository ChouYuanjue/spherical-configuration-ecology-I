import Lean
import SphereTasks.Finals
import SphereTasks.Part1A
import SphereTasks.Part2
import SphereProofs.M227

open Sphere.Tasks

example : M204 → M210 → M211 → M226 → M903 → M105 → M201 → M203 → M227 := @Sphere.Proofs.verifiedM227
#print axioms Sphere.Proofs.verifiedM227
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM227 | throwError "not a theorem Sphere.Proofs.verifiedM227"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M204"
    unless d.isConstOf `Sphere.Tasks.M204 do throwError "wrong parameter M204"
    let .forallE _ d t .default := t | throwError "expected explicit binder M210"
    unless d.isConstOf `Sphere.Tasks.M210 do throwError "wrong parameter M210"
    let .forallE _ d t .default := t | throwError "expected explicit binder M211"
    unless d.isConstOf `Sphere.Tasks.M211 do throwError "wrong parameter M211"
    let .forallE _ d t .default := t | throwError "expected explicit binder M226"
    unless d.isConstOf `Sphere.Tasks.M226 do throwError "wrong parameter M226"
    let .forallE _ d t .default := t | throwError "expected explicit binder M903"
    unless d.isConstOf `Sphere.Tasks.M903 do throwError "wrong parameter M903"
    let .forallE _ d t .default := t | throwError "expected explicit binder M105"
    unless d.isConstOf `Sphere.Tasks.M105 do throwError "wrong parameter M105"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M203"
    unless d.isConstOf `Sphere.Tasks.M203 do throwError "wrong parameter M203"
    unless t.isConstOf `Sphere.Tasks.M227 do throwError "wrong final target M227"
