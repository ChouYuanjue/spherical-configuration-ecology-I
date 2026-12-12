import Lean
import SphereTasks.Part2
import SphereTasks.Part5
import SphereTasks.Part6
import SphereProofs.M635

open Sphere.Tasks

example : M628 → M629 → M630 → M631 → M634 → M212 → M506 → M203 → M635 := @Sphere.Proofs.verifiedM635
#print axioms Sphere.Proofs.verifiedM635
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM635 | throwError "not a theorem Sphere.Proofs.verifiedM635"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M628"
    unless d.isConstOf `Sphere.Tasks.M628 do throwError "wrong parameter M628"
    let .forallE _ d t .default := t | throwError "expected explicit binder M629"
    unless d.isConstOf `Sphere.Tasks.M629 do throwError "wrong parameter M629"
    let .forallE _ d t .default := t | throwError "expected explicit binder M630"
    unless d.isConstOf `Sphere.Tasks.M630 do throwError "wrong parameter M630"
    let .forallE _ d t .default := t | throwError "expected explicit binder M631"
    unless d.isConstOf `Sphere.Tasks.M631 do throwError "wrong parameter M631"
    let .forallE _ d t .default := t | throwError "expected explicit binder M634"
    unless d.isConstOf `Sphere.Tasks.M634 do throwError "wrong parameter M634"
    let .forallE _ d t .default := t | throwError "expected explicit binder M212"
    unless d.isConstOf `Sphere.Tasks.M212 do throwError "wrong parameter M212"
    let .forallE _ d t .default := t | throwError "expected explicit binder M506"
    unless d.isConstOf `Sphere.Tasks.M506 do throwError "wrong parameter M506"
    let .forallE _ d t .default := t | throwError "expected explicit binder M203"
    unless d.isConstOf `Sphere.Tasks.M203 do throwError "wrong parameter M203"
    unless t.isConstOf `Sphere.Tasks.M635 do throwError "wrong final target M635"
