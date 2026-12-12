import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part5
import SphereProofs.M561

open Sphere.Tasks

example : M124 → M202 → M561 := @Sphere.Proofs.verifiedM561
#print axioms Sphere.Proofs.verifiedM561
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM561 | throwError "not a theorem Sphere.Proofs.verifiedM561"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M124"
    unless d.isConstOf `Sphere.Tasks.M124 do throwError "wrong parameter M124"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M561 do throwError "wrong final target M561"
