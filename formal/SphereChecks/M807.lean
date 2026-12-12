import Lean
import SphereTasks.Part2
import SphereTasks.Part8AB
import SphereTasks.Part8E
import SphereProofs.M807

open Sphere.Tasks

example : M804 → M805 → M806 → M202 → M829 → M807 := @Sphere.Proofs.verifiedM807
#print axioms Sphere.Proofs.verifiedM807
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM807 | throwError "not a theorem Sphere.Proofs.verifiedM807"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M804"
    unless d.isConstOf `Sphere.Tasks.M804 do throwError "wrong parameter M804"
    let .forallE _ d t .default := t | throwError "expected explicit binder M805"
    unless d.isConstOf `Sphere.Tasks.M805 do throwError "wrong parameter M805"
    let .forallE _ d t .default := t | throwError "expected explicit binder M806"
    unless d.isConstOf `Sphere.Tasks.M806 do throwError "wrong parameter M806"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    let .forallE _ d t .default := t | throwError "expected explicit binder M829"
    unless d.isConstOf `Sphere.Tasks.M829 do throwError "wrong parameter M829"
    unless t.isConstOf `Sphere.Tasks.M807 do throwError "wrong final target M807"
