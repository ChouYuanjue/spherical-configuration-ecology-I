import Lean
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereTasks.Part5B
import SphereProofs.M519

open Sphere.Tasks

example : M101 → M589 → M590 → M591 → M519 := @Sphere.Proofs.verifiedM519
#print axioms Sphere.Proofs.verifiedM519
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM519 | throwError "not a theorem Sphere.Proofs.verifiedM519"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    let .forallE _ d t .default := t | throwError "expected explicit binder M589"
    unless d.isConstOf `Sphere.Tasks.M589 do throwError "wrong parameter M589"
    let .forallE _ d t .default := t | throwError "expected explicit binder M590"
    unless d.isConstOf `Sphere.Tasks.M590 do throwError "wrong parameter M590"
    let .forallE _ d t .default := t | throwError "expected explicit binder M591"
    unless d.isConstOf `Sphere.Tasks.M591 do throwError "wrong parameter M591"
    unless t.isConstOf `Sphere.Tasks.M519 do throwError "wrong final target M519"
