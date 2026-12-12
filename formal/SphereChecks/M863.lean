import Lean
import SphereTasks.Part6
import SphereTasks.Part8C
import SphereProofs.M863

open Sphere.Tasks

example : M634 → M855 → M857 → M862 → M633 → M854 → M863 := @Sphere.Proofs.verifiedM863
#print axioms Sphere.Proofs.verifiedM863
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM863 | throwError "not a theorem Sphere.Proofs.verifiedM863"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M634"
    unless d.isConstOf `Sphere.Tasks.M634 do throwError "wrong parameter M634"
    let .forallE _ d t .default := t | throwError "expected explicit binder M855"
    unless d.isConstOf `Sphere.Tasks.M855 do throwError "wrong parameter M855"
    let .forallE _ d t .default := t | throwError "expected explicit binder M857"
    unless d.isConstOf `Sphere.Tasks.M857 do throwError "wrong parameter M857"
    let .forallE _ d t .default := t | throwError "expected explicit binder M862"
    unless d.isConstOf `Sphere.Tasks.M862 do throwError "wrong parameter M862"
    let .forallE _ d t .default := t | throwError "expected explicit binder M633"
    unless d.isConstOf `Sphere.Tasks.M633 do throwError "wrong parameter M633"
    let .forallE _ d t .default := t | throwError "expected explicit binder M854"
    unless d.isConstOf `Sphere.Tasks.M854 do throwError "wrong parameter M854"
    unless t.isConstOf `Sphere.Tasks.M863 do throwError "wrong final target M863"
