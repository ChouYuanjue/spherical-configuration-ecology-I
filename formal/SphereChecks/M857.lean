import Lean
import SphereTasks.Part6
import SphereTasks.Part8C
import SphereProofs.M857

open Sphere.Tasks

example : M634 → M852 → M855 → M856 → M857 := @Sphere.Proofs.verifiedM857
#print axioms Sphere.Proofs.verifiedM857
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM857 | throwError "not a theorem Sphere.Proofs.verifiedM857"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M634"
    unless d.isConstOf `Sphere.Tasks.M634 do throwError "wrong parameter M634"
    let .forallE _ d t .default := t | throwError "expected explicit binder M852"
    unless d.isConstOf `Sphere.Tasks.M852 do throwError "wrong parameter M852"
    let .forallE _ d t .default := t | throwError "expected explicit binder M855"
    unless d.isConstOf `Sphere.Tasks.M855 do throwError "wrong parameter M855"
    let .forallE _ d t .default := t | throwError "expected explicit binder M856"
    unless d.isConstOf `Sphere.Tasks.M856 do throwError "wrong parameter M856"
    unless t.isConstOf `Sphere.Tasks.M857 do throwError "wrong final target M857"
