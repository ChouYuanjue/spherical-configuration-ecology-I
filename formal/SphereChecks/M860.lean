import Lean
import SphereTasks.Part8C
import SphereProofs.M860

open Sphere.Tasks

example : M856 → M857 → M858 → M859 → M852 → M855 → M860 := @Sphere.Proofs.verifiedM860
#print axioms Sphere.Proofs.verifiedM860
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM860 | throwError "not a theorem Sphere.Proofs.verifiedM860"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M856"
    unless d.isConstOf `Sphere.Tasks.M856 do throwError "wrong parameter M856"
    let .forallE _ d t .default := t | throwError "expected explicit binder M857"
    unless d.isConstOf `Sphere.Tasks.M857 do throwError "wrong parameter M857"
    let .forallE _ d t .default := t | throwError "expected explicit binder M858"
    unless d.isConstOf `Sphere.Tasks.M858 do throwError "wrong parameter M858"
    let .forallE _ d t .default := t | throwError "expected explicit binder M859"
    unless d.isConstOf `Sphere.Tasks.M859 do throwError "wrong parameter M859"
    let .forallE _ d t .default := t | throwError "expected explicit binder M852"
    unless d.isConstOf `Sphere.Tasks.M852 do throwError "wrong parameter M852"
    let .forallE _ d t .default := t | throwError "expected explicit binder M855"
    unless d.isConstOf `Sphere.Tasks.M855 do throwError "wrong parameter M855"
    unless t.isConstOf `Sphere.Tasks.M860 do throwError "wrong final target M860"
