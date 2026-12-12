import Lean
import SphereTasks.Part8C
import SphereProofs.M866

open Sphere.Tasks

example : M855 → M857 → M858 → M860 → M861 → M863 → M864 → M865 → M866 := @Sphere.Proofs.verifiedM866
#print axioms Sphere.Proofs.verifiedM866
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM866 | throwError "not a theorem Sphere.Proofs.verifiedM866"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M855"
    unless d.isConstOf `Sphere.Tasks.M855 do throwError "wrong parameter M855"
    let .forallE _ d t .default := t | throwError "expected explicit binder M857"
    unless d.isConstOf `Sphere.Tasks.M857 do throwError "wrong parameter M857"
    let .forallE _ d t .default := t | throwError "expected explicit binder M858"
    unless d.isConstOf `Sphere.Tasks.M858 do throwError "wrong parameter M858"
    let .forallE _ d t .default := t | throwError "expected explicit binder M860"
    unless d.isConstOf `Sphere.Tasks.M860 do throwError "wrong parameter M860"
    let .forallE _ d t .default := t | throwError "expected explicit binder M861"
    unless d.isConstOf `Sphere.Tasks.M861 do throwError "wrong parameter M861"
    let .forallE _ d t .default := t | throwError "expected explicit binder M863"
    unless d.isConstOf `Sphere.Tasks.M863 do throwError "wrong parameter M863"
    let .forallE _ d t .default := t | throwError "expected explicit binder M864"
    unless d.isConstOf `Sphere.Tasks.M864 do throwError "wrong parameter M864"
    let .forallE _ d t .default := t | throwError "expected explicit binder M865"
    unless d.isConstOf `Sphere.Tasks.M865 do throwError "wrong parameter M865"
    unless t.isConstOf `Sphere.Tasks.M866 do throwError "wrong final target M866"
