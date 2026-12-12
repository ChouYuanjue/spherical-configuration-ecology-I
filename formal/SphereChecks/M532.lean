import Lean
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereProofs.M532

open Sphere.Tasks

example : M109 → M505 → M523 → M530 → M532 := @Sphere.Proofs.verifiedM532
#print axioms Sphere.Proofs.verifiedM532
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM532 | throwError "not a theorem Sphere.Proofs.verifiedM532"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M109"
    unless d.isConstOf `Sphere.Tasks.M109 do throwError "wrong parameter M109"
    let .forallE _ d t .default := t | throwError "expected explicit binder M505"
    unless d.isConstOf `Sphere.Tasks.M505 do throwError "wrong parameter M505"
    let .forallE _ d t .default := t | throwError "expected explicit binder M523"
    unless d.isConstOf `Sphere.Tasks.M523 do throwError "wrong parameter M523"
    let .forallE _ d t .default := t | throwError "expected explicit binder M530"
    unless d.isConstOf `Sphere.Tasks.M530 do throwError "wrong parameter M530"
    unless t.isConstOf `Sphere.Tasks.M532 do throwError "wrong final target M532"
