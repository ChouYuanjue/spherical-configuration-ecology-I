import Lean
import SphereTasks.Finals
import SphereTasks.Part1C
import SphereProofs.M113

open Sphere.Tasks

example : M901 → M111 → M112 → M113 := @Sphere.Proofs.verifiedM113
#print axioms Sphere.Proofs.verifiedM113
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM113 | throwError "not a theorem Sphere.Proofs.verifiedM113"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M901"
    unless d.isConstOf `Sphere.Tasks.M901 do throwError "wrong parameter M901"
    let .forallE _ d t .default := t | throwError "expected explicit binder M111"
    unless d.isConstOf `Sphere.Tasks.M111 do throwError "wrong parameter M111"
    let .forallE _ d t .default := t | throwError "expected explicit binder M112"
    unless d.isConstOf `Sphere.Tasks.M112 do throwError "wrong parameter M112"
    unless t.isConstOf `Sphere.Tasks.M113 do throwError "wrong final target M113"
