import Lean
import SphereTasks.Finals
import SphereTasks.Part1A
import SphereProofs.M904

open Sphere.Tasks

example : M901 → M903 → M105 → M904 := @Sphere.Proofs.verifiedM904
#print axioms Sphere.Proofs.verifiedM904
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM904 | throwError "not a theorem Sphere.Proofs.verifiedM904"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M901"
    unless d.isConstOf `Sphere.Tasks.M901 do throwError "wrong parameter M901"
    let .forallE _ d t .default := t | throwError "expected explicit binder M903"
    unless d.isConstOf `Sphere.Tasks.M903 do throwError "wrong parameter M903"
    let .forallE _ d t .default := t | throwError "expected explicit binder M105"
    unless d.isConstOf `Sphere.Tasks.M105 do throwError "wrong parameter M105"
    unless t.isConstOf `Sphere.Tasks.M904 do throwError "wrong final target M904"
