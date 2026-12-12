import Lean
import SphereTasks.Finals
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereTasks.Part6
import SphereProofs.M901

open Sphere.Tasks

example : M103 → M106 → M107 → M108 → M109 → M532 → M533 → M552 → M553 → M554 → M555 → M568 → M585 → M607 → M620 → M627 → M901 := @Sphere.Proofs.verifiedM901
#print axioms Sphere.Proofs.verifiedM901
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM901 | throwError "not a theorem Sphere.Proofs.verifiedM901"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M103"
    unless d.isConstOf `Sphere.Tasks.M103 do throwError "wrong parameter M103"
    let .forallE _ d t .default := t | throwError "expected explicit binder M106"
    unless d.isConstOf `Sphere.Tasks.M106 do throwError "wrong parameter M106"
    let .forallE _ d t .default := t | throwError "expected explicit binder M107"
    unless d.isConstOf `Sphere.Tasks.M107 do throwError "wrong parameter M107"
    let .forallE _ d t .default := t | throwError "expected explicit binder M108"
    unless d.isConstOf `Sphere.Tasks.M108 do throwError "wrong parameter M108"
    let .forallE _ d t .default := t | throwError "expected explicit binder M109"
    unless d.isConstOf `Sphere.Tasks.M109 do throwError "wrong parameter M109"
    let .forallE _ d t .default := t | throwError "expected explicit binder M532"
    unless d.isConstOf `Sphere.Tasks.M532 do throwError "wrong parameter M532"
    let .forallE _ d t .default := t | throwError "expected explicit binder M533"
    unless d.isConstOf `Sphere.Tasks.M533 do throwError "wrong parameter M533"
    let .forallE _ d t .default := t | throwError "expected explicit binder M552"
    unless d.isConstOf `Sphere.Tasks.M552 do throwError "wrong parameter M552"
    let .forallE _ d t .default := t | throwError "expected explicit binder M553"
    unless d.isConstOf `Sphere.Tasks.M553 do throwError "wrong parameter M553"
    let .forallE _ d t .default := t | throwError "expected explicit binder M554"
    unless d.isConstOf `Sphere.Tasks.M554 do throwError "wrong parameter M554"
    let .forallE _ d t .default := t | throwError "expected explicit binder M555"
    unless d.isConstOf `Sphere.Tasks.M555 do throwError "wrong parameter M555"
    let .forallE _ d t .default := t | throwError "expected explicit binder M568"
    unless d.isConstOf `Sphere.Tasks.M568 do throwError "wrong parameter M568"
    let .forallE _ d t .default := t | throwError "expected explicit binder M585"
    unless d.isConstOf `Sphere.Tasks.M585 do throwError "wrong parameter M585"
    let .forallE _ d t .default := t | throwError "expected explicit binder M607"
    unless d.isConstOf `Sphere.Tasks.M607 do throwError "wrong parameter M607"
    let .forallE _ d t .default := t | throwError "expected explicit binder M620"
    unless d.isConstOf `Sphere.Tasks.M620 do throwError "wrong parameter M620"
    let .forallE _ d t .default := t | throwError "expected explicit binder M627"
    unless d.isConstOf `Sphere.Tasks.M627 do throwError "wrong parameter M627"
    unless t.isConstOf `Sphere.Tasks.M901 do throwError "wrong final target M901"
