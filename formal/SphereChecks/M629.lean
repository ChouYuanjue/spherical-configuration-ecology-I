import Lean
import SphereTasks.Part3
import SphereTasks.Part4
import SphereTasks.Part6
import SphereTasks.Part7
import SphereProofs.M629

open Sphere.Tasks

example : M628 → M716 → M444 → M320 → M401 → M629 := @Sphere.Proofs.verifiedM629
#print axioms Sphere.Proofs.verifiedM629
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM629 | throwError "not a theorem Sphere.Proofs.verifiedM629"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M628"
    unless d.isConstOf `Sphere.Tasks.M628 do throwError "wrong parameter M628"
    let .forallE _ d t .default := t | throwError "expected explicit binder M716"
    unless d.isConstOf `Sphere.Tasks.M716 do throwError "wrong parameter M716"
    let .forallE _ d t .default := t | throwError "expected explicit binder M444"
    unless d.isConstOf `Sphere.Tasks.M444 do throwError "wrong parameter M444"
    let .forallE _ d t .default := t | throwError "expected explicit binder M320"
    unless d.isConstOf `Sphere.Tasks.M320 do throwError "wrong parameter M320"
    let .forallE _ d t .default := t | throwError "expected explicit binder M401"
    unless d.isConstOf `Sphere.Tasks.M401 do throwError "wrong parameter M401"
    unless t.isConstOf `Sphere.Tasks.M629 do throwError "wrong final target M629"
