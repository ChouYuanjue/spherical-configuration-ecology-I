import Lean
import SphereTasks.Part4
import SphereProofs.M466

open Sphere.Tasks

example : M442 → M443 → M447 → M452 → M461 → M462 → M463 → M464 → M465 → M466 := @Sphere.Proofs.verifiedM466
#print axioms Sphere.Proofs.verifiedM466
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM466 | throwError "not a theorem Sphere.Proofs.verifiedM466"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M442"
    unless d.isConstOf `Sphere.Tasks.M442 do throwError "wrong parameter M442"
    let .forallE _ d t .default := t | throwError "expected explicit binder M443"
    unless d.isConstOf `Sphere.Tasks.M443 do throwError "wrong parameter M443"
    let .forallE _ d t .default := t | throwError "expected explicit binder M447"
    unless d.isConstOf `Sphere.Tasks.M447 do throwError "wrong parameter M447"
    let .forallE _ d t .default := t | throwError "expected explicit binder M452"
    unless d.isConstOf `Sphere.Tasks.M452 do throwError "wrong parameter M452"
    let .forallE _ d t .default := t | throwError "expected explicit binder M461"
    unless d.isConstOf `Sphere.Tasks.M461 do throwError "wrong parameter M461"
    let .forallE _ d t .default := t | throwError "expected explicit binder M462"
    unless d.isConstOf `Sphere.Tasks.M462 do throwError "wrong parameter M462"
    let .forallE _ d t .default := t | throwError "expected explicit binder M463"
    unless d.isConstOf `Sphere.Tasks.M463 do throwError "wrong parameter M463"
    let .forallE _ d t .default := t | throwError "expected explicit binder M464"
    unless d.isConstOf `Sphere.Tasks.M464 do throwError "wrong parameter M464"
    let .forallE _ d t .default := t | throwError "expected explicit binder M465"
    unless d.isConstOf `Sphere.Tasks.M465 do throwError "wrong parameter M465"
    unless t.isConstOf `Sphere.Tasks.M466 do throwError "wrong final target M466"
