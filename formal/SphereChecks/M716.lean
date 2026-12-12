import Lean
import SphereTasks.Part7
import SphereProofs.M716

open Sphere.Tasks

example : M710 → M711 → M712 → M713 → M714 → M715 → M716 := @Sphere.Proofs.verifiedM716
#print axioms Sphere.Proofs.verifiedM716
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM716 | throwError "not a theorem Sphere.Proofs.verifiedM716"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M710"
    unless d.isConstOf `Sphere.Tasks.M710 do throwError "wrong parameter M710"
    let .forallE _ d t .default := t | throwError "expected explicit binder M711"
    unless d.isConstOf `Sphere.Tasks.M711 do throwError "wrong parameter M711"
    let .forallE _ d t .default := t | throwError "expected explicit binder M712"
    unless d.isConstOf `Sphere.Tasks.M712 do throwError "wrong parameter M712"
    let .forallE _ d t .default := t | throwError "expected explicit binder M713"
    unless d.isConstOf `Sphere.Tasks.M713 do throwError "wrong parameter M713"
    let .forallE _ d t .default := t | throwError "expected explicit binder M714"
    unless d.isConstOf `Sphere.Tasks.M714 do throwError "wrong parameter M714"
    let .forallE _ d t .default := t | throwError "expected explicit binder M715"
    unless d.isConstOf `Sphere.Tasks.M715 do throwError "wrong parameter M715"
    unless t.isConstOf `Sphere.Tasks.M716 do throwError "wrong final target M716"
