import Lean
import SphereTasks.Part6
import SphereProofs.M617

open Sphere.Tasks

example : M606 → M611 → M612 → M613 → M614 → M616 → M617 := @Sphere.Proofs.verifiedM617
#print axioms Sphere.Proofs.verifiedM617
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM617 | throwError "not a theorem Sphere.Proofs.verifiedM617"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M606"
    unless d.isConstOf `Sphere.Tasks.M606 do throwError "wrong parameter M606"
    let .forallE _ d t .default := t | throwError "expected explicit binder M611"
    unless d.isConstOf `Sphere.Tasks.M611 do throwError "wrong parameter M611"
    let .forallE _ d t .default := t | throwError "expected explicit binder M612"
    unless d.isConstOf `Sphere.Tasks.M612 do throwError "wrong parameter M612"
    let .forallE _ d t .default := t | throwError "expected explicit binder M613"
    unless d.isConstOf `Sphere.Tasks.M613 do throwError "wrong parameter M613"
    let .forallE _ d t .default := t | throwError "expected explicit binder M614"
    unless d.isConstOf `Sphere.Tasks.M614 do throwError "wrong parameter M614"
    let .forallE _ d t .default := t | throwError "expected explicit binder M616"
    unless d.isConstOf `Sphere.Tasks.M616 do throwError "wrong parameter M616"
    unless t.isConstOf `Sphere.Tasks.M617 do throwError "wrong final target M617"
