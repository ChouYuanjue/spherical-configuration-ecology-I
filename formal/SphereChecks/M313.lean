import Lean
import SphereTasks.Part3
import SphereProofs.M313

open Sphere.Tasks

example : M303 → M313 := @Sphere.Proofs.verifiedM313
#print axioms Sphere.Proofs.verifiedM313
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM313 | throwError "not a theorem Sphere.Proofs.verifiedM313"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M303"
    unless d.isConstOf `Sphere.Tasks.M303 do throwError "wrong parameter M303"
    unless t.isConstOf `Sphere.Tasks.M313 do throwError "wrong final target M313"
