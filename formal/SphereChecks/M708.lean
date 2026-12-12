import Lean
import SphereTasks.Part7
import SphereProofs.M708

open Sphere.Tasks

example : M706 → M707 → M708 := @Sphere.Proofs.verifiedM708
#print axioms Sphere.Proofs.verifiedM708
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM708 | throwError "not a theorem Sphere.Proofs.verifiedM708"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M706"
    unless d.isConstOf `Sphere.Tasks.M706 do throwError "wrong parameter M706"
    let .forallE _ d t .default := t | throwError "expected explicit binder M707"
    unless d.isConstOf `Sphere.Tasks.M707 do throwError "wrong parameter M707"
    unless t.isConstOf `Sphere.Tasks.M708 do throwError "wrong final target M708"
