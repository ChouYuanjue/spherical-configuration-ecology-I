import Lean
import SphereTasks.Part8C
import SphereProofs.M876

open Sphere.Tasks

example : M874 → M875 → M876 := @Sphere.Proofs.verifiedM876
#print axioms Sphere.Proofs.verifiedM876
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM876 | throwError "not a theorem Sphere.Proofs.verifiedM876"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M874"
    unless d.isConstOf `Sphere.Tasks.M874 do throwError "wrong parameter M874"
    let .forallE _ d t .default := t | throwError "expected explicit binder M875"
    unless d.isConstOf `Sphere.Tasks.M875 do throwError "wrong parameter M875"
    unless t.isConstOf `Sphere.Tasks.M876 do throwError "wrong final target M876"
