import Lean
import SphereTasks.Part8C
import SphereProofs.M859

open Sphere.Tasks

example : M855 → M859 := @Sphere.Proofs.verifiedM859
#print axioms Sphere.Proofs.verifiedM859
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM859 | throwError "not a theorem Sphere.Proofs.verifiedM859"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M855"
    unless d.isConstOf `Sphere.Tasks.M855 do throwError "wrong parameter M855"
    unless t.isConstOf `Sphere.Tasks.M859 do throwError "wrong final target M859"
