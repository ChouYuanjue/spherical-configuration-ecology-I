import Lean
import SphereTasks.Part6
import SphereProofs.M630

open Sphere.Tasks

example : M630 := @Sphere.Proofs.verifiedM630
#print axioms Sphere.Proofs.verifiedM630
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM630 | throwError "not a theorem Sphere.Proofs.verifiedM630"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M630 do throwError "wrong final target M630"
