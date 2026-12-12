import Lean
import SphereTasks.Part5
import SphereProofs.M509

open Sphere.Tasks

example : M509 := @Sphere.Proofs.verifiedM509
#print axioms Sphere.Proofs.verifiedM509
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM509 | throwError "not a theorem Sphere.Proofs.verifiedM509"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M509 do throwError "wrong final target M509"
