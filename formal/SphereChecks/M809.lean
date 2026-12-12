import Lean
import SphereTasks.Part8AB
import SphereProofs.M809

open Sphere.Tasks

example : M809 := @Sphere.Proofs.verifiedM809
#print axioms Sphere.Proofs.verifiedM809
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM809 | throwError "not a theorem Sphere.Proofs.verifiedM809"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M809 do throwError "wrong final target M809"
