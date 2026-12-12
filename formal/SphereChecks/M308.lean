import Lean
import SphereTasks.Part3
import SphereProofs.M308

open Sphere.Tasks

example : M308 := @Sphere.Proofs.verifiedM308
#print axioms Sphere.Proofs.verifiedM308
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM308 | throwError "not a theorem Sphere.Proofs.verifiedM308"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M308 do throwError "wrong final target M308"
