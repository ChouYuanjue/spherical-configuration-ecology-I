import Lean
import SphereTasks.Part3
import SphereProofs.M301

open Sphere.Tasks

example : M301 := @Sphere.Proofs.verifiedM301
#print axioms Sphere.Proofs.verifiedM301
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM301 | throwError "not a theorem Sphere.Proofs.verifiedM301"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M301 do throwError "wrong final target M301"
