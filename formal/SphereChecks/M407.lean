import Lean
import SphereTasks.Part4
import SphereProofs.M407

open Sphere.Tasks

example : M407 := @Sphere.Proofs.verifiedM407
#print axioms Sphere.Proofs.verifiedM407
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM407 | throwError "not a theorem Sphere.Proofs.verifiedM407"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M407 do throwError "wrong final target M407"
