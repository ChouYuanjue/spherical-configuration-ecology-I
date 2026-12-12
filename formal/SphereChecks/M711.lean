import Lean
import SphereTasks.Part7
import SphereProofs.M711

open Sphere.Tasks

example : M711 := @Sphere.Proofs.verifiedM711
#print axioms Sphere.Proofs.verifiedM711
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM711 | throwError "not a theorem Sphere.Proofs.verifiedM711"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M711 do throwError "wrong final target M711"
