import Lean
import SphereTasks.Part2
import SphereProofs.M219

open Sphere.Tasks

example : M219 := @Sphere.Proofs.verifiedM219
#print axioms Sphere.Proofs.verifiedM219
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM219 | throwError "not a theorem Sphere.Proofs.verifiedM219"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M219 do throwError "wrong final target M219"
