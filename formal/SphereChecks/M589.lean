import Lean
import SphereTasks.Part5B
import SphereProofs.M589

open Sphere.Tasks

example : M589 := @Sphere.Proofs.verifiedM589
#print axioms Sphere.Proofs.verifiedM589
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM589 | throwError "not a theorem Sphere.Proofs.verifiedM589"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M589 do throwError "wrong final target M589"
