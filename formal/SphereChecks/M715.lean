import Lean
import SphereTasks.Part7
import SphereProofs.M715

open Sphere.Tasks

example : M715 := @Sphere.Proofs.verifiedM715
#print axioms Sphere.Proofs.verifiedM715
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM715 | throwError "not a theorem Sphere.Proofs.verifiedM715"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M715 do throwError "wrong final target M715"
