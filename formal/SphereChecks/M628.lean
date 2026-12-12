import Lean
import SphereTasks.Part6
import SphereProofs.M628

open Sphere.Tasks

example : M628 := @Sphere.Proofs.verifiedM628
#print axioms Sphere.Proofs.verifiedM628
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM628 | throwError "not a theorem Sphere.Proofs.verifiedM628"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M628 do throwError "wrong final target M628"
