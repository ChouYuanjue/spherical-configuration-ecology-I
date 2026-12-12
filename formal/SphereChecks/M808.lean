import Lean
import SphereTasks.Part8AB
import SphereProofs.M808

open Sphere.Tasks

example : M808 := @Sphere.Proofs.verifiedM808
#print axioms Sphere.Proofs.verifiedM808
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM808 | throwError "not a theorem Sphere.Proofs.verifiedM808"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M808 do throwError "wrong final target M808"
