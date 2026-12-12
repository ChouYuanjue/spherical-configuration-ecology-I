import Lean
import SphereTasks.Part5C
import SphereProofs.M594

open Sphere.Tasks

example : M594 := @Sphere.Proofs.verifiedM594
#print axioms Sphere.Proofs.verifiedM594
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM594 | throwError "not a theorem Sphere.Proofs.verifiedM594"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M594 do throwError "wrong final target M594"
