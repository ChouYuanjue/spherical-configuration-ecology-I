import Lean
import SphereTasks.Part6B
import SphereProofs.M636

open Sphere.Tasks

example : M636 := @Sphere.Proofs.verifiedM636
#print axioms Sphere.Proofs.verifiedM636
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM636 | throwError "not a theorem Sphere.Proofs.verifiedM636"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M636 do throwError "wrong final target M636"
