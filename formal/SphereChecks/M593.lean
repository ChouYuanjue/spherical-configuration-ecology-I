import Lean
import SphereTasks.Part5C
import SphereProofs.M593

open Sphere.Tasks

example : M593 := @Sphere.Proofs.verifiedM593
#print axioms Sphere.Proofs.verifiedM593
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM593 | throwError "not a theorem Sphere.Proofs.verifiedM593"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M593 do throwError "wrong final target M593"
