import Lean
import SphereTasks.Part1TamGraph
import SphereProofs.M164

open Sphere.Tasks

example : M164 := @Sphere.Proofs.verifiedM164
#print axioms Sphere.Proofs.verifiedM164
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM164 | throwError "not a theorem Sphere.Proofs.verifiedM164"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M164 do throwError "wrong final target M164"
