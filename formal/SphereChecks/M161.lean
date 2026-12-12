import Lean
import SphereTasks.Part1TamGraph
import SphereProofs.M161

open Sphere.Tasks

example : M161 := @Sphere.Proofs.verifiedM161
#print axioms Sphere.Proofs.verifiedM161
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM161 | throwError "not a theorem Sphere.Proofs.verifiedM161"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M161 do throwError "wrong final target M161"
