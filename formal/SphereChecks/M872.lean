import Lean
import SphereTasks.Part1B
import SphereTasks.Part6
import SphereTasks.Part8C
import SphereProofs.M872

open Sphere.Tasks

example : M602 → M871 → M122 → M872 := @Sphere.Proofs.verifiedM872
#print axioms Sphere.Proofs.verifiedM872
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM872 | throwError "not a theorem Sphere.Proofs.verifiedM872"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M602"
    unless d.isConstOf `Sphere.Tasks.M602 do throwError "wrong parameter M602"
    let .forallE _ d t .default := t | throwError "expected explicit binder M871"
    unless d.isConstOf `Sphere.Tasks.M871 do throwError "wrong parameter M871"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    unless t.isConstOf `Sphere.Tasks.M872 do throwError "wrong final target M872"
