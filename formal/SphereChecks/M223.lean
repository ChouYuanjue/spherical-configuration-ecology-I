import Lean
import SphereTasks.Part2
import SphereProofs.M223

open Sphere.Tasks

example : M205 → M206 → M228 → M221 → M223 := @Sphere.Proofs.verifiedM223
#print axioms Sphere.Proofs.verifiedM223
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM223 | throwError "not a theorem Sphere.Proofs.verifiedM223"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M205"
    unless d.isConstOf `Sphere.Tasks.M205 do throwError "wrong parameter M205"
    let .forallE _ d t .default := t | throwError "expected explicit binder M206"
    unless d.isConstOf `Sphere.Tasks.M206 do throwError "wrong parameter M206"
    let .forallE _ d t .default := t | throwError "expected explicit binder M228"
    unless d.isConstOf `Sphere.Tasks.M228 do throwError "wrong parameter M228"
    let .forallE _ d t .default := t | throwError "expected explicit binder M221"
    unless d.isConstOf `Sphere.Tasks.M221 do throwError "wrong parameter M221"
    unless t.isConstOf `Sphere.Tasks.M223 do throwError "wrong final target M223"
