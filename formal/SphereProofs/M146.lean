import SphereTasks.Part1B

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM146 (hM144 : M144) (hM145 : M145) : M146 := by
  intro d k G q hk hG hbal
  obtain ⟨η, hη, linear⟩ := hM144 d k hk _ hbal
  obtain ⟨C, r, hC, hr, error⟩ := hM145 d k G (fun i => (hG i).2)
  refine ⟨η, C, r, hη, hC, hr, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := linear x
  refine ⟨i, ?_⟩
  have h := (abs_le.mp (error x hx i)).1
  rw [(hG i).1] at h
  linarith

end Sphere.Proofs
