import SphereTasks.Part8AB
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM810 : M810 := by
  intro n X f p S B ε hpos hgap hE hrest t ht
  by_contra hout
  have high := hgap t ht hout
  obtain ⟨i, j, hij, rfl⟩ := ht
  have bound : Energy (dot p) X ≤ ε := by linarith
  apply high.not_ge
  refine le_trans ?_ bound
  unfold Energy
  have row (a : Fin n) (b : Fin n) (hb : b ∈ Finset.univ.filter (fun b => a < b)) :
      0 ≤ dot p (X a) (X b) :=
    hpos _ ⟨a, b, (Finset.mem_filter.mp hb).2, rfl⟩
  exact le_trans (Finset.single_le_sum (row i) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩))
    (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (row a)) (Finset.mem_univ i))

end Sphere.Proofs
