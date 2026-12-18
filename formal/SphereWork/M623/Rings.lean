/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Rings.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.Geometry

/-! # The five edges where the steep term survives -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

theorem first_ring (x : Chart) {i j : I} (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) :
    first x i j = 0 := by
  have h (k : I) (hk : 2 ≤ k.val) : bipyramid k 2 = 0 := by
    rw [bip_eq]
    fin_cases k <;> first | rfl | contradiction
  simp [first,edgeD,ip,leading,criticalMode,not_lt.mpr hi,not_lt.mpr hj,
    xyz_apply0,xyz_apply1,xyz_apply2,h i hi,h j hj]

theorem first_top (x : Chart) {i j : I} (hij : i < j)
    (h : ⟪bipyramid i,bipyramid j⟫ = pentCos) : first x i j = 0 := by
  have hp : 0 < c1 := by unfold c1; linarith [r5_bounds.1]
  have hi : 2 ≤ i.val := by
    by_contra! hsmall
    rw [bip_eq] at h
    change _ = c1 at h
    have hor : i = 0 ∨ i = 1 := by
      fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
    rcases hor with hi|hi <;> subst i <;> fin_cases j <;> try contradiction
    all_goals
      simp only [Fin.reduceFinMk,Fin.isValue,ipB_0_1,ipB_0_2,ipB_0_3,ipB_0_4,ipB_0_5,
        ipB_0_6,ipB_1_2,ipB_1_3,ipB_1_4,ipB_1_5,ipB_1_6] at h
      linarith
  exact first_ring x hi (le_trans hi hij.le)

theorem second_comm (x : Chart) (i j : I) : second x i j = second x j i := by
  unfold second secondEdge crossEdge edgeD
  rw [real_inner_comm (correction x i) (bipyramid j),
      real_inner_comm (bipyramid i) (correction x j),
      real_inner_comm (leading x i) (leading x j),
      real_inner_comm (leading x i) (correction x j),
      real_inner_comm (correction x i) (leading x j),
      real_inner_comm (correction x i) (correction x j)]
  ring

theorem top_sum (g : I → I → ℝ) (hs : ∀ i j, g i j = g j i) :
    edgeSum (fun i j => if ⟪bipyramid i,bipyramid j⟫ = pentCos then g i j else 0) =
      ∑ i : Fin 5, g (pentRingIndex i.val) (pentRingIndex (i.val+1)) := by
  have hp : 0 < c1 := by unfold c1; linarith [r5_bounds.1]
  have hf : c2 < 0 := by unfold c2; linarith [r5_pos]
  rw [bip_eq]
  simp only [edgeSum,Finset.sum_filter,Fin.sum_univ_seven,Fin.isValue,Fin.reduceLT,
    ↓reduceIte,ipB_0_1, ipB_0_2, ipB_0_3, ipB_0_4, ipB_0_5, ipB_0_6, ipB_1_2, ipB_1_3, ipB_1_4, ipB_1_5, ipB_1_6, ipB_2_3, ipB_2_4, ipB_2_5, ipB_2_6, ipB_3_4, ipB_3_5, ipB_3_6, ipB_4_5, ipB_4_6, ipB_5_6,show pentCos = c1 from rfl,
    show (-1:ℝ) ≠ c1 by linarith,hp.ne,hf.trans hp |>.ne,add_zero,zero_add]
  rw [hs 2 6,Fin.sum_univ_five]
  norm_num [pentRingIndex]
  ring

end
end Sphere.Proofs.M623
