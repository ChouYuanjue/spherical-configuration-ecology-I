/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Peak.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.BaseSmooth
import SphereWork.M623.Profile
import SphereWork.M623.Rings

/-!
# Smooth extension of the steep exponential

At a maximal edge the normalized displacement is exactly the smooth
second coefficient. On the other edges use the flat extension at zero
of the function x ↦ exp (−1/x).
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

def peakEdge (x : Chart) (i j : I) :=
  if ⟪bipyramid i,bipyramid j⟫ = pentCos then Real.exp (second x i j)
  else expNegInvGlue (x.1.1^2 / (pentCos - edge x i j))

def peak (x : Chart) := edgeSum (peakEdge x)

theorem peak_zero (z : Plane) (v : S) :
    peak ((0,z),v) =
      ∑ i : Fin 5, Real.exp (second ((0,z),v)
        (pentRingIndex i.val) (pentRingIndex (i.val+1))) := by
  have h := top_sum (fun i j => Real.exp (second ((0,z),v) i j))
    (fun i j => congrArg Real.exp (second_comm _ i j))
  simpa [peak,peakEdge,edgeSum] using h

theorem peak_smooth : ContDiffAt ℝ ∞ peak 0 := by
  unfold peak edgeSum
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  by_cases h : ⟪bipyramid i,bipyramid j⟫ = pentCos
  · simp only [peakEdge,h,↓reduceIte]
    exact (second_smooth i j).contDiffAt.exp
  · have h₀ : pentCos - edge 0 i j ≠ 0 := by rw [at_base]; exact sub_ne_zero.mpr (Ne.symm h)
    have hden : ContDiffAt ℝ ∞ (fun x => pentCos-edge x i j) 0 :=
      contDiffAt_const.sub (edge_smooth i j).contDiffAt
    have hnum : ContDiffAt ℝ ∞ (fun x : Chart => x.1.1^2) 0 := by fun_prop
    simp only [peakEdge,h,↓reduceIte]
    exact expNegInvGlue.contDiff.contDiffAt.comp 0 (hnum.div hden h₀)

private theorem below_peak :
    ∀ᶠ x in 𝓝 (0 : Chart), ∀ i j : I, i < j → ⟪bipyramid i,bipyramid j⟫ ≠ pentCos →
      edge x i j < pentCos := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i < j ∧ ⟪bipyramid i,bipyramid j⟫ ≠ pentCos
  · have h₀ : edge 0 i j < pentCos := by rw [at_base]; exact lt_of_le_of_ne (edge_le h.1) h.2
    exact (((edge_smooth i j).continuous.tendsto 0).eventually (gt_mem_nhds h₀)).mono
      (fun _ hx _ _ => hx)
  · exact Eventually.of_forall fun _ hij he => (h ⟨hij,he⟩).elim

theorem peak_exact :
    ∀ᶠ x in 𝓝 (0 : Chart), x.1.1 ≠ 0 →
      Energy (dot (steepPent (x.1.1^2)⁻¹)) (point x) = x.1.1^10 * peak x := by
  filter_upwards [below_peak] with x hx hh
  simp only [Energy,dot,peak,edgeSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have he : Real.exp ((x.1.1^2)⁻¹*(edge x i j-pentCos)) = peakEdge x i j := by
    unfold peakEdge
    split_ifs with he
    · have hr := edge_split x i j
      rw [first_top x hij he,he,zero_add] at hr
      rw [hr,← mul_assoc x.1.1,← sq,inv_mul_cancel_left₀ (pow_ne_zero _ hh)]
    · rw [glue_eq hh (sub_pos.mpr (hx i j hij he)),neg_sub]
  change Real.exp ((x.1.1^2)⁻¹*(edge x i j-pentCos)) / ((x.1.1^2)⁻¹)^5 = _
  rw [he,div_eq_mul_inv,inv_pow,inv_inv,← pow_mul,mul_comm]

end
end Sphere.Proofs.M623
