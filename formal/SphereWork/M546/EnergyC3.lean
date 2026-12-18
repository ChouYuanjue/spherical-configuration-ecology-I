-- Adapted from formal/SphereWork/M547/EnergyC3.lean at 51f875e1d5f9121d7e5706634e5beea0a985829f.
-- ChouYuanjue, repository CC BY-NC 4.0. Moved to the independent M546 namespace.
import SphereTasks.Part5
import SphereWork.M546.TrigTableC
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Sphere.Work.M546.Reused
noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

private lemma inner_xyz (x1 y1 z1 x2 y2 z2 : ℝ) :
    ⟪xyz x1 y1 z1, xyz x2 y2 z2⟫ = x1 * x2 + y1 * y2 + z1 * z2 := by
  simp only [xyz, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  change x2 * x1 + y2 * y1 + z2 * z1 = x1 * x2 + y1 * y2 + z1 * z2
  ring

lemma sum_pairs_8 (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5 + f 0 6 + f 0 7 +
      f 1 2 + f 1 3 + f 1 4 + f 1 5 + f 1 6 + f 1 7 +
      f 2 3 + f 2 4 + f 2 5 + f 2 6 + f 2 7 +
      f 3 4 + f 3 5 + f 3 6 + f 3 7 +
      f 4 5 + f 4 6 + f 4 7 +
      f 5 6 + f 5 7 + f 6 7 := by
  simp only [Fin.sum_univ_eight, Finset.sum_filter, Fin.lt_def, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  norm_num; ring

private lemma vec8_eval (a0 a1 a2 a3 a4 a5 a6 a7 : E) :
    ![a0, a1, a2, a3, a4, a5, a6, a7] 0 = a0 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 1 = a1 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 2 = a2 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 3 = a3 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 4 = a4 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 5 = a5 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 6 = a6 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 7 = a7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma inHalf_pts (M u v ψ : ℝ) :
    inHalf M u v ψ 0 = polar (Real.sqrt M * Real.exp u) 0 ∧
    inHalf M u v ψ 1 = polar (-(Real.sqrt M * Real.exp v)) (Real.pi / 4 + ψ) ∧
    inHalf M u v ψ 2 = polar (Real.sqrt M * Real.exp (-u)) (Real.pi / 2) ∧
    inHalf M u v ψ 3 = polar (-(Real.sqrt M * Real.exp (-v))) (Real.pi / 4 + ψ + Real.pi / 2) ∧
    inHalf M u v ψ 4 = polar (Real.sqrt M * Real.exp u) Real.pi ∧
    inHalf M u v ψ 5 = polar (-(Real.sqrt M * Real.exp v)) (Real.pi / 4 + ψ + Real.pi) ∧
    inHalf M u v ψ 6 = polar (Real.sqrt M * Real.exp (-u)) (3 * Real.pi / 2) ∧
    inHalf M u v ψ 7 = polar (-(Real.sqrt M * Real.exp (-v))) (Real.pi / 4 + ψ + 3 * Real.pi / 2) := by
  unfold inHalf
  exact vec8_eval _ _ _ _ _ _ _ _

private lemma inner_polar (z1 z2 a1 a2 : ℝ) :
    ⟪polar z1 a1, polar z2 a2⟫ = z1 * z2 + Real.sqrt (1 - z1^2) * Real.sqrt (1 - z2^2) * Real.cos (a1 - a2) := by
  unfold polar
  rw [inner_xyz]
  have hc : Real.cos (a1 - a2) = Real.cos a1 * Real.cos a2 + Real.sin a1 * Real.sin a2 := Real.cos_sub a1 a2
  rw [hc]
  ring

set_option maxHeartbeats 2000000 in
lemma energy_inHalf_grouped (f : ℝ → ℝ) (M u v ψ : ℝ) (hM : 0 ≤ M)
    (ha : 0 ≤ 1 - M * Real.exp u ^ 2) (hb : 0 ≤ 1 - M * Real.exp v ^ 2)
    (hh : 0 ≤ 1 - M * Real.exp (-u) ^ 2) (he : 0 ≤ 1 - M * Real.exp (-v) ^ 2) :
    Energy (dot f) (inHalf M u v ψ) =
      let a := Real.sqrt M * Real.exp u
      let b := Real.sqrt M * Real.exp v
      let h := Real.sqrt M * Real.exp (-u)
      let e := Real.sqrt M * Real.exp (-v)
      let c := Real.cos (Real.pi/4 + ψ)
      let s := Real.sin (Real.pi/4 + ψ)
      f (2*a^2 - 1) + f (2*h^2 - 1) + f (2*b^2 - 1) + f (2*e^2 - 1)
      + 8 * f M
      + 2 * (f (-a*b + Real.sqrt (1-a^2)*Real.sqrt (1-b^2)*c)
           + f (-a*b - Real.sqrt (1-a^2)*Real.sqrt (1-b^2)*c)
           + f (-a*e + Real.sqrt (1-a^2)*Real.sqrt (1-e^2)*s)
           + f (-a*e - Real.sqrt (1-a^2)*Real.sqrt (1-e^2)*s)
           + f (-h*b + Real.sqrt (1-h^2)*Real.sqrt (1-b^2)*s)
           + f (-h*b - Real.sqrt (1-h^2)*Real.sqrt (1-b^2)*s)
           + f (-h*e + Real.sqrt (1-h^2)*Real.sqrt (1-e^2)*c)
           + f (-h*e - Real.sqrt (1-h^2)*Real.sqrt (1-e^2)*c)) := by
  dsimp only
  unfold Energy dot
  rw [sum_pairs_8]
  have hp := inHalf_pts M u v ψ
  simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2]
  simp only [inner_polar]
  simp only [trigP_0_1 ψ, trigP_0_2 ψ, trigP_0_3 ψ, trigP_0_4 ψ, trigP_0_5 ψ, trigP_0_6 ψ, trigP_0_7 ψ,
    trigP_1_2 ψ, trigP_1_3 ψ, trigP_1_4 ψ, trigP_1_5 ψ, trigP_1_6 ψ, trigP_1_7 ψ,
    trigP_2_3 ψ, trigP_2_4 ψ, trigP_2_5 ψ, trigP_2_6 ψ, trigP_2_7 ψ,
    trigP_3_4 ψ, trigP_3_5 ψ, trigP_3_6 ψ, trigP_3_7 ψ,
    trigP_4_5 ψ, trigP_4_6 ψ, trigP_4_7 ψ,
    trigP_5_6 ψ, trigP_5_7 ψ, trigP_6_7 ψ]
  have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM
  have hsa : Real.sqrt (1 - M * Real.exp u ^ 2) ^ 2 = 1 - M * Real.exp u ^ 2 := Real.sq_sqrt ha
  have hsb : Real.sqrt (1 - M * Real.exp v ^ 2) ^ 2 = 1 - M * Real.exp v ^ 2 := Real.sq_sqrt hb
  have hsh : Real.sqrt (1 - M * Real.exp (-u) ^ 2) ^ 2 = 1 - M * Real.exp (-u) ^ 2 := Real.sq_sqrt hh
  have hse : Real.sqrt (1 - M * Real.exp (-v) ^ 2) ^ 2 = 1 - M * Real.exp (-v) ^ 2 := Real.sq_sqrt he
  have hu : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hv : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
  simp only [neg_sq, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, zero_sub,
    neg_zero, add_neg_cancel, neg_add_cancel, mul_neg, neg_mul, neg_neg]
  ring_nf
  simp only [hsqM]
  simp only [hsa, hsb, hsh, hse, ← Real.exp_add, Real.exp_zero, add_neg_cancel, mul_one]
  ring_nf
  simp only [mul_assoc, hu, hv, mul_one]
  ring_nf

end
end Sphere.Work.M546.Reused
