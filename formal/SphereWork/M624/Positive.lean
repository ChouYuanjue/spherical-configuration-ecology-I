import SphereWork.M624.Mode
import SphereWork.M624.Quartic

/-! # Positivity of the limiting quartic form -/

namespace Sphere.Proofs.M624
open Sphere.Tasks
open scoped RealInnerProductSpace
noncomputable section

private theorem response_tangent (z : ℝ × ℝ) : Tangent bipyramid (response z) := by
  intro i
  rw [bip_eq]
  fin_cases i <;> simp [response,Wloc,B,pt,inner_xyz] <;> ring

private theorem response_mode (z u : ℝ × ℝ) : bracket (response z) (criticalMode u) = 0 := by
  simp [bracket,response,Wloc,cm_eq,Fin.sum_univ_seven,pt,inner_xyz]

private theorem response_rot (z : ℝ × ℝ) (v : V) (hv : Rotational bipyramid v) :
    bracket (response z) v = 0 := by
  obtain ⟨A,hA,hv⟩ := hv
  have diag (p : E) : ⟪p,A p⟫ = 0 := by
    have h := hA p p
    rw [real_inner_comm p] at h
    linarith
  have hxy : ⟪ex,A ey⟫ + ⟪ey,A ex⟫ = 0 := by
    rw [real_inner_comm (A ex) ey,add_comm]
    exact hA ex ey
  have hpt (C S a : ℝ) (hcs : C^2+S^2=1) :
      ⟪pt C S a 0,A (xyz C S 0)⟫ = a * ⟪ey,A ex⟫ := by
    unfold pt
    rw [planar,planar C S,map_add,map_smul,map_smul]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,diag]
    linear_combination -(S^2*a)*hxy + a*⟪ey,A ex⟫*hcs
  have hp : A (xyz 0 0 (-1)) = -A (xyz 0 0 1) := by
    rw [← map_neg]
    congr 1
    apply ext3 <;> simp [xyz_apply0,xyz_apply1,xyz_apply2]
  simp only [response,bracket,hv,bip_eq,B,Wloc,Fin.sum_univ_seven,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,hp,inner_neg_right]
  rw [hpt 1 0 _ (by norm_num),hpt c1 s1 _ cs1,hpt c2 s2 _ cs2,
    hpt c2 (-s2) _ (by rw [neg_sq]; exact cs2),
    hpt c1 (-s1) _ (by rw [neg_sq]; exact cs1)]
  unfold angular c1 c2
  ring

private theorem correction_pair (z : ℝ × ℝ) (v : V) (hv : Tangent bipyramid v) :
    bracket (correction z) v = bracket (response z) v := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [correction,inner_sub_left,real_inner_smul_left,hv i,mul_zero,sub_zero]

private theorem correction_zero : correction 0 = 0 := by
  funext i
  simp only [correction,mode_zero,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,zero_smul,sub_zero]
  fin_cases i <;> apply ext3 <;> simp [response,Wloc,pt,angular,xyz_apply0,xyz_apply1,xyz_apply2]

theorem fourth_positive (hm : M610) (hp : Configuration bipyramid) {z : ℝ × ℝ} {w : V}
    (hunit : ∀ i, 2*⟪bipyramid i,w i⟫ + ‖criticalMode z i‖^2 = 0)
    (hrot : ∀ v, Rotational bipyramid v → bracket w v = 0)
    (hcrit : ∀ u, bracket w (criticalMode u) = 0) (hn : z = 0 → w ≠ 0) :
    0 < edgeSum (fourth bipyramid (criticalMode z) w) := by
  let v := w - correction z
  have htan : Tangent bipyramid v := by
    intro i
    simp only [v,Pi.sub_apply,correction,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hp.2,response_tangent z i]
    linarith only [hunit i]
  have hstable : inStableBlock v := by
    refine ⟨⟨htan,?_⟩,?_⟩
    · intro u hu
      have hu' : Tangent bipyramid u := by
        obtain ⟨A,hA,hu⟩ := hu
        intro i
        rw [hu]
        have h := hA (bipyramid i) (bipyramid i)
        rw [real_inner_comm (bipyramid i)] at h
        linarith
      change bracket (w - correction z) u = 0
      rw [bracket_sub,hrot u hu,correction_pair z u hu',response_rot z u hu,sub_zero]
    · intro u
      change bracket (w - correction z) (criticalMode u) = 0
      rw [bracket_sub,hcrit,correction_pair z _ (mode_tangent u),response_mode,sub_zero]
  have he := completed z v htan
  rw [show correction z + v = w from add_sub_cancel _ _] at he
  rw [he]
  by_cases hv : v = 0
  · have hz : z.1^2 + z.2^2 ≠ 0 := by
      intro h
      have h₁ : z.1 = 0 := by nlinarith [sq_nonneg z.2]
      have h₂ : z.2 = 0 := by nlinarith [sq_nonneg z.1]
      have hz : z = 0 := Prod.ext h₁ h₂
      apply hn hz
      exact (sub_eq_zero.mp hv).trans (by rw [hz,correction_zero])
    have hs : secondVar invOne bipyramid v = 0 := by simp [hv,secondVar,edgeD]
    rw [hs,zero_div,add_zero]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero hz)
  · have hh := hm.2.2.1 v hstable hv
    positivity

end
end Sphere.Proofs.M624
