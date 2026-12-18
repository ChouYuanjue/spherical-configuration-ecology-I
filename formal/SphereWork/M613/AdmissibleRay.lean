import SphereWork.M613.Response
import SphereWork.M613.Basis

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks Real
open scoped RealInnerProductSpace BigOperators Topology

private theorem tangentialBracket (R : E →ₗ[ℝ] E) (hR : ∀ x y, ⟪R x,y⟫+⟪x,R y⟫ = 0)
    (t : ℝ) :
    ⟪xyz (-sin t) (cos t) 0, R (xyz (cos t) (sin t) 0)⟫ =
      ⟪xyz 0 1 0, R (xyz 1 0 0)⟫ := by
  let x := xyz 1 0 0
  let y := xyz 0 1 0
  have hx : xyz (-sin t) (cos t) 0 = (-sin t) • x + (cos t) • y := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [x,y,xyz]
  have hy : xyz (cos t) (sin t) 0 = (cos t) • x + (sin t) • y := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [x,y,xyz]
  have h0 : ⟪x,R x⟫ = 0 := by simpa [real_inner_comm] using (show ⟪x,R x⟫=0 by linarith [hR x x,real_inner_comm (R x) x])
  have h1 : ⟪y,R y⟫ = 0 := by simpa [real_inner_comm] using (show ⟪y,R y⟫=0 by linarith [hR y y,real_inner_comm (R y) y])
  have hh : ⟪x,R y⟫ = -⟪y,R x⟫ := by
    linarith [hR x y, real_inner_comm (R x) y]
  rw [hx,hy]
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,h0,h1,hh]
  change _ = ⟪y,R x⟫
  linear_combination ⟪y,R x⟫ * sin_sq_add_cos_sq t

private theorem sineRingSum : (∑ j : Fin 5, sin (θ j.val)) = 0 := by
  calc
    (∑ j : Fin 5, sin (θ j.val)) =
        ∑ j : Fin 5, sinStep * (![0,1,2*C1,-2*C1,-1] : Fin 5 → ℝ) j := by
      exact Finset.sum_congr rfl fun j _ => (theta_fin j).2
    _ = 0 := by
      norm_num [Fin.sum_univ_succ]

private theorem sumRing {F : Fin 7 → ℝ} :
    (∑ i : Fin 7, F i) = F 0 + F 1 + ∑ j : Fin 5, F (pentRingIndex j.val) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,add_assoc]
  congr 2

theorem responseStable (p A r : ℝ) : inStableBlock (quarticResponse p A r) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    by_cases hi : i.val < 2
    · have hh : i=0 ∨ i=1 := by
        rcases i with ⟨k,hk⟩
        norm_num at hi
        rcases (show k=0 ∨ k=1 by omega) with rfl | rfl <;> simp
      rcases hh with rfl | rfl <;> norm_num [bipyramid,quarticResponse,dotCoordinates,xyz]
    · have e : i = pentRingIndex (i.val-2) := by
        apply Fin.ext
        change i.val = 2+(i.val-2)%5
        omega
      rw [e,ringPoint,responseRing]
      simp [xyz,dotCoordinates]
      ring
  · intro v hv
    obtain ⟨R,hR,hv⟩ := hv
    simp_rw [hv]
    rw [sumRing]
    have hpoles : ⟪quarticResponse p A r 0,R (bipyramid 0)⟫+
        ⟪quarticResponse p A r 1,R (bipyramid 1)⟫ = 0 := by
      have h : bipyramid 1 = -bipyramid 0 := by
        apply PiLp.ext; intro j; fin_cases j <;> simp [bipyramid,xyz]
      rw [h,map_neg,inner_neg_right]
      norm_num [quarticResponse]
    rw [hpoles,zero_add]
    have h (j : Fin 5) : ⟪quarticResponse p A r (pentRingIndex j.val),R (bipyramid (pentRingIndex j.val))⟫ =
        (p*r^2*⟪xyz 0 1 0,R (xyz 1 0 0)⟫)*sin (θ j.val) := by
      rw [ringPoint,responseRing,real_inner_smul_left,tangentialBracket R hR]
      ring
    simp_rw [h,← Finset.mul_sum,sineRingSum,mul_zero]
  · intro z
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.val < 2
    · simp [criticalMode,hi]
    · have e : i = pentRingIndex (i.val-2) := by
        apply Fin.ext
        change i.val = 2+(i.val-2)%5
        omega
      rw [e,modePoint,responseRing]
      simp [xyz,dotCoordinates]

end Sphere.Proofs.M613Work
