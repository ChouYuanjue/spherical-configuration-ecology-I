import SphereWork.M618.Stereo
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter Real Set
open scoped Topology RealInnerProductSpace

def rollLin (t : ℝ) : E →ₗ[ℝ] E where
  toFun x := xyz (x 0) (cos t*x 1 - sin t*x 2) (sin t*x 1 + cos t*x 2)
  map_add' x y := by apply PiLp.ext; intro i; fin_cases i <;> simp [xyz] <;> ring
  map_smul' c x := by apply PiLp.ext; intro i; fin_cases i <;> simp [xyz] <;> ring

def roll (t : ℝ) : O := by
  have hn (x : E) : ‖rollLin t x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [rollLin,xyz,Fin.sum_univ_three]
    linear_combination (x 1^2+x 2^2)*cos_sq_add_sin_sq t
  exact (show E →ₗᵢ[ℝ] E from ⟨rollLin t,hn⟩).toLinearIsometryEquiv rfl

lemma roll_apply (t : ℝ) (x : E) :
    roll t x = xyz (x 0) (cos t*x 1 - sin t*x 2) (sin t*x 1 + cos t*x 2) := rfl

def move (t : ℝ) (Y : Points 7) : Points 7 := fun i => roll t (Y i)

lemma move_zero (Y : Points 7) : move 0 Y = Y := by
  funext i; apply PiLp.ext; intro j; fin_cases j <;> simp [move,roll_apply,xyz]

lemma move_aligned {Y : Points 7} (h : Aligned Y) (t : ℝ) : Aligned (move t Y) := by
  intro i
  unfold move
  rw [← h]
  apply PiLp.ext; intro j; fin_cases j <;> simp [roll_apply,H_apply,xyz] <;> ring

lemma move_cont : Continuous (fun p : ℝ × Points 7 => move p.1 p.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun p : ℝ × Points 7 => WithLp.toLp 2 (move p.1 p.2 i).ofLp)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (f := fun p : ℝ × Points 7 => (move p.1 p.2 i).ofLp) ?_
  apply continuous_pi
  intro j
  have hi : Continuous (fun p : ℝ × Points 7 => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hj (k : Fin 3) : Continuous (fun p : ℝ × Points 7 => p.2 i k) :=
    (EuclideanSpace.proj k : E →L[ℝ] ℝ).continuous.comp hi
  fin_cases j <;> simp [move,roll_apply,xyz] <;> fun_prop

lemma moment_cont : Continuous moment := by
  unfold moment torque
  apply continuous_finsetSum
  intro i _
  have h (k : Fin 3) : Continuous (fun x : Points 7 => x i k) :=
    (EuclideanSpace.proj k : E →L[ℝ] ℝ).continuous.comp (continuous_apply i)
  exact ((h 2).mul continuous_const).sub ((h 1).mul continuous_const)

/-- On the central configuration every summand has the same sign. -/
lemma central_sign (t : ℝ) (h : Good (move t bipyramid)) :
    ∃ s : ℝ, 0 < s ∧ moment (coords (move t bipyramid)) = sin t * s := by
  let v (i : Fin 7) := (1+⟪bipyramid i,move t bipyramid i⟫)⁻¹ *
    ((bipyramid i 1)^2 + (bipyramid i 2)^2)
  refine ⟨∑ i,v i,?_,?_⟩
  · apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (inv_nonneg.mpr (h i).le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · refine ⟨0,Finset.mem_univ _,mul_pos (inv_pos.mpr (h 0)) ?_⟩
      norm_num [bipyramid,xyz]
  · unfold moment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold coords stereo torque v
    simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    generalize ⟪bipyramid i,move t bipyramid i⟫ = d
    simp [move,roll_apply,xyz]
    ring

end Sphere.Proofs.M618Work
