import SphereTasks.Part6

/-!
# Moments of the five adjacent edge phases

For frequencies 1 through 4 the sine differences telescope around the ring.
The quintuple-angle identity then gives the remaining moments by recurrence.
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks Real
noncomputable section

def angle (i : Fin 5) (φ : ℝ) :=
  4 * ((i.val : ℝ) * (2*π/5)) + 2 * ((1:ℝ) * (2*π/5)) - 2*φ

def moment (φ : ℝ) (k : ℕ) := ∑ i : Fin 5, cos (angle i φ)^k

theorem cos_five (x : ℝ) : cos (5*x) = 16*cos x^5-20*cos x^3+5*cos x := by
  have h := cos_add_cos (5*x) x
  rw [show (5*x+x)/2 = 3*x by ring,show (5*x-x)/2 = 2*x by ring,
    cos_three_mul,cos_two_mul] at h
  linarith

private theorem cycle (x : ℝ) (k : ℕ) (hk : 0 < k) (hu : k < 5) :
    ∑ i : Fin 5, cos (x-i.val*(2*(k*π/5))) = 0 := by
  let t := (k:ℝ)*π/5
  have ht : 0 < sin t := sin_pos_of_pos_of_lt_pi (by unfold t; positivity)
    (by unfold t; have hk' : (k:ℝ) < 5 := by exact_mod_cast hu
        linarith [mul_lt_mul_of_pos_right hk' pi_pos])
  have hd (y : ℝ) : 2*sin t*cos y = sin (y+t)-sin (y-t) := by
    rw [sin_sub_sin,show (y+t-(y-t))/2 = t by ring,show (y+t+(y-t))/2 = y by ring]
  apply mul_left_cancel₀ (show 2*sin t ≠ 0 by positivity)
  rw [Finset.mul_sum,mul_zero]
  change ∑ i : Fin 5, 2*sin t*cos (x-i.val*(2*t)) = 0
  simp only [hd,Fin.sum_univ_five]
  norm_num
  have hn : sin (x+t-10*t) = sin (x+t) := by
    rw [show x+t-10*t = x+t-k*(2*π) by unfold t; ring,sin_sub_nat_mul_two_pi]
  ring_nf at hn ⊢
  linarith

theorem harmonics_cancel (φ : ℝ) (k : ℕ) (hk : 0 < k) (hu : k < 5) :
    ∑ i : Fin 5, cos (k*angle i φ) = 0 := by
  rw [← cycle (k*(2*(2*π/5)-2*φ)) k hk hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (k:ℝ)*angle i φ = k*(2*(2*π/5)-2*φ)-i.val*(2*(k*π/5)) +
      ((k*i.val:ℕ):ℝ)*(2*π) by unfold angle; push_cast; ring,cos_add_nat_mul_two_pi]

theorem moment_zero (φ : ℝ) : moment φ 0 = 5 := by simp [moment]

theorem moment_one (φ : ℝ) : moment φ 1 = 0 := by
  simpa [moment] using harmonics_cancel φ 1 (by decide) (by decide)

theorem moment_two (φ : ℝ) : moment φ 2 = 5/2 := by
  have h := harmonics_cancel φ 2 (by decide) (by decide)
  norm_num [cos_two_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  unfold moment
  linarith

theorem moment_three (φ : ℝ) : moment φ 3 = 0 := by
  have h := harmonics_cancel φ 3 (by decide) (by decide)
  have h₁ := moment_one φ
  norm_num [cos_three_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  simp only [moment,pow_one] at h₁ ⊢
  linarith

theorem moment_four (φ : ℝ) : moment φ 4 = 15/8 := by
  have h := harmonics_cancel φ 4 (by decide) (by decide)
  have h₂ := moment_two φ
  have ht (x : ℝ) : cos (4*x) = 8*cos x^4-8*cos x^2+1 := by
    rw [show 4*x = 2*(2*x) by ring,cos_two_mul,cos_two_mul]
    ring
  norm_num [ht,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  unfold moment at h₂ ⊢
  linarith

theorem moment_step (φ : ℝ) (k : ℕ) :
    16 * moment φ (k+5) =
      20 * moment φ (k+3) - 5 * moment φ (k+1) + cos (10*φ) * moment φ k := by
  unfold moment
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : 5*angle i φ = ((4*i.val+2:ℕ):ℝ)*(2*π)-10*φ := by
    unfold angle
    push_cast
    ring
  rw [← cos_nat_mul_two_pi_sub (10*φ) (4*i.val+2),← ha,cos_five]
  ring

end
end Sphere.Proofs.M623
