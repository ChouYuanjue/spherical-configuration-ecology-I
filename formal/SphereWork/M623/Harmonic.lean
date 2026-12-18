import SphereWork.M623.Moments

/-! # The second difference of the tenth power sum -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Real
noncomputable section

private theorem moment_five (φ : ℝ) :
    moment φ 5 = 5/16*cos (10*φ) := by
  have h := moment_step φ 0
  norm_num only [Nat.reduceAdd,moment_three,moment_one,moment_zero] at h
  linarith

private theorem moment_six (φ : ℝ) :
    moment φ 6 = 25/16 := by
  have h := moment_step φ 1
  norm_num only [Nat.reduceAdd,moment_four,moment_two,moment_one] at h
  linarith

private theorem moment_seven (φ : ℝ) :
    moment φ 7 = 35/64*cos (10*φ) := by
  have h := moment_step φ 2
  norm_num only [Nat.reduceAdd,moment_five,moment_three,moment_two] at h
  linarith

private theorem moment_eight (φ : ℝ) :
    moment φ 8 = 175/128 := by
  have h := moment_step φ 3
  norm_num only [Nat.reduceAdd,moment_six,moment_four,moment_three] at h
  linarith

private theorem moment_nine (φ : ℝ) :
    moment φ 9 = 45/64*cos (10*φ) := by
  have h := moment_step φ 4
  norm_num only [Nat.reduceAdd,moment_seven,moment_five,moment_four] at h
  linarith

private theorem moment_ten (φ : ℝ) :
    moment φ 10 = 625/512 + 5/256*cos (10*φ)^2 := by
  have h := moment_step φ 5
  norm_num only [Nat.reduceAdd,moment_eight,moment_six,moment_five] at h
  linarith

private theorem powers (φ m b : ℝ) :
    ∑ i : Fin 5, (m + b*cos (angle i φ))^10 =
      (m^10*moment φ 0 +
        10*m^9*b*moment φ 1 +
        45*m^8*b^2*moment φ 2 +
        120*m^7*b^3*moment φ 3 +
        210*m^6*b^4*moment φ 4 +
        252*m^5*b^5*moment φ 5 +
        210*m^4*b^6*moment φ 6 +
        120*m^3*b^7*moment φ 7 +
        45*m^2*b^8*moment φ 8 +
        10*m*b^9*moment φ 9 +
        b^10*moment φ 10) := by
  simp only [moment,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem pos_phase : cos (10*0) = 1 := by simp

theorem neg_phase : cos (10*(π/2)) = -1 := by
  rw [show 10*(π/2) = π+2*π+2*π by ring,cos_add_two_pi,cos_add_two_pi,cos_pi]

theorem mid_phase : cos (10*(π/20)) = 0 := by
  rw [show 10*(π/20) = π/2 by ring,cos_pi_div_two]

theorem harmonic :
    (∑ i : Fin 5, ringSecond i.val 1 0 ^ 10) +
      (∑ i : Fin 5, ringSecond i.val 1 (π/2) ^ 10) -
      2*(∑ i : Fin 5, ringSecond i.val 1 (π/20) ^ 10) =
        4 * (5*(pentAmp 1)^10/512) := by
  have hp (i : Fin 5) (φ : ℝ) : ringSecond i.val 1 φ =
      -Real.sqrt 5 + pentAmp 1 * cos (angle i φ) := by simp [ringSecond,angle]
  simp only [hp,powers,moment_zero,moment_one,moment_two,moment_three,moment_four,
    moment_five,moment_six,moment_seven,moment_eight,moment_nine,moment_ten,
    pos_phase,neg_phase,mid_phase]
  ring

end
end Sphere.Proofs.M623
