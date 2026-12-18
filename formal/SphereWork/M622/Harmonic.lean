import SphereWork.M622.Coordinates

/-! # The fifth power sum on the two coordinate rays -/

namespace Sphere.Proofs.M622
open Sphere.Tasks Real
noncomputable section

def phaseCos (i : Fin 5) :=
  Real.cos (4 * ((i.val : ℝ) * (2*π/5)) + 2 * ((1:ℝ) * (2*π/5)))

private theorem phase_table :
    phaseCos 0 = c2 ∧ phaseCos 1 = c1 ∧ phaseCos 2 = 1 ∧
    phaseCos 3 = c1 ∧ phaseCos 4 = c2 := by
  unfold phaseCos
  norm_num only [Fin.val_zero,Fin.val_one,show (2:Fin 5).val = 2 by rfl,
    show (3:Fin 5).val = 3 by rfl,show (4:Fin 5).val = 4 by rfl,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat,one_mul,zero_mul,mul_zero,zero_add]
  refine ⟨cos144,?_,?_,?_,?_⟩
  · rw [show 4*(2*π/5)+2*(2*π/5) = 2*π/5+2*π by ring,cos_add_two_pi,cos72]
  · rw [show 4*(2*(2*π/5))+2*(2*π/5) = 2*π+2*π by ring,cos_add_two_pi,cos_two_pi]
  · rw [show 4*(3*(2*π/5))+2*(2*π/5) = 2*π-2*π/5+2*π+2*π by ring,
      cos_add_two_pi,cos_add_two_pi,cos_two_pi_sub,cos72]
  · rw [show 4*(4*(2*π/5))+2*(2*π/5) = 2*π-2*(2*π/5)+2*π+2*π+2*π by ring,
      cos_add_two_pi,cos_add_two_pi,cos_add_two_pi,cos_two_pi_sub,cos144]

private theorem odd_power_sum (m b : ℝ) :
    (∑ i : Fin 5, (m + b*phaseCos i)^5) - (∑ i : Fin 5, (m - b*phaseCos i)^5) =
      2 * (5*b^5/16) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := phase_table
  have p1 : 2*c2+2*c1+1 = 0 := by unfold c1 c2; ring
  have p3 : 2*c2^3+2*c1^3+1 = 0 := by
    unfold c1 c2
    ring_nf
    rw [r5_sq]
    norm_num
  have p5 : 2*c2^5+2*c1^5+1 = 5/16 := by
    unfold c1 c2
    ring_nf
    rw [show r5^4 = 25 by rw [show 4 = 2*2 by rfl,pow_mul,r5_sq]; norm_num,r5_sq]
    norm_num
  rw [Fin.sum_univ_five,Fin.sum_univ_five,h0,h1,h2,h3,h4]
  linear_combination 10*m^4*b*p1 + 20*m^2*b^3*p3 + 2*b^5*p5

theorem harmonic :
    (∑ i : Fin 5, ringSecond i.val 1 0 ^ 5) -
      (∑ i : Fin 5, ringSecond i.val 1 (π/2) ^ 5) = 2 * (5*(pentAmp 1)^5/16) := by
  have hp (i : Fin 5) : ringSecond i.val 1 0 =
      -Real.sqrt 5 + pentAmp 1 * phaseCos i := by simp [ringSecond,phaseCos]
  have hn (i : Fin 5) : ringSecond i.val 1 (π/2) =
      -Real.sqrt 5 - pentAmp 1 * phaseCos i := by
    simp [ringSecond,phaseCos,show 2*(π/2) = π by ring,cos_sub_pi]
    ring
  simp only [hp,hn]
  exact odd_power_sum _ _

end
end Sphere.Proofs.M622
