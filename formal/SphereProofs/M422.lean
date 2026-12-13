import SphereTasks.Part4

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private theorem inner_coords (x y : E) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem antiprism_eq (h : ℝ) : antiprism h = squarePair h (Real.pi/4) := by
  funext i
  fin_cases i <;> simp [antiprism, squarePair] <;> congr 2 <;> ring

private theorem square_coords (h θ : ℝ) (hh : 0 ≤ h) :
    squarePair h θ =
      ![xyz (Real.sqrt (1-h)) 0 (Real.sqrt h),
        xyz 0 (Real.sqrt (1-h)) (Real.sqrt h),
        xyz (-Real.sqrt (1-h)) 0 (Real.sqrt h),
        xyz 0 (-Real.sqrt (1-h)) (Real.sqrt h),
        xyz (Real.sqrt (1-h)*Real.cos θ) (Real.sqrt (1-h)*Real.sin θ) (-Real.sqrt h),
        xyz (-Real.sqrt (1-h)*Real.sin θ) (Real.sqrt (1-h)*Real.cos θ) (-Real.sqrt h),
        xyz (-Real.sqrt (1-h)*Real.cos θ) (-Real.sqrt (1-h)*Real.sin θ) (-Real.sqrt h),
        xyz (Real.sqrt (1-h)*Real.sin θ) (-Real.sqrt (1-h)*Real.cos θ) (-Real.sqrt h)] := by
  have hs := Real.sq_sqrt hh
  have h3 : Real.pi * (3/2) = Real.pi + Real.pi/2 := by ring
  have h1 : Real.pi * (2:ℝ)⁻¹ = Real.pi/2 := by ring
  funext i
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [squarePair, polar, xyz, hs, Real.cos_add, Real.sin_add]
  all_goals ring_nf
  all_goals simp [h1, h3, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]

set_option maxHeartbeats 4000000 in
private theorem energy_formula (h θ : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (c : ℝ) :
    Energy (dot (fun t => (c+t)^4)) (squarePair h θ) =
    8 * (c+h)^4 + 4 * (c+2*h-1)^4 +
    4*((c-h+(1-h)*Real.cos θ)^4 + (c-h-(1-h)*Real.cos θ)^4 +
       (c-h+(1-h)*Real.sin θ)^4 + (c-h-(1-h)*Real.sin θ)^4) := by
  have hs : (Real.sqrt h)^2 = h := Real.sq_sqrt hh
  have ht : (Real.sqrt (1-h))^2 = 1-h := Real.sq_sqrt (by linarith)
  rw [square_coords h θ hh]
  simp only [Energy, dot, Finset.sum_filter, inner_coords]
  simp [Fin.sum_univ_succ, Fin.lt_def, -Fin.val_fin_lt, xyz]
  have htrig := Real.sin_sq_add_cos_sq θ
  have hs4 : (Real.sqrt h)^4 = h^2 := by nlinarith [sq_nonneg ((Real.sqrt h)^2 - h)]
  have hs6 : (Real.sqrt h)^6 = h^3 := by calc
    _ = ((Real.sqrt h)^2)^3 := by ring
    _ = _ := by rw [hs]
  have hs8 : (Real.sqrt h)^8 = h^4 := by calc
    _ = ((Real.sqrt h)^2)^4 := by ring
    _ = _ := by rw [hs]
  have ht4 : (Real.sqrt (1-h))^4 = (1-h)^2 := by calc
    _ = ((Real.sqrt (1-h))^2)^2 := by ring
    _ = _ := by rw [ht]
  have ht6 : (Real.sqrt (1-h))^6 = (1-h)^3 := by calc
    _ = ((Real.sqrt (1-h))^2)^3 := by ring
    _ = _ := by rw [ht]
  have ht8 : (Real.sqrt (1-h))^8 = (1-h)^4 := by calc
    _ = ((Real.sqrt (1-h))^2)^4 := by ring
    _ = _ := by rw [ht]
  ring_nf
  simp only [hs, hs4, hs6, hs8, ht, ht4, ht6, ht8]
  have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  have hc4 : Real.cos θ ^ 4 = (1 - Real.sin θ ^ 2)^2 := by
    calc
      _ = (Real.cos θ ^ 2)^2 := by ring
      _ = _ := by rw [hc]
  have hc6 : Real.cos θ ^ 6 = (1 - Real.sin θ ^ 2)^3 := by
    calc
      _ = (Real.cos θ ^ 2)^3 := by ring
      _ = _ := by rw [hc]
  have hc8 : Real.cos θ ^ 8 = (1 - Real.sin θ ^ 2)^4 := by
    calc
      _ = (Real.cos θ ^ 2)^4 := by ring
      _ = _ := by rw [hc]
  simp only [hc, hc4, hc6, hc8]
  ring

private theorem energy_difference (h θ c : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    Energy (dot (fun t => (c+t)^4)) (squarePair h θ) -
      Energy (dot (fun t => (c+t)^4)) (antiprism h) =
        4*(1-h)^4*Real.cos (2*θ)^2 := by
  rw [antiprism_eq, energy_formula h θ hh hh1 c, energy_formula h (Real.pi/4) hh hh1 c]
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four, Real.cos_two_mul]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ht := Real.sin_sq_add_cos_sq θ
  have hs4 : (Real.sqrt 2)^4 = 4 := by nlinarith [sq_nonneg ((Real.sqrt 2)^2 - 2)]
  have hc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
  have hc4 : Real.sin θ ^ 4 = (1 - Real.cos θ ^ 2)^2 := by
    calc
      _ = (Real.sin θ ^ 2)^2 := by ring
      _ = _ := by rw [hc]
  ring_nf
  simp only [hs, hs4, hc, hc4]
  ring

theorem verifiedM422 : M422 := by
  intro h θ hh hh1
  constructor
  · simpa [moment] using energy_difference h θ 0 hh hh1
  · simpa [shiftSum] using energy_difference h θ 1 hh hh1
end Sphere.Proofs
