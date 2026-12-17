import SphereTasks.Part1B
import SphereTasks.Part3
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

private theorem antiprism_coords (h : ℝ) (hh : 0 ≤ h) :
    antiprism h =
      ![xyz (Real.sqrt (1-h)) 0 (Real.sqrt h),
        xyz 0 (Real.sqrt (1-h)) (Real.sqrt h),
        xyz (-Real.sqrt (1-h)) 0 (Real.sqrt h),
        xyz 0 (-Real.sqrt (1-h)) (Real.sqrt h),
        xyz (Real.sqrt (1-h)*(Real.sqrt 2/2)) (Real.sqrt (1-h)*(Real.sqrt 2/2)) (-Real.sqrt h),
        xyz (-(Real.sqrt (1-h)*(Real.sqrt 2/2))) (Real.sqrt (1-h)*(Real.sqrt 2/2)) (-Real.sqrt h),
        xyz (-(Real.sqrt (1-h)*(Real.sqrt 2/2))) (-(Real.sqrt (1-h)*(Real.sqrt 2/2))) (-Real.sqrt h),
        xyz (Real.sqrt (1-h)*(Real.sqrt 2/2)) (-(Real.sqrt (1-h)*(Real.sqrt 2/2))) (-Real.sqrt h)] := by
  rw [antiprism_eq, square_coords h (Real.pi/4) hh]
  simp only [Real.cos_pi_div_four, Real.sin_pi_div_four]
  funext i
  fin_cases i <;> ext j <;> fin_cases j <;> simp [xyz]

private theorem antiprism_centered (h : ℝ) (hh : 0 ≤ h) :
    Centered (antiprism h) := by
  unfold Centered
  rw [antiprism_coords h hh]
  ext j
  fin_cases j <;>
    simp [Fin.sum_univ_succ, xyz]

private theorem antiprism_thirdZero (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    thirdZero (antiprism h) := by
  unfold thirdZero
  rw [antiprism_coords h hh]
  intro a b c
  have hs : (Real.sqrt h)^2 = h := Real.sq_sqrt hh
  have hr : (Real.sqrt (1-h))^2 = 1-h := Real.sq_sqrt (by linarith)
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Fin.sum_univ_succ, xyz]
  all_goals (ring_nf; simp only [hr, h2]; ring)

private theorem antiprism_frameError (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    frameError (antiprism h) = 96*(1/3-h)^2 := by
  unfold frameError
  rw [antiprism_coords h hh]
  have hs : (Real.sqrt h)^2 = h := Real.sq_sqrt hh
  have hr : (Real.sqrt (1-h))^2 = 1-h := Real.sq_sqrt (by linarith)
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4 : (Real.sqrt h)^4 = h^2 := by
    calc (Real.sqrt h)^4 = ((Real.sqrt h)^2)^2 := by ring
      _ = h^2 := by rw [hs]
  have hr4 : (Real.sqrt (1-h))^4 = (1-h)^2 := by
    calc (Real.sqrt (1-h))^4 = ((Real.sqrt (1-h))^2)^2 := by ring
      _ = (1-h)^2 := by rw [hr]
  have h24 : (Real.sqrt 2)^4 = 4 := by
    calc (Real.sqrt 2)^4 = ((Real.sqrt 2)^2)^2 := by ring
      _ = 4 := by rw [h2]; norm_num
  simp only [Fin.sum_univ_three]
  simp [Fin.sum_univ_succ, xyz]
  ring_nf
  rw [hs4, hr4, h24]
  ring_nf
  rw [hs, hr, h2]
  ring

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := by
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private lemma sqrt2_four : Real.sqrt 2 ^ 4 = 4 := by
  calc (Real.sqrt 2)^4 = ((Real.sqrt 2)^2)^2 := by ring
    _ = 4 := by rw [sqrt2_sq]; norm_num

private lemma squareEnergy_fourth (h : ℝ) :
    squareEnergy (fun t => t^4) h = fourthRaw h := by
  unfold squareEnergy fourthRaw
  have hsne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsne]
  ring_nf
  rw [sqrt2_four, sqrt2_sq]
  ring

private lemma squareEnergy_shift (h : ℝ) :
    squareEnergy (fun t => (1+t)^4) h = 36 + fourthShift h := by
  unfold squareEnergy fourthShift fourthRaw
  have hsne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsne]
  ring_nf
  rw [sqrt2_four, sqrt2_sq]
  ring

private lemma sqMin_pos : 0 < sqMin := by
  unfold sqMin
  have h : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  positivity

private lemma antiprism_moment4 (hM405 : M405) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    moment (antiprism h) 4 = fourthRaw h := by
  have hE := (hM405.2.2.2.2 h hh0 hh1).2.1 (fun t : ℝ => t^4)
  change Energy (dot (fun t : ℝ => t^4)) (antiprism h) = fourthRaw h
  rw [hE, squareEnergy_fourth]

private lemma antiprism_shiftSum4 (hM405 : M405) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    shiftSum (antiprism h) 4 = 36 + fourthShift h := by
  have hE := (hM405.2.2.2.2 h hh0 hh1).2.1 (fun t : ℝ => (1+t)^4)
  change Energy (dot (fun t : ℝ => (1+t)^4)) (antiprism h) = 36 + fourthShift h
  rw [hE, squareEnergy_shift]

private lemma fourthSlope_strictMono : StrictMono fourthSlope := by
  intro x y hxy
  unfold fourthSlope
  have hdiff : 560*y^3-720*y^2+912*y-240 - (560*x^3-720*x^2+912*x-240)
      = (y-x)*(560*x^2+560*x*y+560*y^2-720*x-720*y+912) := by ring
  rw [← sub_pos, hdiff]
  have hx : 0 < 560*x^2+560*x*y+560*y^2-720*x-720*y+912 := by
    nlinarith [sq_nonneg (x+y-6/7), sq_nonneg (y-x)]
  exact mul_pos (sub_pos.mpr hxy) hx

private lemma fourthSlope_continuous : Continuous fourthSlope := by
  unfold fourthSlope; fun_prop

private lemma fourthSlope_root_exists :
    ∃ c : ℝ, fourthSlope c = 0 ∧ (13/40:ℝ) < c ∧ c < (163/500:ℝ) := by
  have hcont : ContinuousOn fourthSlope (Set.Icc (13/40:ℝ) (163/500:ℝ)) :=
    fourthSlope_continuous.continuousOn
  have hmem : (0:ℝ) ∈ Set.Icc (fourthSlope (13/40)) (fourthSlope (163/500)) := by
    unfold fourthSlope; norm_num
  have himg := intermediate_value_Icc (by norm_num : (13/40:ℝ) ≤ 163/500) hcont hmem
  rcases himg with ⟨c, hcIcc, hc0⟩
  rcases hcIcc with ⟨hcge, hcle⟩
  refine ⟨c, hc0, ?_, ?_⟩
  · rcases lt_or_eq_of_le hcge with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq] at hc0
      norm_num [fourthSlope] at hc0
  · rcases lt_or_eq_of_le hcle with hlt | heq
    · exact hlt
    · exfalso
      rw [heq] at hc0
      norm_num [fourthSlope] at hc0

theorem verifiedM416 (hM405 : M405) : M416 := by
  obtain ⟨c, hc0, hclo, hchi⟩ := fourthSlope_root_exists
  have hmono := fourthSlope_strictMono
  have hroot : ∃! h : ℝ, fourthSlope h = 0 := by
    refine ⟨c, hc0, ?_⟩
    intro y hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono hlt; linarith
    · have := hmono hgt; linarith
  have hbounds : ∀ h, fourthSlope h = 0 → (0.325:ℝ) < h ∧ h < 0.326 := by
    intro h hh
    have hc_eq : h = c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hmono hlt; linarith
      · have := hmono hgt; linarith
    rw [hc_eq]
    have hlo : (0.325:ℝ) < c := by
      have : (0.325:ℝ) = 13/40 := by norm_num
      rw [this]; exact hclo
    have hhi : c < (0.326:ℝ) := by
      have : (0.326:ℝ) = 163/500 := by norm_num
      rw [this]; exact hchi
    exact ⟨hlo, hhi⟩
  refine ⟨hroot, hbounds, hmono, ?_⟩
  intro h hsq hle
  have hpos : 0 < h := lt_of_lt_of_le sqMin_pos hsq
  have hlt1 : h < 1 := by linarith
  have hle1 : h ≤ 1 := by linarith
  have hnonneg : 0 ≤ h := le_of_lt hpos
  refine ⟨antiprism_centered h hnonneg, antiprism_thirdZero h hnonneg hle1,
    antiprism_frameError h hnonneg hle1, antiprism_moment4 hM405 hpos hlt1,
    antiprism_shiftSum4 hM405 hpos hlt1⟩

end Sphere.Proofs
