import SphereTasks.Part4

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M405Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_sum_fin3]
  simp [xyz]

private lemma polar_inner (s t a c : ℝ) :
    ⟪polar s a, polar t c⟫ =
      Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - t ^ 2) * Real.cos (a - c) + s * t := by
  unfold polar
  rw [inner_xyz, Real.cos_sub]
  ring

private lemma polar_norm {z a : ℝ} (hz : z ^ 2 ≤ 1) : ‖polar z a‖ = 1 := by
  have hsq : ‖polar z a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, polar_inner, sub_self, Real.cos_zero, mul_one,
      ← sq, Real.sq_sqrt (by linarith : 0 ≤ 1 - z ^ 2)]
    ring
  nlinarith [norm_nonneg (polar z a)]

private lemma xyz_north_norm : ‖xyz 0 0 1‖ = 1 := by
  have hsq : ‖xyz 0 0 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_xyz]
    norm_num
  nlinarith [norm_nonneg (xyz 0 0 1)]

private lemma trig_facts :
    Real.cos (Real.pi * (2 / 3)) = -(1 / 2 : ℝ) ∧
    Real.sin (Real.pi * (2 / 3)) = Real.sqrt 3 / 2 ∧
    Real.cos (Real.pi * (4 / 3)) = -(1 / 2 : ℝ) ∧
    Real.sin (Real.pi * (4 / 3)) = -Real.sqrt 3 / 2 ∧
    Real.cos (Real.pi * (5 / 3)) = 1 / 2 ∧
    Real.sin (Real.pi * (5 / 3)) = -Real.sqrt 3 / 2 ∧
    Real.cos (Real.pi * (1 / 3)) = 1 / 2 ∧
    Real.cos (Real.pi * (-1 / 3)) = 1 / 2 ∧
    Real.cos (Real.pi * (-2 / 3)) = -(1 / 2 : ℝ) ∧
    Real.cos (Real.pi * (-4 / 3)) = -(1 / 2 : ℝ) ∧
    Real.cos (Real.pi * (-5 / 3)) = 1 / 2 := by
  have h1 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have h2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have h3 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi + Real.pi / 3 by ring,
      Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have h4 : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi + Real.pi / 3 by ring,
      Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have h5 : Real.cos (Real.pi * (5 / 3)) = 1 / 2 := by
    rw [show Real.pi * (5 / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have h6 : Real.sin (Real.pi * (5 / 3)) = -Real.sqrt 3 / 2 := by
    rw [show Real.pi * (5 / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have h7 : Real.cos (Real.pi * (1 / 3)) = 1 / 2 := by
    rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hn1 : Real.cos (Real.pi * (-1 / 3)) = 1 / 2 := by
    rw [show Real.pi * (-1 / 3 : ℝ) = -(Real.pi / 3) by ring,
      Real.cos_neg, Real.cos_pi_div_three]
  have hn2 : Real.cos (Real.pi * (-2 / 3)) = -(1 / 2 : ℝ) := by
    rw [show Real.pi * (-2 / 3 : ℝ) = -(2 * Real.pi / 3) by ring, Real.cos_neg]
    exact h1
  have hn4 : Real.cos (Real.pi * (-4 / 3)) = -(1 / 2 : ℝ) := by
    rw [show Real.pi * (-4 / 3 : ℝ) = -(4 * Real.pi / 3) by ring, Real.cos_neg]
    exact h3
  have hn5 : Real.cos (Real.pi * (-5 / 3)) = 1 / 2 := by
    rw [show Real.pi * (-5 / 3 : ℝ) = -(Real.pi * (5 / 3)) by ring, Real.cos_neg]
    exact h5
  refine ⟨?_, ?_, ?_, ?_, h5, h6, h7, hn1, hn2, hn4, hn5⟩
  · rw [show Real.pi * (2 / 3 : ℝ) = 2 * Real.pi / 3 by ring]; exact h1
  · rw [show Real.pi * (2 / 3 : ℝ) = 2 * Real.pi / 3 by ring]; exact h2
  · rw [show Real.pi * (4 / 3 : ℝ) = 4 * Real.pi / 3 by ring]; exact h3
  · rw [show Real.pi * (4 / 3 : ℝ) = 4 * Real.pi / 3 by ring]; exact h4

private lemma hparams :
    let x := (-1 + Real.sqrt 7) / 6
    let y := (-1 - Real.sqrt 7) / 6
    x + y = -1 / 3 ∧ x * y = -1 / 6 ∧ x ^ 2 + y ^ 2 = 4 / 9 ∧
      x ^ 2 ≤ 1 ∧ y ^ 2 ≤ 1 := by
  intro x y
  have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hlo : (2 : ℝ) < Real.sqrt 7 := by nlinarith [Real.sqrt_nonneg 7]
  have hhi : Real.sqrt 7 < 3 := by nlinarith [Real.sqrt_nonneg 7]
  dsimp [x, y]
  refine ⟨by ring, by nlinarith [hs], by nlinarith [hs], ?_, ?_⟩
  · nlinarith [sq_nonneg (Real.sqrt 7 + 1)]
  · nlinarith [sq_nonneg (Real.sqrt 7 - 1)]

private lemma ring7_unit : UnitPoints ring7 := by
  intro i
  obtain ⟨_, _, _, hxle, hyle⟩ := hparams
  simp only [ring7, triangles7]
  fin_cases i
  · simpa using xyz_north_norm
  · apply polar_norm; simpa using hxle
  · apply polar_norm; simpa using hxle
  · apply polar_norm; simpa using hxle
  · apply polar_norm; simpa using hyle
  · apply polar_norm; simpa using hyle
  · apply polar_norm; simpa using hyle

private lemma ring7_centered : Centered ring7 := by
  obtain ⟨hc2, hs2, hc4, hs4, hc5, hs5, hc1, hcn1, hcn2, hcn4, hcn5⟩ := trig_facts
  ext a
  fin_cases a <;>
    simp [ring7, triangles7, polar, xyz, Fin.sum_univ_seven,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
  all_goals ring_nf
  all_goals simp [hc2, hs2, hc4, hs4, hc5, hs5, hc1, Real.cos_pi, Real.sin_pi]
  all_goals ring

private lemma ring7_design2 : IsDesign2 ring7 := by
  obtain ⟨hc2, hs2, hc4, hs4, hc5, hs5, hc1, hcn1, hcn2, hcn4, hcn5⟩ := trig_facts
  refine ⟨ring7_centered, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [ring7, triangles7, polar, xyz, Fin.sum_univ_seven,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
  all_goals ring_nf
  all_goals simp [hc2, hs2, hc4, hs4, hc5, hs5, hc1, hcn1, hcn2, hcn4, hcn5, Real.cos_pi]
  all_goals ring_nf
  all_goals
    have hA : 0 ≤ (7 : ℝ) / 9 + Real.sqrt 7 * (1 / 18) := by positivity
    have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ (7 : ℝ) / 9 + Real.sqrt 7 * (-1 / 18) := by
      nlinarith [Real.sqrt_nonneg 7, hs7]
    simp only [Real.sq_sqrt hA, Real.sq_sqrt hB,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring

private lemma ring7_design : design7 ring7 := ⟨ring7_unit, ring7_design2⟩

private noncomputable def q8coords (r z d : ℝ) : Fin 8 → E :=
  ![xyz r 0 z, xyz 0 r z, xyz (-r) 0 z, xyz 0 (-r) z,
    xyz d d (-z), xyz (-d) d (-z), xyz (-d) (-d) (-z), xyz d (-d) (-z)]

private lemma q8coords_centered (r z d : ℝ) : Centered (q8coords r z d) := by
  ext a
  fin_cases a <;>
    simp [Centered, q8coords, xyz, Fin.sum_univ_eight]

private lemma q8coords_design2 (r z d : ℝ) (hr : r ^ 2 = 2 / 3)
    (hz : z ^ 2 = 1 / 3) (hd : d ^ 2 = 1 / 3) :
    ∀ a b : Fin 3,
      (∑ i : Fin 8, (q8coords r z d i) a * (q8coords r z d i) b) =
        if a = b then (8 : ℝ) / 3 else 0 := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [q8coords, xyz, Fin.sum_univ_eight]
  all_goals ring_nf
  all_goals try simp only [hr, hz, hd]
  all_goals ring

private lemma q8coords_design3 (r z d : ℝ) (hr : r ^ 2 = 2 / 3)
    (hz : z ^ 2 = 1 / 3) (hd : d ^ 2 = 1 / 3) :
    ∀ a b c : Fin 3,
      (∑ i : Fin 8, (q8coords r z d i) a * (q8coords r z d i) b *
        (q8coords r z d i) c) = 0 := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [q8coords, xyz, Fin.sum_univ_eight]
  all_goals ring_nf
  all_goals try simp only [hr, hd]
  all_goals ring

private lemma triangles7_energy (f : ℝ → ℝ) {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    Energy (dot f) (triangles7 a b (Real.pi / 3)) = ringEnergy f a b := by
  obtain ⟨hc2, hs2, hc4, hs4, hc5, hs5, hc1, hcn1, hcn2, hcn4, hcn5⟩ := trig_facts
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hb2 : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  unfold Energy dot ringEnergy
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  norm_num
  simp only [triangles7, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
  norm_num
  simp only [polar_inner]
  simp only [polar]
  simp only [inner_xyz]
  ring_nf
  simp only [Real.sq_sqrt ha2, Real.sq_sqrt hb2, Real.cos_neg,
    hc2, hc4, hc1, hc5, hcn1, hcn2, hcn4, hcn5, Real.cos_pi]
  ring_nf

/-- The four inner products in the order used by `squareEnergy`. -/
private noncomputable def c₁ (h : ℝ) : ℝ := h
private noncomputable def c₂ (h : ℝ) : ℝ := 2 * h - 1
private noncomputable def c₃ (h : ℝ) : ℝ := -h + (1 - h) * (Real.sqrt 2 / 2)
private noncomputable def c₄ (h : ℝ) : ℝ := -h - (1 - h) * (Real.sqrt 2 / 2)

private noncomputable def explicitAntiprism (h : ℝ) : Points 8 :=
  let r := Real.sqrt (1 - h)
  let d := r * (Real.sqrt 2 / 2)
  let z := Real.sqrt h
  ![xyz r 0 z, xyz 0 r z, xyz (-r) 0 z, xyz 0 (-r) z,
    xyz d d (-z), xyz (-d) d (-z), xyz (-d) (-d) (-z), xyz d (-d) (-z)]

private lemma antiprism_eq_explicit {h : ℝ} (hh0 : 0 ≤ h) :
    antiprism h = explicitAntiprism h := by
  have hs : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hns : (-Real.sqrt h) ^ 2 = h := by rw [neg_sq, hs]
  have hp2 : Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 := by ring
  have hp3 : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  have h14 : Real.pi / 2 + Real.pi / 4 = Real.pi / 4 + Real.pi / 2 := by ring
  have h24 : (2 : ℝ) * (Real.pi / 2) + Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  have h34 : (3 : ℝ) * (Real.pi / 2) + Real.pi / 4 = (Real.pi / 4 + Real.pi / 2) + Real.pi := by ring
  funext i
  fin_cases i <;>
    simp only [antiprism, explicitAntiprism, polar]
  · norm_num [hs, hp2]
  · norm_num [hs, hp2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · norm_num [hs]
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
    simp
  · norm_num [hs]
    rw [hp3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  · norm_num [hns, Real.cos_pi_div_four, Real.sin_pi_div_four]
  · norm_num [hns]
    rw [h14, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h24, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h34, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp

private lemma qEight_eq_coords :
    qEight = q8coords (Real.sqrt (1 - (1 : ℝ) / 3)) (Real.sqrt ((1 : ℝ) / 3))
      (Real.sqrt (1 - (1 : ℝ) / 3) * (Real.sqrt 2 / 2)) := by
  unfold qEight
  rw [antiprism_eq_explicit (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  rfl

private lemma qEight_design3 : Design3 qEight := by
  let r : ℝ := Real.sqrt (1 - (1 : ℝ) / 3)
  let z : ℝ := Real.sqrt ((1 : ℝ) / 3)
  let d : ℝ := r * (Real.sqrt 2 / 2)
  have hr : r ^ 2 = 2 / 3 := by
    dsimp [r]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hz : z ^ 2 = 1 / 3 := by
    dsimp [z]
    exact Real.sq_sqrt (by norm_num)
  have hd : d ^ 2 = 1 / 3 := by
    dsimp [d]
    rw [mul_pow, hr, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hEq : qEight = q8coords r z d := by
    dsimp [r, z, d]
    exact qEight_eq_coords
  rw [hEq]
  exact ⟨⟨q8coords_centered r z d, q8coords_design2 r z d hr hz hd⟩,
    q8coords_design3 r z d hr hz hd⟩

private lemma antiprism_unit {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (i : Fin 8) :
    ‖antiprism h i‖ = 1 := by
  rw [antiprism_eq_explicit hh0]
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : ‖explicitAntiprism h i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]
    fin_cases i <;>
      simp [explicitAntiprism, xyz] <;>
      nlinarith [hh, hr, hs2]
  nlinarith [norm_nonneg (explicitAntiprism h i)]

private lemma sqrt2_bounds : 0 < Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 1 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact ⟨by positivity, by linarith⟩

private lemma antiprism_pairs {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (f : ℝ → ℝ) :
    Energy (dot f) (antiprism h) =
      8 * f (c₁ h) + 4 * f (c₂ h) + 8 * f (c₃ h) + 8 * f (c₄ h) := by
  rw [antiprism_eq_explicit hh0]
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Energy, dot, Finset.sum_filter, Fin.sum_univ_eight, Fin.lt_def]
  norm_num
  simp only [explicitAntiprism, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, inner_xyz]
  ring_nf
  simp only [hh, hr, hs2]
  have e2a : -(1 - h) + h = c₂ h := by unfold c₂; ring
  have e2b : (1 - h) * 2 * (-1 / 2) + h = c₂ h := by unfold c₂; ring
  have e3 : (1 - h) * Real.sqrt 2 * (1 / 2) - h = c₃ h := by unfold c₃; ring
  have e4 : (1 - h) * Real.sqrt 2 * (-1 / 2) - h = c₄ h := by unfold c₄; ring
  rw [e2a, e2b, e3, e4]
  unfold c₁
  ring

private lemma antiprism_energy {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (f : ℝ → ℝ) :
    Energy (dot f) (antiprism h) = squareEnergy f h := by
  rw [antiprism_pairs hh0 hh1]
  have hdiv : (1 - h) * (Real.sqrt 2 / 2) = (1 - h) / Real.sqrt 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  unfold squareEnergy c₁ c₂ c₃ c₄
  rw [hdiv]

private lemma c_lt_one {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1) :
    c₁ h < 1 ∧ c₂ h < 1 ∧ c₃ h < 1 ∧ c₄ h < 1 := by
  obtain ⟨hs2_pos, hs2_lt⟩ := sqrt2_bounds
  refine ⟨hh1, ?_, ?_, ?_⟩
  · unfold c₂; linarith
  · unfold c₃; nlinarith
  · unfold c₄; nlinarith

private lemma explicit_pair_lt_one {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {i j : Fin 8} (hij : i < j) : ⟪explicitAntiprism h i, explicitAntiprism h j⟫ < 1 := by
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0.le
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1.le)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := c_lt_one hh0.le hh1
  simp only [c₁, c₂, c₃, c₄] at hc1 hc2 hc3 hc4
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | (simp [explicitAntiprism, inner_xyz];
       ring_nf;
       simp only [hh, hr, hs2];
       nlinarith [hc1, hc2, hc3, hc4])

private lemma antiprism_config {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    Configuration (antiprism h) := by
  have hunit := antiprism_unit hh0.le hh1.le
  refine ⟨?_, hunit⟩
  intro i j he
  by_contra hne
  have hlt : ⟪antiprism h i, antiprism h j⟫ < 1 := by
    rw [antiprism_eq_explicit hh0.le]
    rcases lt_trichotomy i j with hij | heq | hji
    · exact explicit_pair_lt_one hh0 hh1 hij
    · exact (hne heq).elim
    · rw [real_inner_comm]
      exact explicit_pair_lt_one hh0 hh1 hji
  rw [he, real_inner_self_eq_norm_sq, hunit j, one_pow] at hlt
  exact lt_irrefl (1 : ℝ) hlt

private lemma qEight_config : Configuration qEight := by
  unfold qEight
  exact antiprism_config (by norm_num) (by norm_num)

private lemma cross_bound {h : ℝ} (hmin : sqMin ≤ h) :
    (1 - h) * (Real.sqrt 2 / 2) ≤ 2 * h := by
  have hden : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  have hmul : 1 ≤ h * (1 + 2 * Real.sqrt 2) := by
    unfold sqMin at hmin
    exact (div_le_iff₀ hden).mp hmin
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2n : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

private lemma explicit_pair_le {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hmin : sqMin ≤ h) {i j : Fin 8} (hij : i < j) :
    ⟪explicitAntiprism h i, explicitAntiprism h j⟫ ≤ h := by
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0.le
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1.le)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcross := cross_bound hmin
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | (simp [explicitAntiprism, inner_xyz];
       ring_nf;
       simp only [hh, hr, hs2];
       nlinarith [hcross, hh0, hh1, Real.sqrt_nonneg 2])

private lemma antiprism_maxEq {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hmin : sqMin ≤ h) : MaxEq (antiprism h) h := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    rw [antiprism_eq_explicit hh0.le]
    exact explicit_pair_le hh0 hh1 hmin hij
  · refine ⟨0, 1, by decide, ?_⟩
    simp only [antiprism_eq_explicit hh0.le]
    have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0.le
    have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1.le)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp [explicitAntiprism, inner_xyz]
    ring_nf
    exact hh.symm

end M405Work

open M405Work

theorem verifiedM405 : M405 := by
  refine ⟨ring7_design, qEight_config, qEight_design3, ?_, ?_⟩
  · intro f a b ha hb
    exact triangles7_energy f ha hb
  · intro h hh0 hh1
    exact ⟨antiprism_config hh0 hh1, antiprism_energy hh0.le hh1.le,
      antiprism_maxEq hh0 hh1⟩

end Sphere.Proofs
