import SphereTasks.Part5
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace BigOperators Topology

namespace M558Work

-- The four inner products and their energy derivative are adapted from
-- SphereProofs/M592.lean (revision 780a844, CC BY-NC 4.0).
private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_sum_fin3]
  simp [xyz]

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
  have h1 : h < 1 := hc1
  have h2 : 2 * h - 1 < 1 := hc2
  have h3 : -h + (1 - h) * (Real.sqrt 2 / 2) < 1 := hc3
  have h4 : -h - (1 - h) * (Real.sqrt 2 / 2) < 1 := hc4
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | (simp [explicitAntiprism, inner_xyz];
       ring_nf;
       simp only [hh, hr, hs2];
       nlinarith [h1, h2, h3, h4])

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

private noncomputable def gR (p t : ℝ) : ℝ := (1 - t) ^ (-p - 1)

private lemma rieszNormal_hasDerivAt {p t : ℝ} (hp : 0 ≤ p) (ht : t < 1) :
    HasDerivAt (rieszNormal p) (gR p t) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  by_cases hp0 : p = 0
  · subst hp0
    have heq : rieszNormal 0 = fun x => -Real.log (1 - x) := by
      ext x; simp [rieszNormal]
    rw [heq]
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      (hasDerivAt_id' t).const_sub 1
    have hlog := (hsub.log h1t.ne').neg
    convert hlog using 1
    simp only [gR, neg_zero, zero_sub]
    rw [Real.rpow_neg_one]
    ring
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have heq : rieszNormal p = fun x => ((1 - x) ^ (-p) - 1) / p := by
      ext x; simp [rieszNormal, hp0]
    rw [heq]
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      (hasDerivAt_id' t).const_sub 1
    have hrp : HasDerivAt (fun x : ℝ => ((1 - x) ^ (-p) - 1) / p)
        (((-1) * (-p) * (1 - t) ^ (-p - 1)) / p) t :=
      ((hsub.rpow_const (Or.inl h1t.ne')).sub_const 1).div_const p
    convert hrp using 1
    simp only [gR]
    field_simp [hp_pos.ne']

private lemma gR_lt {p x y : ℝ} (hp : 0 ≤ p) (hx : x < 1) (hy : y < 1) (hxy : x < y) :
    gR p x < gR p y := by
  have hx' : 0 < 1 - x := sub_pos.mpr hx
  have hy' : 0 < 1 - y := sub_pos.mpr hy
  have hyx : 1 - y < 1 - x := by linarith
  have hp1 : 0 < p + 1 := by linarith
  have hpow : (1 - y) ^ (p + 1) < (1 - x) ^ (p + 1) := Real.rpow_lt_rpow hy'.le hyx hp1
  have hpos_y : 0 < (1 - y) ^ (p + 1) := Real.rpow_pos_of_pos hy' (p + 1)
  simp only [gR, show -p - 1 = -(p + 1) by ring, Real.rpow_neg hx'.le, Real.rpow_neg hy'.le]
  exact inv_strictAnti₀ hpos_y hpow

private noncomputable def E₀ (p h : ℝ) : ℝ :=
  8 * rieszNormal p (c₁ h) + 4 * rieszNormal p (c₂ h) +
    8 * rieszNormal p (c₃ h) + 8 * rieszNormal p (c₄ h)

private noncomputable def D₀ (p h : ℝ) : ℝ :=
  gR p (c₁ h) + gR p (c₂ h) - (1 + Real.sqrt 2 / 2) * gR p (c₃ h) -
    (1 - Real.sqrt 2 / 2) * gR p (c₄ h)

private lemma E₀_hasDerivAt {p h : ℝ} (hp : 0 ≤ p) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    HasDerivAt (E₀ p) (8 * D₀ p h) h := by
  obtain ⟨hc1_lt, hc2_lt, hc3_lt, hc4_lt⟩ := c_lt_one hh0 hh1
  have d1 : HasDerivAt c₁ 1 h := by unfold c₁; exact hasDerivAt_id h
  have d2 : HasDerivAt c₂ 2 h := by
    unfold c₂
    simpa using ((hasDerivAt_id' h).const_mul 2).sub_const 1
  have d3 : HasDerivAt c₃ (-(1 + Real.sqrt 2 / 2)) h := by
    unfold c₃
    have hc : HasDerivAt (fun x : ℝ => -x + (1 - x) * (Real.sqrt 2 / 2))
        (-1 + (-1) * (Real.sqrt 2 / 2)) h :=
      (hasDerivAt_id' h).neg.add (((hasDerivAt_id' h).const_sub 1).mul_const _)
    convert hc using 1
    ring
  have d4 : HasDerivAt c₄ (-(1 - Real.sqrt 2 / 2)) h := by
    unfold c₄
    have hc : HasDerivAt (fun x : ℝ => -x - (1 - x) * (Real.sqrt 2 / 2))
        (-1 - (-1) * (Real.sqrt 2 / 2)) h :=
      (hasDerivAt_id' h).neg.sub (((hasDerivAt_id' h).const_sub 1).mul_const _)
    convert hc using 1
    ring
  have hE : HasDerivAt (E₀ p)
      (8 * (gR p (c₁ h) * 1) + 4 * (gR p (c₂ h) * 2) +
        8 * (gR p (c₃ h) * -(1 + Real.sqrt 2 / 2)) +
        8 * (gR p (c₄ h) * -(1 - Real.sqrt 2 / 2))) h := by
    unfold E₀
    exact ((((rieszNormal_hasDerivAt hp hc1_lt).comp h d1).const_mul 8).add
      (((rieszNormal_hasDerivAt hp hc2_lt).comp h d2).const_mul 4)).add
      (((rieszNormal_hasDerivAt hp hc3_lt).comp h d3).const_mul 8) |>.add
      (((rieszNormal_hasDerivAt hp hc4_lt).comp h d4).const_mul 8)
  convert hE using 1
  unfold D₀
  ring

private lemma D₀_strictMono {p : ℝ} (hp : 0 ≤ p) : StrictMonoOn (D₀ p) (Set.Ico 0 1) := by
  obtain ⟨hs2_pos, hs2_lt⟩ := sqrt2_bounds
  have hk1 : 0 < 1 + Real.sqrt 2 / 2 := by linarith
  have hk2 : 0 < 1 - Real.sqrt 2 / 2 := by linarith
  intro a ha b hb hab
  obtain ⟨ha1, ha2, ha3, ha4⟩ := c_lt_one ha.1 ha.2
  obtain ⟨hb1, hb2, hb3, hb4⟩ := c_lt_one hb.1 hb.2
  have g1 : gR p (c₁ a) < gR p (c₁ b) := gR_lt hp ha1 hb1 hab
  have g2 : gR p (c₂ a) < gR p (c₂ b) := gR_lt hp ha2 hb2 (by unfold c₂; linarith)
  have hc3_lt : c₃ b < c₃ a := by unfold c₃; nlinarith
  have hc4_lt : c₄ b < c₄ a := by unfold c₄; nlinarith
  have g3 : gR p (c₃ b) < gR p (c₃ a) := gR_lt hp hb3 ha3 hc3_lt
  have g4 : gR p (c₄ b) < gR p (c₄ a) := gR_lt hp hb4 ha4 hc4_lt
  unfold D₀
  nlinarith [g1, g2, mul_lt_mul_of_pos_left g3 hk1, mul_lt_mul_of_pos_left g4 hk2]

private lemma log_height {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (he : D₀ 0 x = 0) : x = logHeight := by
  obtain ⟨_, _, hb, hc⟩ := c_lt_one hx.1.le hx.2
  let a := 1 - x
  let b := 1 - c₃ x
  let c := 1 - c₄ x
  let k := Real.sqrt 2 / 2
  have ha' : 0 < a := sub_pos.mpr hx.2
  have hb' : 0 < b := sub_pos.mpr hb
  have hc' : 0 < c := sub_pos.mpr hc
  have h2 : 1 - c₂ x = 2 * a := by unfold c₂ a; ring
  simp only [D₀, gR, neg_zero, zero_sub, Real.rpow_neg_one, h2] at he
  change a⁻¹ + (2*a)⁻¹ - (1+k) * b⁻¹ - (1-k) * c⁻¹ = 0 at he
  have hpoly : 3*b*c - 2*a*(1+k)*c - 2*a*(1-k)*b = 0 := by
    calc
      _ = 2*a*b*c * (a⁻¹ + (2*a)⁻¹ - (1+k) * b⁻¹ - (1-k) * c⁻¹) := by
        field_simp
        ring
      _ = 0 := by rw [he, mul_zero]
  have hsq : 7*x^2 + 26*x - 9 = 0 := by
    dsimp [a, b, c, c₃, c₄, k] at hpoly
    linear_combination 2 * hpoly + 7/2 * (1-x)^2 * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hlog : 7*logHeight^2 + 26*logHeight - 9 = 0 := by
    unfold logHeight
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 58 by norm_num)]
  have hpos : 0 < logHeight := by
    unfold logHeight
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 58 by norm_num), Real.sqrt_nonneg 58]
  have hprod : (x - logHeight) * (7*(x + logHeight) + 26) = 0 := by
    linear_combination hsq - hlog
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
    (by have := hx.1; positivity))

private lemma continuous_scale {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (fun p => D₀ p x) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c_lt_one hx.1.le hx.2
  have hg : ∀ t : ℝ, t < 1 → Continuous (fun p => gR p t) := by
    intro t ht
    exact continuous_const.rpow (continuous_id.neg.sub continuous_const)
      (fun _ => Or.inl (sub_pos.mpr ht).ne')
  exact (((hg _ h₁).add (hg _ h₂)).sub (continuous_const.mul (hg _ h₃))).sub
    (continuous_const.mul (hg _ h₄))

-- A strictly increasing height derivative identifies both ordinary and limiting roots.
private lemma squeeze_root {h : ℝ → ℝ}
    (hr : ∀ p, 0 ≤ p → h p ∈ Set.Ioo (0 : ℝ) 1 ∧ D₀ p (h p) = 0)
    {l : Filter ℝ} {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hp : ∀ᶠ p in l, 0 ≤ p)
    (hlo : ∀ x ∈ Set.Ioo (0 : ℝ) y, ∀ᶠ p in l, D₀ p x < 0)
    (hhi : ∀ x ∈ Set.Ioo y 1, ∀ᶠ p in l, 0 < D₀ p x) :
    Tendsto h l (𝓝 y) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    by_cases hx0 : 0 < x
    · filter_upwards [hp, hlo x ⟨hx0, hx⟩] with p hp' hx'
      obtain ⟨⟨h₀, h₁⟩, he⟩ := hr p hp'
      exact ((D₀_strictMono hp').lt_iff_lt ⟨hx0.le, hx.trans hy.2⟩
        ⟨h₀.le,h₁⟩).mp (hx'.trans_eq he.symm)
    · exact hp.mono fun p hp' => (le_of_not_gt hx0).trans_lt (hr p hp').1.1
  · intro x hx
    by_cases hx1 : x < 1
    · filter_upwards [hp, hhi x ⟨hx, hx1⟩] with p hp' hx'
      obtain ⟨⟨h₀, h₁⟩, he⟩ := hr p hp'
      exact ((D₀_strictMono hp').lt_iff_lt ⟨h₀.le, h₁⟩
        ⟨(hy.1.trans hx).le,hx1⟩).mp (he.trans_lt hx')
    · exact hp.mono fun p hp' => (hr p hp').1.2.trans_le (le_of_not_gt hx1)

private lemma roots_continuous {h : ℝ → ℝ}
    (hr : ∀ p, 0 ≤ p → h p ∈ Set.Ioo (0 : ℝ) 1 ∧ D₀ p (h p) = 0) :
    ContinuousOn h (Set.Ici 0) := by
  intro p hp
  obtain ⟨hy, he⟩ := hr p hp
  have hi : h p ∈ Set.Ico (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
  apply squeeze_root hr hy self_mem_nhdsWithin
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hy.2⟩
    have hs := ((D₀_strictMono hp) ⟨hx'.1.le, hx'.2⟩ hi hx.2).trans_eq he
    exact ((continuous_scale hx').continuousWithinAt).eventually_lt_const hs
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1.trans hx.1, hx.2⟩
    have hs := he.symm.trans_lt ((D₀_strictMono hp) hi ⟨hx'.1.le, hx'.2⟩ hx.1)
    exact ((continuous_scale hx').continuousWithinAt).eventually_const_lt hs

private lemma dominant_power {a b : ℝ} (hab : a < b) (hb : b < 1) :
    ∀ᶠ p : ℝ in atTop, 2 * gR p a < gR p b := by
  have ha' := sub_pos.mpr (hab.trans hb)
  have hb' := sub_pos.mpr hb
  have hbase : 1 < (1-a)/(1-b) := (one_lt_div hb').mpr (by linarith)
  have ht := (tendsto_rpow_atTop_of_base_gt_one _ hbase).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
  filter_upwards [ht.eventually (eventually_gt_atTop (2 : ℝ))] with p hp
  change 2 < ((1-a)/(1-b))^(p+1) at hp
  rw [Real.div_rpow ha'.le hb'.le] at hp
  have hs := (lt_div_iff₀ (Real.rpow_pos_of_pos hb' (p+1))).mp hp
  simp only [gR, show -p - 1 = -(p + 1) by ring, Real.rpow_neg ha'.le, Real.rpow_neg hb'.le]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_lt_div_iff₀
    (Real.rpow_pos_of_pos ha' _) (Real.rpow_pos_of_pos hb' _), one_mul]
  exact hs

private lemma roots_limit {h : ℝ → ℝ}
    (hr : ∀ p, 0 ≤ p → h p ∈ Set.Ioo (0 : ℝ) 1 ∧ D₀ p (h p) = 0) :
    Tendsto h atTop (𝓝 codeQ) := by
  obtain ⟨hk0, hk1⟩ := sqrt2_bounds
  have hden : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  have hq : codeQ ∈ Set.Ioo (0 : ℝ) 1 := by
    unfold codeQ
    exact ⟨by positivity, (div_lt_one hden).mpr (by linarith)⟩
  have hbal : c₃ codeQ = codeQ := by
    unfold c₃ codeQ
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hpos : ∀ p t : ℝ, t < 1 → 0 < gR p t :=
    fun _ _ ht => Real.rpow_pos_of_pos (sub_pos.mpr ht) _
  -- The leading terms exchange places exactly when the two longest inner products agree.
  apply squeeze_root hr hq (eventually_ge_atTop 0)
  · intro x hx
    have hx1 := hx.2.trans hq.2
    obtain ⟨h₁, h₂, h₃, h₄⟩ := c_lt_one hx.1.le hx1
    have h13 : c₁ x < c₃ x := by
      unfold c₃ at hbal
      unfold c₁ c₃
      nlinarith [hx.2, mul_pos (sub_pos.mpr hx.2) hk0]
    filter_upwards [eventually_ge_atTop 0, dominant_power h13 h₃] with p hp hd
    have h21 := gR_lt hp h₂ h₁ (by unfold c₁ c₂; linarith)
    have h3 := mul_pos hk0 (hpos p _ h₃)
    have h4 := mul_pos (sub_pos.mpr hk1) (hpos p _ h₄)
    unfold D₀
    linarith
  · intro x hx
    have hx0 := hq.1.trans hx.1
    obtain ⟨h₁, h₂, h₃, h₄⟩ := c_lt_one hx0.le hx.2
    have h31 : c₃ x < c₁ x := by
      unfold c₃ at hbal
      unfold c₁ c₃
      nlinarith [hx.1, mul_pos (sub_pos.mpr hx.1) hk0]
    have h43 : c₄ x < c₃ x := by
      unfold c₄ c₃
      linarith [mul_pos (sub_pos.mpr hx.2) hk0]
    filter_upwards [eventually_ge_atTop 0, dominant_power h31 h₁] with p hp hd
    have hs := mul_lt_mul_of_pos_left (gR_lt hp h₄ h₃ h43) (sub_pos.mpr hk1)
    unfold D₀
    linarith [hpos p _ h₂]

end M558Work
open M558Work

theorem verifiedM558 (hM519 : M519) (hM557 : M557) : M558 := by
  -- The derivative comparison proves the code limit directly; M519 is not needed.
  have hex : ∀ p : ℝ, ∃ u : ℝ, 0 ≤ p →
      u ∈ Set.Ioo (0 : ℝ) 1 ∧ UniqueMin (rieszNormal p) (antiprism u) := by
    intro p
    by_cases hp : 0 ≤ p
    · obtain ⟨u, hu⟩ := hM557 p hp
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose h hh using hex
  have hr : ∀ p, 0 ≤ p → h p ∈ Set.Ioo (0 : ℝ) 1 ∧ D₀ p (h p) = 0 := by
    intro p hp
    obtain ⟨hu, hm⟩ := hh p hp
    refine ⟨hu, ?_⟩
    have hmin : IsLocalMin (E₀ p) (h p) := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
      have hv := hm.1.2 _ (antiprism_config hx.1 hx.2)
      rw [antiprism_pairs hu.1.le hu.2.le, antiprism_pairs hx.1.le hx.2.le] at hv
      exact hv
    linarith [hmin.hasDerivAt_eq_zero (E₀_hasDerivAt hp hu.1.le hu.2)]
  exact ⟨h, log_height (hr 0 le_rfl).1 (hr 0 le_rfl).2, roots_continuous hr, roots_limit hr, hh⟩

end Sphere.Proofs
