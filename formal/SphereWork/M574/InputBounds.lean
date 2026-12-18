import SphereWork.M574.Moments

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574
open Sphere Sphere.Tasks

/-! #### Basic projections from `centerCapMin` -/

lemma centerCapMin_centerCap {s q : ℝ} {X : Points 8} (hX : centerCapMin s q X) :
    centerCap q X := hX.1

lemma centerCapMin_configuration {s q : ℝ} {X : Points 8} (hX : centerCapMin s q X) :
    Configuration X := hX.1.1

lemma centerCapMin_unitPoints {s q : ℝ} {X : Points 8} (hX : centerCapMin s q X) :
    UnitPoints X := hX.1.1.2

lemma centerCapMin_centered {s q : ℝ} {X : Points 8} (hX : centerCapMin s q X) :
    Centered X := hX.1.2.1

lemma centerCapMin_maxLe {s q : ℝ} {X : Points 8} (hX : centerCapMin s q X) :
    MaxLe X q := hX.1.2.2

lemma centerCap_configuration {q : ℝ} {X : Points 8} (hX : centerCap q X) :
    Configuration X := hX.1

lemma centerCap_unitPoints {q : ℝ} {X : Points 8} (hX : centerCap q X) :
    UnitPoints X := hX.1.2

lemma centerCap_centered {q : ℝ} {X : Points 8} (hX : centerCap q X) :
    Centered X := hX.2.1

lemma centerCap_maxLe {q : ℝ} {X : Points 8} (hX : centerCap q X) :
    MaxLe X q := hX.2.2

/-! #### Elementary bounds for `thresholdPot` -/

lemma thresholdPot_nonneg {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : 0 ≤ thresholdPot s t := by
  by_cases h : s = 0
  · simp [thresholdPot, h]
    positivity
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
    simp only [thresholdPot, h, ite_false]
    have hexp : s * t + 1 ≤ Real.exp (s * t) := Real.add_one_le_exp (s * t)
    have hnum : 0 ≤ Real.exp (s * t) - 1 - s * t := by linarith
    positivity

lemma thresholdPot_upper {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : |t| ≤ 1) :
    thresholdPot s t ≤ 2 * t ^ 2 := by
  by_cases h : s = 0
  · simp [thresholdPot, h]
    nlinarith [sq_nonneg t]
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h)
    simp only [thresholdPot, h, ite_false]
    have hx : |s * t| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs0]
      calc
        s * |t| ≤ 1 * 1 := mul_le_mul hs1 ht (abs_nonneg t) (by norm_num)
        _ = 1 := by norm_num
    have hb := Real.abs_exp_sub_one_sub_id_le hx
    have hle : Real.exp (s * t) - 1 - s * t ≤ (s * t) ^ 2 :=
      (le_abs_self _).trans hb
    have hmul : 2 / s ^ 2 * (Real.exp (s * t) - 1 - s * t) ≤ 2 / s ^ 2 * (s * t) ^ 2 :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have heq : 2 / s ^ 2 * (s * t) ^ 2 = 2 * t ^ 2 := by
      field_simp
    linarith

lemma thresholdPot_lower {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    t ^ 2 ≤ thresholdPot s t := by
  by_cases h : s = 0
  · simp [thresholdPot, h]
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
    simp only [thresholdPot, h, ite_false]
    have hx : 0 ≤ s * t := mul_nonneg hs ht
    have hq := Real.quadratic_le_exp_of_nonneg hx
    have hle : (s * t) ^ 2 / 2 ≤ Real.exp (s * t) - 1 - s * t := by linarith
    have hmul : 2 / s ^ 2 * ((s * t) ^ 2 / 2) ≤ 2 / s ^ 2 * (Real.exp (s * t) - 1 - s * t) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have heq : 2 / s ^ 2 * ((s * t) ^ 2 / 2) = t ^ 2 := by
      field_simp
    linarith

lemma energy_thresholdPot_nonneg {s : ℝ} (hs : 0 ≤ s) (X : Points 8) :
    0 ≤ Energy (dot (thresholdPot s)) X := by
  unfold Energy dot
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    thresholdPot_nonneg hs _

lemma energy_thresholdPot_le_moment {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {X : Points 8} (hX : UnitPoints X) :
    Energy (dot (thresholdPot s)) X ≤ 2 * moment X 2 := by
  simp only [Energy, moment, dot, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  exact thresholdPot_upper hs0 hs1 (abs_inner_le_one (hX i) (hX j))

/-! #### Consequences of `hM569` for the original configuration -/

lemma moment_bound_of_hM569 (hM569 : M569) {s : ℝ → ℝ} (hs : smallPath s)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ X : Points 8,
      centerCapMin (s ε) (1 / 3 - ε) X →
        moment X 2 ≤ 20 / 3 + boundZ (1 / 3 - ε) + η * ε ^ 3 := by
  filter_upwards [hM569 s hs η hη] with ε hε X hX
  exact (hε.2 X hX).1

lemma frameError_bound_of_hM569 (hM569 : M569) {s : ℝ → ℝ} (hs : smallPath s)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ X : Points 8,
      centerCapMin (s ε) (1 / 3 - ε) X →
        frameError X ≤ 2 * boundZ (1 / 3 - ε) + 2 * η * ε ^ 3 := by
  filter_upwards [moment_bound_of_hM569 hM569 hs hη] with ε hε X hX
  have hm := hε X hX
  have hXunit : UnitPoints X := centerCapMin_unitPoints hX
  have hid := moment_two_eq_frameError hXunit
  linarith

lemma boundZ_one_third_sub_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    boundZ (1 / 3 - ε) ≤ 48 * ε ^ 2 := by
  unfold boundZ
  have hcalc : 1 / 3 - 3 * (1 / 3 - ε) ^ 2 = 2 * ε - 3 * ε ^ 2 := by ring
  rw [hcalc]
  have hbound : |2 * ε - 3 * ε ^ 2| ≤ 2 * ε := by
    have hε0 : 0 ≤ ε := h0.le
    have h23 : 0 ≤ 2 - 3 * ε := by linarith
    have hfac : 2 * ε - 3 * ε ^ 2 = ε * (2 - 3 * ε) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hε0, abs_of_nonneg h23]
    have hle : 2 - 3 * ε ≤ 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hle hε0]
  calc
    12 * (2 * ε - 3 * ε ^ 2) ^ 2 = 12 * |2 * ε - 3 * ε ^ 2| ^ 2 := by rw [sq_abs]
    _ ≤ 12 * (2 * ε) ^ 2 := by
      have hsq : |2 * ε - 3 * ε ^ 2| ^ 2 ≤ (2 * ε) ^ 2 := by
        nlinarith [abs_nonneg (2 * ε - 3 * ε ^ 2), h0]
      nlinarith
    _ = 48 * ε ^ 2 := by ring

lemma frameError_eventually_le_100_mul_sq (hM569 : M569) {s : ℝ → ℝ} (hs : smallPath s) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ X : Points 8,
      centerCapMin (s ε) (1 / 3 - ε) X → frameError X ≤ 100 * ε ^ 2 := by
  filter_upwards [frameError_bound_of_hM569 hM569 hs one_pos, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε hε hpos hhalf
  intro X hX
  have h0 : 0 < ε := hpos
  have h1 : ε ≤ 1 / 2 := hhalf
  have hb := boundZ_one_third_sub_le h0 h1
  have hfr := hε X hX
  have hsq : 0 ≤ ε ^ 2 := by positivity
  have hcube : ε ^ 3 ≤ ε ^ 2 := by
    have hε0 : 0 ≤ ε := h0.le
    have : ε ^ 2 * ε ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ε ^ 3 = ε ^ 2 * ε := by ring
      _ ≤ ε ^ 2 * 1 := this
      _ = ε ^ 2 := by ring
  nlinarith [hb, hfr, hsq, hcube, h0]

lemma moment_eventually_le_explicit (hM569 : M569) {s : ℝ → ℝ} (hs : smallPath s) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ X : Points 8,
      centerCapMin (s ε) (1 / 3 - ε) X → moment X 2 ≤ 20 / 3 + 49 * ε ^ 2 := by
  filter_upwards [moment_bound_of_hM569 hM569 hs one_pos, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε hε hpos hhalf
  intro X hX
  have h0 : 0 < ε := hpos
  have h1 : ε ≤ 1 / 2 := hhalf
  have hb := boundZ_one_third_sub_le h0 h1
  have hm := hε X hX
  have hcube : ε ^ 3 ≤ ε ^ 2 := by
    have hε0 : 0 ≤ ε := h0.le
    have : ε ^ 2 * ε ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ε ^ 3 = ε ^ 2 * ε := by ring
      _ ≤ ε ^ 2 * 1 := this
      _ = ε ^ 2 := by ring
  nlinarith [hb, hm, hcube, h0]

end Sphere.Work.M574

namespace Sphere.Work.M574
open Sphere Sphere.Tasks

/-! #### Numeric/interface facts for applying M356 -/

lemma jointQ_lt_one_third : jointQ < (1 / 3 : ℝ) := by
  unfold jointQ
  have h : Real.sqrt 17 < (13 / 3 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

lemma sqMin_lt_one_third : sqMin < (1 / 3 : ℝ) := by
  unfold sqMin
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

lemma blockBound_eq_boundZ {q : ℝ} (hq : jointQ < q) : blockBound q = boundZ q := by
  unfold blockBound
  rw [if_neg (not_le.mpr hq)]

lemma eventually_jointQ_lt_one_third_sub :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), jointQ < 1 / 3 - ε := by
  have hδ : 0 < 1 / 3 - jointQ := by linarith [jointQ_lt_one_third]
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 3 - jointQ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  filter_upwards [hsmall] with ε hε
  linarith

lemma fourSubsets_first_mem :
    (Finset.univ.filter (fun i : Fin 8 => i.val < 4)) ∈ fourSubsets := by
  unfold fourSubsets
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  decide

lemma fourSubsets_second_mem :
    (Finset.univ.filter (fun i : Fin 8 => 4 ≤ i.val)) ∈ fourSubsets := by
  unfold fourSubsets
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  decide

end Sphere.Work.M574
