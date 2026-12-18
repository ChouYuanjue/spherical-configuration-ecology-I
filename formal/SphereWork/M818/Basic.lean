import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part8AB
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M818Work
open Sphere Sphere.Tasks

/-! ## Basic geometry of the antiprism -/

lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_sum_fin3]
  simp [xyz]

lemma polar_inner (s t a c : ℝ) :
    ⟪polar s a, polar t c⟫ =
      Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - t ^ 2) * Real.cos (a - c) + s * t := by
  unfold polar
  rw [inner_xyz, Real.cos_sub]
  ring

lemma polar_norm {z a : ℝ} (hz : z ^ 2 ≤ 1) : ‖polar z a‖ = 1 := by
  have hsq : ‖polar z a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, polar_inner, sub_self, Real.cos_zero, mul_one,
      ← sq, Real.sq_sqrt (by linarith : 0 ≤ 1 - z ^ 2)]
    ring
  nlinarith [norm_nonneg (polar z a)]

/-- The four inner product values appearing in `squareEnergy`. -/
def c1 (h : ℝ) : ℝ := h
def c2 (h : ℝ) : ℝ := 2 * h - 1
def c3 (h : ℝ) : ℝ := -h + (1 - h) * (Real.sqrt 2 / 2)
def c4 (h : ℝ) : ℝ := -h - (1 - h) * (Real.sqrt 2 / 2)

def explicitAntiprism (h : ℝ) : Points 8 :=
  let r := Real.sqrt (1 - h)
  let d := r * (Real.sqrt 2 / 2)
  let z := Real.sqrt h
  ![xyz r 0 z, xyz 0 r z, xyz (-r) 0 z, xyz 0 (-r) z,
    xyz d d (-z), xyz (-d) d (-z), xyz (-d) (-d) (-z), xyz d (-d) (-z)]

lemma antiprism_eq_explicit {h : ℝ} (hh0 : 0 ≤ h) :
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

lemma antiprism_unit {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (i : Fin 8) :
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

lemma sqrt2_bounds : 0 < Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 1 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact ⟨by positivity, by linarith⟩

lemma antiprism_pairs {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (f : ℝ → ℝ) :
    Energy (dot f) (antiprism h) =
      8 * f (c1 h) + 4 * f (c2 h) + 8 * f (c3 h) + 8 * f (c4 h) := by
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
  have e2a : -(1 - h) + h = c2 h := by unfold c2; ring
  have e2b : (1 - h) * 2 * (-1 / 2) + h = c2 h := by unfold c2; ring
  have e3 : (1 - h) * Real.sqrt 2 * (1 / 2) - h = c3 h := by unfold c3; ring
  have e4 : (1 - h) * Real.sqrt 2 * (-1 / 2) - h = c4 h := by unfold c4; ring
  rw [e2a, e2b, e3, e4]
  unfold c1
  ring

lemma antiprism_energy {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (f : ℝ → ℝ) :
    Energy (dot f) (antiprism h) = squareEnergy f h := by
  rw [antiprism_pairs hh0 hh1]
  have hdiv : (1 - h) * (Real.sqrt 2 / 2) = (1 - h) / Real.sqrt 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  unfold squareEnergy c1 c2 c3 c4
  rw [hdiv]

lemma c_lt_one {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1) :
    c1 h < 1 ∧ c2 h < 1 ∧ c3 h < 1 ∧ c4 h < 1 := by
  obtain ⟨hs2_pos, hs2_lt⟩ := sqrt2_bounds
  refine ⟨hh1, ?_, ?_, ?_⟩
  · unfold c2; linarith
  · unfold c3; nlinarith
  · unfold c4; nlinarith

set_option maxHeartbeats 800000 in
lemma explicit_pair_lt_one {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {i j : Fin 8} (hij : i < j) : ⟪explicitAntiprism h i, explicitAntiprism h j⟫ < 1 := by
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0.le
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1.le)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := c_lt_one hh0.le hh1
  simp only [c1, c2, c3, c4] at hc1 hc2 hc3 hc4
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | (simp [explicitAntiprism, inner_xyz];
       ring_nf;
       simp only [hh, hr, hs2];
       nlinarith [hc1, hc2, hc3, hc4])

lemma antiprism_config {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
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

/-! ## Bounds on the inner products -/

lemma sqMin_pos : 0 < sqMin := by
  unfold sqMin
  positivity

lemma sqMin_gt_one_fifth : (1 : ℝ) / 5 < sqMin := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2n : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2gt : (6 : ℝ) / 5 < Real.sqrt 2 := by nlinarith
  unfold sqMin
  have hden : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  rw [lt_div_iff₀ hden]
  nlinarith

lemma cross_bound {h : ℝ} (hmin : sqMin ≤ h) :
    (1 - h) * (Real.sqrt 2 / 2) ≤ 2 * h := by
  have hden : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  have hmul : 1 ≤ h * (1 + 2 * Real.sqrt 2) := by
    unfold sqMin at hmin
    exact (div_le_iff₀ hden).mp hmin
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2n : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

set_option maxHeartbeats 800000 in
lemma explicit_pair_le {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hmin : sqMin ≤ h) {i j : Fin 8} (hij : i < j) :
    ⟪explicitAntiprism h i, explicitAntiprism h j⟫ ≤ h := by
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0.le
  have hhs : Real.sqrt h * Real.sqrt h = h := by rw [← pow_two, hh]
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1.le)
  have hrs : Real.sqrt (1 - h) * Real.sqrt (1 - h) = 1 - h := by rw [← pow_two, hr]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2s : Real.sqrt 2 * Real.sqrt 2 = 2 := by rw [← pow_two, hs2]
  have hs2n : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hcross := cross_bound hmin
  have hc1 : c1 h = h := rfl
  have hc2 : c2 h ≤ c1 h := by unfold c2 c1; linarith
  have hc3 : c3 h ≤ c1 h := by
    unfold c3 c1
    have := cross_bound hmin
    linarith
  have hc4 : c4 h ≤ c1 h := by
    unfold c4 c1
    have hsq : 0 ≤ 1 - h := by linarith
    have hρ : 0 ≤ Real.sqrt 2 / 2 := by positivity
    nlinarith [mul_nonneg hsq hρ]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (simp [explicitAntiprism, inner_xyz]; ring_nf;
       (try simp only [hhs, hrs, hs2s]);
       nlinarith [hh, hhs, hr, hrs, hs2, hs2s, hs2n, hc1, hc2, hc3, hc4])

lemma antiprism_max_le {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hmin : sqMin ≤ h) : MaxLe (antiprism h) h := by
  intro i j hij
  rw [antiprism_eq_explicit hh0.le]
  exact explicit_pair_le hh0 hh1 hmin hij

set_option maxHeartbeats 800000 in
/-- All antiprism inner products lie strictly above `-1` and strictly below `1/2`
when `0 < h < 1/3`. -/
lemma antiprism_inner_bounds {h : ℝ} (hh0 : 0 < h) (hh05 : (1 : ℝ)/5 < h) (hh1 : h < 1/3) :
    ∀ i j : Fin 8, i < j → (-1 : ℝ) < ⟪antiprism h i, antiprism h j⟫ ∧
      ⟪antiprism h i, antiprism h j⟫ < 1/2 := by
  have hh1lt : h < 1 := by linarith
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0.le
  have hhs : Real.sqrt h * Real.sqrt h = h := by rw [← pow_two, hh]
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1lt.le)
  have hrs : Real.sqrt (1 - h) * Real.sqrt (1 - h) = 1 - h := by rw [← pow_two, hr]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2s : Real.sqrt 2 * Real.sqrt 2 = 2 := by rw [← pow_two, hs2]
  have hs2n : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2le : Real.sqrt 2 ≤ 2 := by nlinarith
  intro i j hij
  rw [antiprism_eq_explicit hh0.le]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (simp [explicitAntiprism, inner_xyz]; ring_nf;
        (try simp only [hhs, hrs, hs2s]);
        constructor <;>
          nlinarith [hh, hhs, hr, hrs, hs2, hs2s, hs2n, hs2le, hh0, hh05, hh1])

/-! ## Finite spectrum implies a completely monotone spectrum -/

lemma spectrum_of_finite {f : ℝ → ℝ} {k : ℕ}
    (hf : FiniteSpectrum f k) : Spectrum f := by
  obtain ⟨hk, w, lam, c, hpos, hrep⟩ := hf
  classical
  let φ : Fin k → ℝ → ℝ := fun j u => w j * Real.exp (lam j * (1 - u / 2))
  let V : ℝ → ℝ := fun u => ∑ j : Fin k, φ j u
  let it : ℕ → ℝ → ℝ := fun n u => ∑ j : Fin k,
    w j * Real.exp (lam j * (1 - u / 2)) * (-(lam j) / 2) ^ n
  have hφ_deriv (j : Fin k) (u : ℝ) :
      HasDerivAt (φ j) (-(lam j) / 2 * φ j u) u := by
    have hlin : HasDerivAt (fun x : ℝ => lam j * (1 - x / 2)) (-(lam j) / 2) u := by
      convert (((hasDerivAt_id' u).div_const 2).const_sub 1).const_mul (lam j) using 1
      ring
    have hexp := hlin.exp
    have h := hexp.const_mul (w j)
    convert h using 1
    simp only [φ]
    ring
  have hφ_iter (j : Fin k) (n : ℕ) (u : ℝ) :
      iteratedDeriv n (φ j) u =
        w j * Real.exp (lam j * (1 - u / 2)) * (-(lam j) / 2) ^ n := by
    induction n generalizing u with
    | zero => simp [φ]
    | succ n ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv n (φ j) = fun x =>
          w j * Real.exp (lam j * (1 - x / 2)) * (-(lam j) / 2) ^ n := by
        funext x; exact ih x
      rw [hfun]
      have hd0 := (hφ_deriv j u).const_mul ((-(lam j) / 2) ^ n)
      have hd : HasDerivAt (fun x => w j * Real.exp (lam j * (1 - x / 2)) *
          (-(lam j) / 2) ^ n)
          (w j * Real.exp (lam j * (1 - u / 2)) * (-(lam j) / 2) ^ n *
            (-(lam j) / 2)) u := by
        convert hd0 using 1
        · funext x
          simp only [φ]
          ring
        · simp only [φ]
          ring
      rw [hd.deriv]
      ring
  have hV_iter (n : ℕ) (u : ℝ) : iteratedDeriv n V u = it n u := by
    have hcd : ∀ j : Fin k, ContDiffAt ℝ n (φ j) u := by
      intro j
      have hlin : ContDiffAt ℝ n (fun x : ℝ => lam j * (1 - x / 2)) u := by fun_prop
      exact contDiffAt_const.mul hlin.exp
    have hsum : iteratedDeriv n V u = ∑ j : Fin k, iteratedDeriv n (φ j) u := by
      simpa [V] using iteratedDeriv_fun_sum (I := Finset.univ) (f := φ) (x := u) (n := n)
        (fun j _ => hcd j)
    rw [hsum]
    exact Finset.sum_congr rfl fun j _ => hφ_iter j n u
  have hV_adm : Admissible V := by
    constructor
    · refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
      let j0 : Fin k := ⟨0, hk⟩
      have hstrict : ∀ j : Fin k, φ j 2 < φ j 1 := by
        intro j
        unfold φ
        apply mul_lt_mul_of_pos_left _ (hpos j).1
        apply Real.exp_lt_exp.mpr
        have := (hpos j).2
        nlinarith
      have hsum : V 2 < V 1 := by
        unfold V
        exact Finset.sum_lt_sum (fun j _ => (hstrict j).le)
          ⟨j0, Finset.mem_univ _, hstrict j0⟩
      exact hsum.ne'
    · intro n d hd
      have hdiff : DifferentiableAt ℝ (iteratedDeriv n V) d := by
        have hfun : iteratedDeriv n V = fun x => ∑ j : Fin k,
            w j * Real.exp (lam j * (1 - x / 2)) * (-(lam j) / 2) ^ n := by
          funext x; exact hV_iter n x
        rw [hfun]
        fun_prop
      refine ⟨hdiff, ?_⟩
      rw [hV_iter n d]
      unfold it
      have hnonneg : 0 ≤ ∑ j : Fin k,
          w j * Real.exp (lam j * (1 - d / 2)) * (lam j / 2) ^ n := by
        refine Finset.sum_nonneg fun j _ => ?_
        have hw := (hpos j).1
        have hl := (hpos j).2
        positivity
      have heq : (-1 : ℝ) ^ n * (∑ j : Fin k,
          w j * Real.exp (lam j * (1 - d / 2)) * (-(lam j) / 2) ^ n) =
          ∑ j : Fin k, w j * Real.exp (lam j * (1 - d / 2)) * (lam j / 2) ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc (-1 : ℝ) ^ n *
              (w j * Real.exp (lam j * (1 - d / 2)) * (-(lam j) / 2) ^ n)
            = w j * Real.exp (lam j * (1 - d / 2)) *
                (((-1 : ℝ) ^ n) * (-(lam j) / 2) ^ n) := by ring
          _ = w j * Real.exp (lam j * (1 - d / 2)) * (lam j / 2) ^ n := by
              rw [← mul_pow]
              congr 1
              ring
      rw [heq]
      exact hnonneg
  refine ⟨V, hV_adm, c, ?_⟩
  intro t ht
  rw [hrep t ht]
  have hVt : V (2 - 2 * t) = ∑ j : Fin k, w j * expPot (lam j) t := by
    unfold V φ expPot
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    ring
  rw [hVt, add_comm]

/-! ## The optimal antiprism height lies in `(sqMin, 1/3)` -/

lemma familyMin_height_bounds {f : ℝ → ℝ} {q : ℝ} (k : ℕ)
    (hfin : FiniteSpectrum f k) (hfam : FamilyMin f q)
    (hM446 : M446) : sqMin < q ∧ q < (1 : ℝ) / 3 := by
  have hspec : Spectrum f := spectrum_of_finite hfin
  obtain ⟨h, hlow, hhigh, _, huniq⟩ := hM446 f hspec
  have hq01 : q ∈ Set.Ioo (0 : ℝ) 1 := hfam.1
  have heq : q = h := by
    by_contra hne
    have he : squareEnergy f h < squareEnergy f q := by
      apply huniq q hq01.1.le hq01.2 hne
    have hh01 : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [sqMin_pos], by linarith⟩
    have hle : Energy (dot f) (antiprism q) ≤ Energy (dot f) (antiprism h) :=
      hfam.2 h hh01
    rw [antiprism_energy (le_of_lt hq01.1) (le_of_lt hq01.2),
      antiprism_energy (by linarith [sqMin_pos] : 0 ≤ h) (by linarith : h ≤ 1)] at hle
    linarith
  subst heq
  exact ⟨hlow, hhigh⟩

/-! ## Full rank of the antiprism -/

lemma antiprism_fullRank {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    FullRank (antiprism h) := by
  let X := antiprism h
  have hEq := antiprism_eq_explicit hh0.le
  have hz : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh0).ne'
  have hr : Real.sqrt (1 - h) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hmem : ∀ i : Fin 8, X i ∈ Submodule.span ℝ (Set.range X) := fun i =>
    Submodule.subset_span ⟨i, rfl⟩
  let S := Submodule.span ℝ (Set.range X)
  have hX0 : X 0 = xyz (Real.sqrt (1 - h)) 0 (Real.sqrt h) := by
    simp [X, antiprism_eq_explicit hh0.le, explicitAntiprism]
  have hX1 : X 1 = xyz 0 (Real.sqrt (1 - h)) (Real.sqrt h) := by
    simp [X, antiprism_eq_explicit hh0.le, explicitAntiprism]
  have hX2 : X 2 = xyz (-Real.sqrt (1 - h)) 0 (Real.sqrt h) := by
    simp [X, antiprism_eq_explicit hh0.le, explicitAntiprism]
  have hX3 : X 3 = xyz 0 (-Real.sqrt (1 - h)) (Real.sqrt h) := by
    simp [X, antiprism_eq_explicit hh0.le, explicitAntiprism]
  have hsub_mem : ∀ u v : E, u ∈ S → v ∈ S → u - v ∈ S := fun u v hu hv => S.sub_mem hu hv
  have hsmul_mem : ∀ (a : ℝ) (u : E), u ∈ S → a • u ∈ S := fun a u hu => S.smul_mem a hu
  have hadd_mem : ∀ u v : E, u ∈ S → v ∈ S → u + v ∈ S := fun u v hu hv => S.add_mem hu hv
  have hx : xyz 1 0 0 ∈ S := by
    have hsub := hsub_mem (X 0) (X 2) (hmem 0) (hmem 2)
    have hv : X 0 - X 2 = xyz (2 * Real.sqrt (1 - h)) 0 0 := by
      rw [hX0, hX2]; ext i; fin_cases i <;> simp [xyz] <;> ring
    have hm := hsmul_mem ((2 * Real.sqrt (1 - h))⁻¹) _ hsub
    convert hm using 1
    rw [hv]; ext i; fin_cases i <;> simp [xyz, hr] <;> field_simp [hr]
  have hy : xyz 0 1 0 ∈ S := by
    have hm0 := hsmul_mem (1 / 2 : ℝ) (X 0) (hmem 0)
    have hm2 := hsmul_mem (1 / 2 : ℝ) (X 2) (hmem 2)
    have hsum := hadd_mem _ _ hm0 hm2
    have hdiff := hsub_mem (X 1) _ (hmem 1) hsum
    have hv : X 1 - ((1 / 2 : ℝ) • X 0 + (1 / 2 : ℝ) • X 2) = xyz 0 (Real.sqrt (1 - h)) 0 := by
      rw [hX0, hX1, hX2]; ext i; fin_cases i <;> simp [xyz] <;> ring
    have hm := hsmul_mem (Real.sqrt (1 - h))⁻¹ _ hdiff
    convert hm using 1
    rw [hv]; ext i; fin_cases i <;> simp [xyz, hr] <;> field_simp [hr]
  have hzmem : xyz 0 0 1 ∈ S := by
    have hsum := hadd_mem (X 0) (X 2) (hmem 0) (hmem 2)
    have hv : X 0 + X 2 = xyz 0 0 (2 * Real.sqrt h) := by
      rw [hX0, hX2]; ext i; fin_cases i <;> simp [xyz] <;> ring
    have hm := hsmul_mem (2 * Real.sqrt h)⁻¹ _ hsum
    convert hm using 1
    rw [hv]; ext i; fin_cases i <;> simp [xyz, hz] <;> field_simp [hz]
  unfold FullRank
  apply Submodule.eq_top_iff'.mpr
  intro v
  have hv : v = v 0 • xyz 1 0 0 + v 1 • xyz 0 1 0 + v 2 • xyz 0 0 1 := by
    ext i; fin_cases i <;> simp [xyz]
  rw [hv]
  exact hadd_mem _ _ (hadd_mem _ _ (hsmul_mem _ _ hx) (hsmul_mem _ _ hy)) (hsmul_mem _ _ hzmem)

end Sphere.Proofs.M818Work
