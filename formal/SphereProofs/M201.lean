import SphereTasks.Part2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Sphere.Proofs
open Sphere.Tasks

namespace M201Aux

abbrev J := Ioc (0:ℝ) 1
def OnJ (μ : Measure ℝ) := ∀ᵐ x ∂μ, x ∈ J

variable {μ ν : Measure ℝ}

lemma integrable [IsFiniteMeasure μ] (h : OnJ μ) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  have he : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := h.mono fun _ hx => ⟨hx.1.le,hx.2⟩
  have hint := hf.continuousOn.integrableOn_compact (μ := μ) (isCompact_Icc (a := (0:ℝ)) (b := 1))
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem he] at hint

lemma polys [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : OnJ μ) (hν : OnJ ν)
    (h : ∀ k : ℕ, (∫ x, x^k ∂μ) = ∫ x, x^k ∂ν) (p : Polynomial ℝ) :
    (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν := by
  induction p using Polynomial.induction_on' with
  | add p q ep eq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (integrable hμ p.continuous) (integrable hμ q.continuous),
      integral_add (integrable hν p.continuous) (integrable hν q.continuous),ep,eq]
  | monomial k c =>
    simp only [Polynomial.eval_monomial,integral_const_mul,h]

lemma approx [IsFiniteMeasure μ] (hμ : OnJ μ)
    {f : ℝ → ℝ} (hf : Continuous f) (p : Polynomial ℝ) {ε : ℝ}
    (hp : ∀ x ∈ Icc (0:ℝ) 1, |p.eval x - f x| < ε) :
    |(∫ x, p.eval x ∂μ) - ∫ x, f x ∂μ| ≤ μ.real univ * ε := by
  rw [← integral_sub (integrable hμ p.continuous) (integrable hμ hf),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← smul_eq_mul,← integral_const]
  apply integral_mono_ae ((integrable hμ p.continuous).sub (integrable hμ hf)).norm
    (integrable_const ε)
  filter_upwards [hμ] with x hx
  exact (hp x ⟨hx.1.le,hx.2⟩).le

/-- Integer moments determine the tilted measure on the same compact interval. -/
lemma unique [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : OnJ μ) (hν : OnJ ν)
    (h : ∀ k : ℕ, (∫ x, x^k ∂μ) = ∫ x, x^k ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hc : Continuous (fun x => f x) := f.continuous
  let D := (∫ x, f x ∂μ) - ∫ x, f x ∂ν
  have bound (ε : ℝ) (he : 0 < ε) : |D| ≤ (μ.real univ + ν.real univ) * ε := by
    obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hc.continuousOn ε he
    have a := (abs_le.mp (approx hμ hc p hp))
    have b := (abs_le.mp (approx hν hc p hp))
    unfold D
    rw [abs_le]
    constructor <;> linarith [polys hμ hν h p]
  have hl : Tendsto (fun ε : ℝ => (μ.real univ + ν.real univ)*ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul
      (μ.real univ + ν.real univ)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hl
    (eventually_mem_nhdsWithin.mono bound)))

def weight (b y : ℝ) := ENNReal.ofReal (y^b)
def tilt (ν : Measure ℝ) (b : ℝ) := ν.withDensity (weight b)

lemma shift [IsFiniteMeasure ν] (hn : OnJ ν) {b t : ℝ} (hb : 0 < b) (ht : 0 < b+t) :
    Integrable (fun y => y^t) (tilt ν b) ∧
    (∫ y, y^t ∂tilt ν b) = ∫ y, y^(b+t) ∂ν := by
  have hme : Measurable (weight b) := (Real.continuous_rpow_const hb.le).measurable.ennreal_ofReal
  have hf : ∀ᵐ y ∂ν, weight b y < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun y => (weight b y).toReal • (y^t)) =ᵐ[ν] fun y => y^(b+t) := by
    filter_upwards [hn] with y hy
    rw [weight,ENNReal.toReal_ofReal (Real.rpow_nonneg hy.1.le _),smul_eq_mul,
      Real.rpow_add hy.1]
  unfold tilt
  rw [integrable_withDensity_iff_integrable_smul' hme hf,
    integral_withDensity_eq_integral_toReal_smul hme hf]
  exact ⟨(integrable hn (Real.continuous_rpow_const ht.le)).congr he.symm,integral_congr_ae he⟩

lemma finite_tilt [IsFiniteMeasure ν] (hn : OnJ ν) {b : ℝ} (hb : 0 < b) :
    IsFiniteMeasure (tilt ν b) := by
  have hc : Integrable (fun _ => (1 : ℝ)) (tilt ν b) := by
    simpa using (shift hn hb (t := 0) (by linarith)).1
  exact (integrable_const_iff.mp hc).resolve_left one_ne_zero

lemma finite_of_mass {c : ℝ} (hm : ν univ = ENNReal.ofReal c) : IsFiniteMeasure ν :=
  ⟨by rw [hm]; exact ENNReal.ofReal_lt_top⟩

lemma all_shifts (hM200 : M200) {V : ℝ → ℝ} (hv : Admissible V) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ OnJ μ ∧
      ∀ t : ℝ, t < 1 → Integrable (fun y => y^(-2*t)) μ ∧
        (∫ y, y^(-2*t) ∂μ) = V (2-2*t) := by
  obtain ⟨μ,hm,hn,he⟩ := hM200 V hv 2 (by norm_num)
  have _ : IsFiniteMeasure μ := finite_of_mass hm
  have hj : OnJ μ := ae_iff.mpr hn
  have hp (k : ℕ) : (∫ y, y^k ∂μ) = V (2+k) := by
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · have h0 : 0 ≤ V 2 := by simpa using (hv.2 0 2 (by norm_num)).2
      simp [Measure.real_def,hm,ENNReal.toReal_ofReal h0]
    · simpa using (he k (by positivity)).symm
  refine ⟨μ,inferInstance,hj,?_⟩
  intro t ht
  let a := min 1 (1-t)
  have ha : 0 < a := lt_min zero_lt_one (by linarith)
  have hb : 0 < 2-a := by linarith [show a ≤ 1 from min_le_left _ _]
  have hd : 0 < 2-a + (-2*t) := by linarith [show a ≤ 1-t from min_le_right _ _]
  obtain ⟨ν,hν,hn',he'⟩ := hM200 V hv a ha
  have _ : IsFiniteMeasure ν := finite_of_mass hν
  have hj' : OnJ ν := ae_iff.mpr hn'
  have _ := finite_tilt hj' hb
  have ht' : OnJ (tilt ν (2-a)) := (withDensity_absolutelyContinuous _ _).ae_le hj'
  have heq : μ = tilt ν (2-a) := by
    apply unique hj ht'
    intro k
    have hk : 0 < 2-a + (k:ℝ) := by positivity
    rw [hp]
    simpa only [Real.rpow_natCast,show a+(2-a+(k:ℝ)) = 2+k by ring] using
      (he' _ hk).trans (shift hj' hb hk).2.symm
  rw [heq]
  exact ⟨(shift hj' hb hd).1,(shift hj' hb hd).2.trans
    ((he' _ hd).symm.trans (congrArg V (by ring)))⟩

lemma forward (hM200 : M200) {V : ℝ → ℝ} (hv : Admissible V) :
    ∃ (μ : Measure ℝ) (c : ℝ), PosMeasure μ ∧
      ∀ t : ℝ, t < 1 → V (2-2*t) = c + Laplace μ t := by
  obtain ⟨ν,hν,hn,hp⟩ := all_shifts hM200 hv
  let q := fun y => -2 * Real.log y
  let γ := ν.map q
  have hq : Measurable q := measurable_const.mul Real.measurable_log
  have hg : ∀ᵐ s ∂γ, 0 ≤ s := by
    apply (ae_map_iff hq.aemeasurable (measurableSet_Ici (a := (0:ℝ)))).mpr
    filter_upwards [hn] with y hy
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos hy.1.le hy.2)
  have hγ (t : ℝ) (ht : t < 1) :
      Integrable (fun s => expPot s t) γ ∧ (∫ s, expPot s t ∂γ) = V (2-2*t) := by
    have hc : Continuous (fun s => expPot s t) := by unfold expPot; fun_prop
    have h1 : ((fun s => expPot s t) ∘ q) =ᵐ[ν] fun y => y^(-2*t) := by
      filter_upwards [hn] with y hy
      unfold q
      rw [Function.comp_apply,expPot,Real.rpow_def_of_pos hy.1]
      congr 1
      ring
    unfold γ
    rw [integrable_map_measure hc.aestronglyMeasurable hq.aemeasurable,
      integral_map hq.aemeasurable hc.aestronglyMeasurable]
    exact ⟨(hp t ht).1.congr h1.symm,(integral_congr_ae h1).trans (hp t ht).2⟩
  let μ := γ.restrict (Ioi 0)
  let c := γ.real (Iic 0)
  have he (t : ℝ) (ht : t < 1) : V (2-2*t) = c + Laplace μ t := by
    have h0 : (∫ s in Iic 0, expPot s t ∂γ) = c := by
      have hc : (fun s => expPot s t) =ᵐ[γ.restrict (Iic 0)] (fun _ => (1:ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae hg] with s hs hns
        simp [expPot,show s = 0 from le_antisymm hs hns]
      rw [integral_congr_ae hc,integral_const,smul_eq_mul,mul_one,Measure.real_def,
        Measure.restrict_apply_univ]
      rfl
    rw [← (hγ t ht).2,← integral_add_compl (measurableSet_Iic (a := (0:ℝ))) (hγ t ht).1,
      h0,compl_Iic]
    rfl
  refine ⟨μ,c,⟨?_,?_,fun t ht => (hγ t ht).1.restrict⟩,he⟩
  · intro hz
    have hconst (d : ℝ) (hd : 0 < d) : V d = c := by
      have hh := he (1-d/2) (by linarith)
      simpa [show 2-2*(1-d/2) = d by ring,Laplace,hz] using hh
    obtain ⟨a,b,ha,hb,hne⟩ := hv.1
    exact hne ((hconst a ha).trans (hconst b hb).symm)
  · rw [show μ = _ from rfl,Measure.restrict_apply measurableSet_Iic]
    rw [show Iic (0:ℝ) ∩ Ioi 0 = ∅ from Set.eq_empty_of_forall_notMem (fun x h => not_lt.mpr (show x ≤ 0 from h.1) h.2),measure_empty]

def affine (d : ℝ) := 1-d/2

lemma chain (hM202 : M202) (hμ : PosMeasure μ) (k : ℕ) (x : ℝ) (hx : 0 < x) :
    iteratedDeriv k (Laplace μ ∘ affine) x =
        (-1/2:ℝ)^k * iteratedDeriv k (Laplace μ) (affine x) ∧
    HasDerivAt (iteratedDeriv k (Laplace μ ∘ affine))
      ((-1/2:ℝ)^(k+1) * iteratedDeriv (k+1) (Laplace μ) (affine x)) x := by
  have ha (y : ℝ) : HasDerivAt affine (-1/2) y := by
    have ht := (hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_id' y).div_const 2)
    rw [zero_sub,← neg_div] at ht
    exact ht
  have step (j : ℕ) (he : ∀ y, 0 < y → iteratedDeriv j (Laplace μ ∘ affine) y =
      (-1/2:ℝ)^j * iteratedDeriv j (Laplace μ) (affine y)) (y : ℝ) (hy : 0 < y) :
      HasDerivAt (iteratedDeriv j (Laplace μ ∘ affine))
        ((-1/2:ℝ)^(j+1) * iteratedDeriv (j+1) (Laplace μ) (affine y)) y := by
    have hd := (hM202 μ hμ j (affine y) (by unfold affine; linarith)).1.hasDerivAt
    have hf := (hd.comp y (ha y)).const_mul ((-1/2:ℝ)^j)
    rw [pow_succ,iteratedDeriv_succ,mul_assoc,mul_comm (-1/2:ℝ)]
    exact hf.congr_of_eventuallyEq ((lt_mem_nhds hy).mono fun t ht => he t ht)
  have all_eq : ∀ j y, 0 < y → iteratedDeriv j (Laplace μ ∘ affine) y =
      (-1/2:ℝ)^j * iteratedDeriv j (Laplace μ) (affine y) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro y hy
      rw [iteratedDeriv_succ]
      exact (step j ih y hy).deriv
  exact ⟨all_eq k x hx, step k (all_eq k) x hx⟩

lemma backward (hM202 : M202) (hμ : PosMeasure μ) :
    Admissible (Laplace μ ∘ affine) := by
  constructor
  · have hs : StrictMonoOn (Laplace μ) (Iio 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Iio _)
      · intro x hx
        simpa using (hM202 μ hμ 0 x hx).1.continuousAt.continuousWithinAt (s := Iio 1)
      · intro x hx
        simpa only [iteratedDeriv_one] using (hM202 μ hμ 1 x (interior_subset hx)).2.2
    exact ⟨4,2,by norm_num,by norm_num,(hs (a := affine 4) (b := affine 2)
      (by norm_num [affine]) (by norm_num [affine]) (by norm_num [affine])).ne⟩
  · intro k x hx
    obtain ⟨he,hd⟩ := chain hM202 hμ k x hx
    refine ⟨hd.differentiableAt,?_⟩
    rw [he,← mul_assoc,← mul_pow]
    have hp := (hM202 μ hμ k (affine x) (by unfold affine; linarith)).2.2
    exact mul_nonneg (pow_nonneg (by norm_num) _) hp.le

end M201Aux

open M201Aux in
theorem verifiedM201 (hM200 : M200) (hM202 : M202) : M201 := by
  intro f
  constructor
  · rintro ⟨V,hV,d,hd⟩
    obtain ⟨μ,c,hμ,hc⟩ := forward hM200 hV
    refine ⟨μ,c+d,hμ,fun t ht => ?_⟩
    rw [hd t ht,hc t ht]
    ring
  · rintro ⟨μ,c,hμ,hc⟩
    refine ⟨_,backward hM202 hμ,c,fun t ht => ?_⟩
    rw [hc t ht,Function.comp_apply,show affine (2-2*t) = t by unfold affine; ring,add_comm]

end Sphere.Proofs
