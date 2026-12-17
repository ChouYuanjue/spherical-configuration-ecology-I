import SphereWork.M560.Interior
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Filter Set
open scoped Topology RealInnerProductSpace BigOperators
namespace Sphere.Work.M560
open Sphere Sphere.Tasks

def mixed (s p η : ℝ) (t : ℝ) := rieszNormal p t + η * expPot s t

lemma lower_log_envelope {t p : ℝ} (ht : t < 1) (hp : 0 ≤ p) :
    rieszNormal 0 t ≤ rieszNormal p t := by
  rcases eq_or_lt_of_le hp with h | hp
  · rw [←h]
  have hpos : 0 < 1-t := sub_pos.mpr ht
  simp [rieszNormal,hp.ne']
  rw [Real.rpow_def_of_pos hpos]
  apply (le_div_iff₀ hp).2
  change -Real.log (1-t)*p ≤ Real.exp (Real.log (1-t)*(-p))-1
  linarith [Real.add_one_le_exp (Real.log (1-t) * (-p))]

lemma mixed_lower {s p η t : ℝ} (ht : t < 1) (hp : 0 ≤ p) (hη : 0 ≤ η) :
    -Real.log (1-t) ≤ mixed s p η t := by
  have h := lower_log_envelope ht hp
  rw [rieszNormal,if_pos rfl] at h
  have he : 0 ≤ expPot s t := (Real.exp_pos _).le
  unfold mixed
  linarith [mul_nonneg hη he]

lemma mixed_base_bound {s p η t : ℝ} (ht : t ∈ Set.Ico (-1:ℝ) 1) (hp : 0 ≤ p) (hη : 0 ≤ η) :
    -Real.log 2 ≤ mixed s p η t := by
  have h : Real.log (1-t) ≤ Real.log 2 :=
    Real.log_le_log (sub_pos.mpr ht.2) (by linarith [ht.1])
  exact (neg_le_neg h).trans (mixed_lower ht.2 hp hη)

lemma slope_exp_cont : Continuous (dslope Real.exp 0) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with h | h
  · subst x; exact continuousAt_dslope_same.mpr Real.differentiableAt_exp
  · exact (continuousAt_dslope_of_ne h).mpr Real.continuous_exp.continuousAt

lemma normalized_together {p t : ℝ} (ht : t < 1) :
    rieszNormal p t = (-Real.log (1-t))*dslope Real.exp 0 (p*(-Real.log (1-t))) := by
  have hz : 0 < 1-t := sub_pos.mpr ht
  by_cases hp : p = 0
  · subst p; simp [rieszNormal,dslope_same,Real.deriv_exp]
  have h := sub_smul_dslope Real.exp 0 (p*(-Real.log (1-t)))
  simp only [sub_zero,smul_eq_mul,Real.exp_zero] at h
  rw [rieszNormal,if_neg hp,Real.rpow_def_of_pos hz]
  rw [show Real.log (1-t)*(-p) = p*(-Real.log (1-t)) by ring]
  apply (div_eq_iff hp).2
  linarith only [h]

lemma normalized_continuous_at (p t : ℝ) (ht : t<1) :
    ContinuousAt (fun z : ℝ × ℝ => rieszNormal z.1 z.2) (p,t) := by
  have hv : (fun z : ℝ × ℝ => rieszNormal z.1 z.2) =ᶠ[𝓝 (p,t)]
      (fun z => (-Real.log (1-z.2))*dslope Real.exp 0 (z.1*(-Real.log (1-z.2)))) := by
    have hev : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,t), z.2 < 1 :=
      continuous_snd.continuousAt (Iio_mem_nhds ht)
    filter_upwards [hev] with z hz
    exact normalized_together hz
  apply (continuousAt_congr hv).mpr
  have hlog : ContinuousAt (fun z : ℝ × ℝ => -Real.log (1-z.2)) (p,t) :=
    ((continuousAt_const.sub continuous_snd.continuousAt).log (ne_of_gt (sub_pos.mpr ht))).neg
  exact hlog.mul (slope_exp_cont.continuousAt.comp (continuous_fst.continuousAt.mul hlog))

end Sphere.Work.M560
