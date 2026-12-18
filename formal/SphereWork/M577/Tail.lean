import SphereWork.M577.Heron
import SphereWork.M577.Angular

noncomputable section
namespace Sphere.Proofs.M577Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {F : Points 8 → ℝ} {g : ℝ → Points 8} {θ : ℝ}

private lemma along (hf : ContDiff ℝ 2 F) (hg : ContDiffAt ℝ 2 g θ) (a : ℝ) :
    iteratedDeriv 2 (fun t => a * F (g t)) θ =
      a * (fderiv ℝ (fderiv ℝ F) (g θ) (deriv g θ) (deriv g θ) +
        fderiv ℝ F (g θ) (iteratedDeriv 2 g θ)) := by
  have df := hf.differentiable (by norm_num)
  have dg := (hg.differentiableAt (by norm_num)).hasDerivAt
  have e : deriv (fun t => a * F (g t)) =ᶠ[𝓝 θ]
      fun t => a * fderiv ℝ F (g t) (deriv g t) := by
    filter_upwards [hg.eventually (by norm_num)] with t ht
    exact (((df (g t)).hasFDerivAt.comp_hasDerivAt t
      (ht.differentiableAt (by norm_num)).hasDerivAt).const_mul a).deriv
  have ddf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h₁ := (ddf (g θ)).hasFDerivAt.comp_hasDerivAt θ dg
  have h₂ := ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  rw [iteratedDeriv_succ,iteratedDeriv_one,e.deriv.eq_of_nhds,iteratedDeriv_succ,
    iteratedDeriv_one]
  exact ((h₁.clm_apply h₂).const_mul a).deriv

lemma remainder_smooth (s : ℝ) : ContDiff ℝ 2 (expTailEnergy (n := 8) 3 s) := by
  have smooth (i j : Fin 8) : ContDiff ℝ 2 (fun X : Points 8 => ⟪X i,X j⟫) := by
    apply ContDiff.inner <;> fun_prop
  unfold expTailEnergy moment Energy dot expPot
  fun_prop

lemma tail_smooth (s : ℝ) : ContDiff ℝ 2 (tail s) := by
  exact contDiff_const.mul (remainder_smooth s)

private lemma norm_along (hf : ContDiff ℝ 2 F) (hg : ContDiffAt ℝ 2 g θ)
    {a c d : ℝ} (ha : 0 ≤ a)
    (hc : ‖iteratedFDeriv ℝ 1 F (g θ)‖ ≤ c) (hd : ‖iteratedFDeriv ℝ 2 F (g θ)‖ ≤ d) :
    |iteratedDeriv 2 (fun t => a * F (g t)) θ| ≤
      a * (d * ‖deriv g θ‖^2 + c * ‖iteratedDeriv 2 g θ‖) := by
  rw [along hf hg,abs_mul,abs_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [← Real.norm_eq_abs]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at hd
    rw [sq,← mul_assoc]
    exact ContinuousLinearMap.le_of_opNorm_le _
      ((fderiv ℝ (fderiv ℝ F) (g θ)).le_of_opNorm_le hd _) _
  · rw [norm_iteratedFDeriv_one] at hc
    exact ContinuousLinearMap.le_of_opNorm_le _ hc _

def tailFactor (B : Branch) (a b : ℝ) (p : Param) : ℝ :=
  2 * (b * ‖angular B.curve p‖^2 + a * ‖curvature B.curve p‖)

lemma tailFactor_cont (B : Branch) (a b : ℝ) : ContinuousAt (tailFactor B a b) 0 :=
  continuousAt_const.mul ((continuousAt_const.mul
    ((angular_continuous B.curve_smooth).norm.pow 2)).add
    (continuousAt_const.mul (curvature_continuous B.curve_smooth).norm))

/-- Both terms in the second derivative of the remainder are controlled
by the ambient derivative estimates in M124. The bound includes s = 0. -/
lemma tail_bound (hM124 : M124) (B : Branch) :
    ∃ a b : ℝ, ∀ p : Param, ContDiffAt ℝ 2 B.curve p → UnitPoints (B.curve p) →
      ∀ s : ℝ, |s| ≤ 1 →
        |iteratedDeriv 2 (fun t => tail s (B.curve (p.1,t))) p.2| ≤
          tailFactor B a b p * s^2 := by
  obtain ⟨a,_,ha⟩ := hM124 8 3 1
  obtain ⟨b,_,hb⟩ := hM124 8 3 2
  refine ⟨a,b,?_⟩
  intro p hc hu s hs
  have h₁ := ha s hs (B.curve p) hu
  have h₂ := hb s hs (B.curve p) hu
  have h := norm_along (remainder_smooth s) (slice_smooth hc)
    (show 0 ≤ 2 / s^2 by positivity) h₁ h₂
  apply h.trans
  unfold tailFactor angular curvature
  rw [show (3:ℕ)+1 = 4 by rfl,show |s|^4 = s^4 by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_abs,pow_mul]]
  by_cases he : s = 0
  · simp [he]
  · field_simp
    exact le_of_eq (by ring)

end Sphere.Proofs.M577Work
