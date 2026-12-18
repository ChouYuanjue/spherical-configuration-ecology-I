import SphereWork.M564.Model

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open MeasureTheory


structure Batch where
  μ : ℕ → Measure ℝ
  ε : ℕ → ℝ
  tends : Tendsto ε atTop (𝓝 0)
  pos : ∀ j, 0 < ε j
  bound : ∀ j, ε j ≤ 1
  sm : ∀ j, smallMeasure (μ j) (ε j)

private lemma first_small {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {X : ℕ → U} {R : ℕ → U → W}
    (h : Tendsto (fun j => ‖iteratedFDeriv ℝ 1 (R j) (X j)‖) atTop (𝓝 0)) :
    Tendsto (fun j => fderiv ℝ (R j) (X j)) atTop (𝓝 0) := by
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [norm_iteratedFDeriv_one] using h)

private lemma second_small {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {X : ℕ → U} {R : ℕ → U → ℝ}
    (h : Tendsto (fun j => ‖iteratedFDeriv ℝ 2 (R j) (X j)‖) atTop (𝓝 0)) :
    Tendsto (fun j => fderiv ℝ (fderiv ℝ (R j)) (X j)) atTop (𝓝 0) := by
  refine first_small (X := X) (R := fun j => fderiv ℝ (R j)) ?_
  simpa only [norm_iteratedFDeriv_fderiv] using h

namespace Batch

variable (S : Batch) (h561 : M561)
include h561

lemma apos (j k : ℕ) : 0 < atomMoment (S.μ j) k :=
  (h561.1 _ _ (S.pos j) (S.sm j) k).1

lemma ratio (j k : ℕ) :
    atomMoment (S.μ j) (k+1) ≤ S.ε j * atomMoment (S.μ j) k := by
  have p := mul_pos (S.pos j) (S.apos h561 j k)
  exact (h561.1 _ _ (S.pos j) (S.sm j) k).2.trans
    (div_le_self p.le (by simp))

lemma lower_top : Tendsto (fun j => lower (S.μ j)) atTop atTop := by
  let a (j k : ℕ) := atomMoment (S.μ j) k
  have t : Tendsto (fun j => a j 4 / a j 3) atTop (𝓝[>] 0) := by
    have p (j) : 0 < a j 4 / a j 3 := div_pos (S.apos h561 j _) (S.apos h561 j _)
    exact tendsto_nhdsWithin_iff.mpr
      ⟨squeeze_zero (fun j => (p j).le)
        (fun j => (div_le_iff₀ (S.apos h561 j 3)).mpr (S.ratio h561 j 3)) S.tends,
        Eventually.of_forall p⟩
  simpa only [a,lower,Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp t

lemma growth (i : Fin 8) : (∀ j, 0 < D (S.μ j) i) ∧
    Tendsto (fun j => lower (S.μ j) / D (S.μ j) i) atTop (𝓝 0) := by
  have e (j) : atomMoment (S.μ j) 2 ≤ atomMoment (S.μ j) 1 := by
    exact (S.ratio h561 j 1).trans
      (mul_le_of_le_one_left (S.apos h561 j 1).le (S.bound j))
  let a j := atomMoment (S.μ j) (if i.val < 3 then 1 else 2)
  have p (j) : 0 < a j := S.apos h561 j _
  have b (j) : atomMoment (S.μ j) 2 ≤ a j := by
    unfold a
    split
    · exact e j
    · exact le_rfl
  have d (j) : D (S.μ j) i = a j / atomMoment (S.μ j) 4 := by
    unfold D weights a
    split <;> rfl
  have r (j) : lower (S.μ j) / D (S.μ j) i = atomMoment (S.μ j) 3 / a j := by
    rw [d,lower,div_div_div_cancel_right₀ (S.apos h561 j 4).ne']
  refine ⟨fun j => by rw [d]; exact div_pos (p j) (S.apos h561 j 4),?_⟩
  simp only [r]
  exact squeeze_zero (fun j => (div_pos (S.apos h561 j 3) (p j)).le)
    (fun j => (div_le_iff₀ (p j)).mpr ((S.ratio h561 j 2).trans
      (mul_le_mul_of_nonneg_left (b j) (S.pos j).le))) S.tends

lemma vanishes (X : ℕ → Points 8) (u : ∀ j, UnitPoints (X j)) (k : ℕ) :
    Tendsto (fun j => ‖iteratedFDeriv ℝ k (softRemainder (S.μ j)) (X j)‖) atTop (𝓝 0) := by
  obtain ⟨c,_,h⟩ := h561.2 k
  exact squeeze_zero (fun j => norm_nonneg _)
    (fun j => h (S.μ j) (S.ε j) (S.pos j) (S.bound j) (S.sm j) _ (u j))
    (by simpa only [mul_zero] using S.tends.const_mul c)

lemma limits (C : Coords) (h201 : M201) (z : ℕ → Z) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun j => fderiv ℝ (C.rest (S.μ j)) (z j)) atTop (𝓝 (fderiv ℝ C.P 0)) ∧
    Tendsto (fun j => fderiv ℝ (fderiv ℝ (C.rest (S.μ j))) (z j)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ C.P) 0)) := by
  refine remainder_limit (R := fun j => softRemainder (S.μ j)) C.P_reg C.pts_reg hz ?_ ?_ ?_
  · filter_upwards [hz.eventually C.config] with j hj
    exact soft_reg h201 (S.sm j).1 hj
  · exact first_small (R := fun j => softRemainder (S.μ j)) (X := fun j => C.pts (z j))
      (S.vanishes h561 _ (fun _ => C.unit _) 1)
  · exact second_small (R := fun j => softRemainder (S.μ j)) (X := fun j => C.pts (z j))
      (S.vanishes h561 _ (fun _ => C.unit _) 2)

end Batch

end Sphere.Proofs.M564Work
