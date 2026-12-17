import SphereTasks.Part1B
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace ContDiff
namespace M124Work

/-- Removing the first q powers leaves an entire function after factoring
    out the q-th power. The construction also works at zero. -/
private lemma remainder (q : ℕ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t : ℝ,
      Real.exp t - ∑ k ∈ Finset.range q, t^k / (k.factorial : ℝ) = t^q * g t := by
  let c := fun k : ℕ => ((k+q).factorial : ℝ)⁻¹
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hr : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    refine Summable.of_nonneg_of_le (fun k => by positivity) ?_
      (NormedSpace.expSeries_div_summable (r : ℝ))
    intro k
    have h : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h' : (k.factorial : ℝ) ≤ ((k+q).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k q)
    dsimp [p,c]
    rw [FormalMultilinearSeries.ofScalars_norm,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      mul_comm,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) h h'
  have h := p.hasFPowerSeriesOnBall (by simp [hr])
  have ha := h.analyticOnNhd
  rw [hr,Metric.eball_top] at ha
  refine ⟨p.sum,ha.contDiff,fun t => ?_⟩
  have e := (hasSum_nat_add_iff' q).mpr (NormedSpace.expSeries_div_hasSum_exp t)
  rw [Real.exp_eq_exp_ℝ]
  refine e.unique ?_
  refine ((p.hasSum (x := t) (by rw [hr,Metric.eball_top]; trivial)).mul_left (t^q)).congr_fun
    fun k => ?_
  dsimp [p]
  rw [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,pow_add]
  unfold c
  ring

variable {n : ℕ}

/-- Smoothness in the product coordinates persists under differentiation
    in the configuration variable alone. -/
private lemma joint (f : ℝ → Points n → ℝ) (hf : ContDiff ℝ ∞ (Function.uncurry f)) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × Points n => iteratedFDeriv ℝ j (f p.1) p.2) := by
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ (Points n) ℝ).symm.contDiff.comp hf
  | succ j ih =>
    have hd : ContDiff ℝ ∞ (Function.uncurry
        (fun p : ℝ × Points n => iteratedFDeriv ℝ j (f p.1))) :=
      ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    exact (LinearIsometryEquiv.contDiff _).comp (hd.fderiv contDiff_snd (by simp))

private lemma factor (q : ℕ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (eg : ∀ t : ℝ, Real.exp t - ∑ k ∈ Finset.range q, t^k / (k.factorial : ℝ) = t^q * g t) :
    ∃ f : ℝ → Points n → ℝ, ContDiff ℝ ∞ (Function.uncurry f) ∧
      ∀ (s : ℝ) (X : Points n), Energy (dot (expPot s)) X -
        ∑ k ∈ Finset.range q, s^k / (k.factorial : ℝ) * moment X k = s^q * f s X := by
  refine ⟨fun s => Energy (dot fun t => t^q * g (s*t)),?_,?_⟩
  · unfold Function.uncurry Energy dot
    refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    have hi (i : Fin n) : ContDiff ℝ ∞ (fun p : ℝ × Points n => p.2 i) :=
      (contDiff_apply ℝ (fun _ : Fin n => E) i).comp contDiff_snd
    have d := (hi i).inner ℝ (hi j)
    exact (d.pow q).mul (hg.comp (contDiff_fst.mul d))
  · intro s X
    simp only [Energy,moment,dot,expPot,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range q),←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := Finset.range q),←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have eq (t : ℝ) (k : ℕ) : s^k / (k.factorial : ℝ) * t^k = (s*t)^k / (k.factorial : ℝ) :=
      by rw [mul_pow]; ring
    simp_rw [eq]
    rw [eg,mul_pow,mul_assoc]

end M124Work

theorem verifiedM124 : M124 := by
  intro n p j
  obtain ⟨g,hg,eg⟩ := M124Work.remainder (p+1)
  obtain ⟨f,hf,ef⟩ := M124Work.factor (n := n) (p+1) g hg eg
  have hd := M124Work.joint f hf j
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℝ × Points n) 1).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),fun s hs X hx => ?_⟩
  have mem : (s,X) ∈ Metric.closedBall (0 : ℝ × Points n) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (by simpa using hs) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hx i).le)
  have d : ContDiff ℝ j (f s) := (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have eq : expTailEnergy (n := n) p s = s^(p+1) • f s := funext (ef s)
  rw [eq,iteratedFDeriv_const_smul_apply d.contDiffAt,norm_smul,norm_pow,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC _ mem).trans (le_max_left _ _)) (by positivity)

end Sphere.Proofs
