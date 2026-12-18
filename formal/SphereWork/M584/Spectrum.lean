import SphereWork.M584.Energy
import Mathlib.Tactic.FinCases

noncomputable section
namespace Sphere.Proofs.M584Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {ε H B : ℝ}

lemma double_reg (ε H : ℝ) : ContDiff ℝ 3 (centeredDouble ε H) := by
  unfold centeredDouble cappedPot leftAtom
  dsimp
  fun_prop

lemma spectrum (he : 0 < ε) (hh : 0 < H) (hb : 0 < B) :
    FiniteSpectrum (centeredTriple ε H B) 3 := by
  let s := ε^((7:ℝ)/4)
  let q := 1/3-ε
  let ν := 1/B^2
  have sp : 0 < s := Real.rpow_pos_of_pos he _
  have np : 0 < ν := by unfold ν; positivity
  let w : Fin 3 → ℝ := ![2/s^2, 1/H * Real.exp (-(H*q)), B/ν]
  let l : Fin 3 → ℝ := ![s,H,ν]
  refine ⟨by decide,w,l,0,?_,?_⟩
  · intro j
    fin_cases j
    · change 0 < 2 / s^2 ∧ 0 < s
      exact ⟨by positivity,sp⟩
    · change 0 < 1/H * Real.exp (-(H*q)) ∧ 0 < H
      exact ⟨by positivity,hh⟩
    · change 0 < B/ν ∧ 0 < ν
      exact ⟨by positivity,np⟩
  intro t _
  rw [Fin.sum_univ_three,zero_add]
  change 2/s^2 * Real.exp (s*t) + 1/H * Real.exp (H*(t-q)) + B/ν * Real.exp (ν*t) =
    2/s^2 * Real.exp (s*t) + 1/H * Real.exp (-(H*q)) * Real.exp (H*t) + B/ν * Real.exp (ν*t)
  rw [show H*(t-q) = -(H*q)+H*t by ring,Real.exp_add,mul_assoc (1/H)]

lemma small_rate {s : ℝ} (hs : 0 < s) :
    ∀ᶠ B : ℝ in atTop, 0 < B ∧ 0 < 1/B^2 ∧ 1/B^2 < s := by
  have ev : Tendsto (fun B : ℝ => 1/B^2) atTop (𝓝 0) := by
    simpa only [one_div,inv_pow,zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  filter_upwards [eventually_gt_atTop (0:ℝ),ev.eventually (gt_mem_nhds hs)] with B b e
  exact ⟨b,by positivity,e⟩

end Sphere.Proofs.M584Work
