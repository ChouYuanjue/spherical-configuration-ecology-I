import SphereTasks.Part2
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace Sphere.Proofs
open Sphere.Tasks

namespace M228Aux

def F (μ : Measure ℝ) (p : ℝ → ℝ) (x : ℝ) := ∫ t, p t * expPot t x ∂μ

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p : ℝ → ℝ}

lemma integrable (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hp : Continuous p) (x : ℝ) : Integrable (fun t => p t * expPot t x) μ := by
  have h : ∀ᵐ t ∂μ, t ∈ Set.Icc (-1 : ℝ) 1 := ae_iff.mpr hμ
  have hc : Continuous (fun t => p t * expPot t x) := by unfold expPot; fun_prop
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact hc.continuousOn.integrableOn_compact isCompact_Icc

/-- Use one compact rectangle for the local derivative bound, for any weight. -/
lemma derive (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hp : Continuous p) (x : ℝ) :
    HasDerivAt (F μ p) (F μ (fun t => t * p t) x) x := by
  let K := Set.Icc (-1 : ℝ) 1
  let I := Set.Icc (x-1) (x+1)
  have hc : Continuous (fun z : ℝ × ℝ => z.1 * p z.1 * expPot z.1 z.2) := by
    unfold expPot; fun_prop
  obtain ⟨C,hC⟩ := (show IsCompact (K ×ˢ I) from
    isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn
  have h : ∀ᵐ t ∂μ, t ∈ K := ae_iff.mpr hμ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (𝕜 := ℝ) (x₀ := x) (s := I) (bound := fun _ => C)
    (F := fun y t => p t * expPot t y) (F' := fun y t => t * p t * expPot t y)
    (Icc_mem_nhds (by linarith) (by linarith)) ?_ (integrable hμ hp x) ?_ ?_
    (integrable_const C) ?_).2
  · filter_upwards with y
    exact (integrable hμ hp y).aestronglyMeasurable
  · exact (integrable hμ (continuous_id.mul hp) x).aestronglyMeasurable
  · filter_upwards [h] with t ht y hy
    exact hC (t,y) ⟨ht,hy⟩
  · filter_upwards with t y _
    have hd : HasDerivAt (fun s : ℝ => t*s) t y := by
      simpa using (hasDerivAt_id' y).const_mul t
    unfold expPot
    convert hd.exp.const_mul (p t) using 1
    ring

lemma step (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (hp : Continuous p) (z x : ℝ) :
    F μ (fun t => t * p t) x - z * F μ p x = F μ (fun t => (t-z) * p t) x := by
  unfold F
  rw [← integral_const_mul, ← integral_sub (integrable (p := fun t => t * p t) hμ (by fun_prop) x)
    ((integrable hμ hp x).const_mul z)]
  apply integral_congr_ae
  filter_upwards with t
  ring

lemma diff (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (a : List ℝ) (hp : Continuous p) :
    diffFactors a (F μ p - F ν p) =
      F μ (fun t => (a.map (fun z => t-z)).prod * p t) -
      F ν (fun t => (a.map (fun z => t-z)).prod * p t) := by
  induction a generalizing p with
  | nil => simp [diffFactors]
  | cons z a ih =>
    have h1 : (fun x => deriv (F μ p - F ν p) x - z * ((F μ p - F ν p) x)) =
        F μ (fun t => (t-z) * p t) - F ν (fun t => (t-z) * p t) := by
      funext x
      rw [((derive hμ hp x).sub (derive hν hp x)).deriv]
      simp only [Pi.sub_apply, ← step hμ hp, ← step hν hp]
      ring
    rw [diffFactors, h1, ih (by fun_prop)]
    simp only [List.map_cons, List.prod_cons, mul_assoc, mul_left_comm]

lemma smooth (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (k : ℕ) (hp : Continuous p) :
    Differentiable ℝ (iteratedDeriv k (F μ p - F ν p)) := by
  induction k generalizing p with
  | zero =>
    rw [iteratedDeriv_zero]
    exact fun x => ((derive hμ hp x).sub (derive hν hp x)).differentiableAt
  | succ k ih =>
    have h : deriv (F μ p - F ν p) =
        F μ (fun t => t * p t) - F ν (fun t => t * p t) :=
      funext fun x => ((derive hμ hp x).sub (derive hν hp x)).deriv
    rw [iteratedDeriv_succ',h]
    exact ih (by fun_prop)

lemma one (ρ : Measure ℝ) : F ρ (fun _ => 1) = Laplace ρ := by
  funext x
  simp [F,Laplace]

lemma formula (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (a : List ℝ) : diffFactors a (Laplace μ - Laplace ν) =
      weightedLaplace μ a - weightedLaplace ν a := by
  simpa [one] using!
    diff hμ hν a (p := fun _ => 1) continuous_const

lemma positive (hM205 : M205) (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (a : List ℝ)
    (h : ∀ x, 0 < weightedLaplace μ a x - weightedLaplace ν a x) :
    ZeroBound (Laplace μ - Laplace ν) Set.univ a.length := by
  refine ((hM205 a _).1 ?_ ?_).1
  · intro k
    simpa [one] using smooth hμ hν k (p := fun _ => 1) continuous_const
  · rw [formula hμ hν]
    exact h

end M228Aux

open M228Aux

theorem verifiedM228 (hM205 : M205) : M228 := by
  intro μ ν a hfin hfin' hμ hν
  refine ⟨formula hμ hν a,?_⟩
  rintro (hp|hn)
  · exact positive hM205 hμ hν a hp
  · have h := positive hM205 hν hμ a (fun x => sub_pos.mpr (sub_neg.mp (hn x)))
    rw [← neg_sub] at h
    intro k t r ht hr
    apply h k t r ht
    intro i
    refine ⟨(hr i).1,(hr i).2.1,fun j hj => ?_⟩
    rw [iteratedDeriv_neg]
    exact neg_eq_zero.mpr ((hr i).2.2 j hj)

end Sphere.Proofs
