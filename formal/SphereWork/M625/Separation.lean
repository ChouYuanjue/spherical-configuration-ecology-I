/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/Separation.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. Both perturbation coordinates now vary in the uniform estimates.
-/
import SphereWork.M625.Block
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace Sphere.Proofs.M625
open Filter Set
open scoped Topology

/-- Uniformly shrink a neighbourhood so that each segment at fixed parameter
from radius zero to the indicated positive radius stays in the neighbourhood. -/
private theorem segments {P : Plane × ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0 : Plane × ℝ), P x) :
    ∀ᶠ x in 𝓝 (0 : Plane × ℝ), ∀ t ∈ Icc 0 x.2, P (x.1,t) := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : Plane × ℝ) hε] with x hx t ht
  apply he
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hx
  rw [dist_zero_right,Prod.norm_def,max_lt_iff]
  refine ⟨hx.1, ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact ht.2.trans_lt ((le_abs_self x.2).trans_lt hx.2)

def radial (f : Plane × ℝ → ℝ) (x : Plane × ℝ) : ℝ :=
  deriv (fun r => f (x.1,r)) x.2

def regular (f : Plane × ℝ → ℝ) : Prop :=
  ∀ᶠ x in 𝓝 (0 : Plane × ℝ), DifferentiableAt ℝ (fun r => f (x.1,r)) x.2

def separated (f g : Plane × ℝ → ℝ) : Prop :=
  ∀ᶠ x in 𝓝 (0 : Plane × ℝ), 0 < x.2 → f x ≠ g x

theorem separated.base {f g : Plane × ℝ → ℝ} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) (h : f 0 ≠ g 0) : separated f g := by
  filter_upwards [(hf.ne_iff_eventually_ne hg).mp h] with x hx _
  exact hx

/-- One application of Rolle's theorem, uniform in the perturbation parameter. -/
theorem separated.step {f g : Plane × ℝ → ℝ} (hf : regular f) (hg : regular g)
    (h0 : ∀ᶠ q in 𝓝 (0 : Plane), f (q,0) = g (q,0))
    (h : separated (radial f) (radial g)) : separated f g := by
  have hp : ∀ᶠ x in 𝓝 (0 : Plane × ℝ), f (x.1,0) = g (x.1,0) :=
    (continuous_fst.tendsto (0 : Plane × ℝ)).eventually h0
  filter_upwards [segments hf, segments hg, hp, segments h] with x af ag ax ah hr he
  let u : ℝ → ℝ := fun t => f (x.1,t) - g (x.1,t)
  have hd (t : ℝ) (ht : t ∈ Icc 0 x.2) :
      HasDerivAt u (radial f (x.1,t) - radial g (x.1,t)) t :=
    (af t ht).hasDerivAt.sub (ag t ht).hasDerivAt
  have hc : ContinuousOn u (Icc 0 x.2) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hu : u 0 = u x.2 := by simp [u,ax,he]
  obtain ⟨c,hc',hz⟩ := exists_hasDerivAt_eq_zero hr hc hu
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  exact ah c (Ioo_subset_Icc_self hc') hc'.1 (sub_eq_zero.mp hz)

/-- Finitely many pairwise estimates give a single neighbourhood. -/
theorem joint_injective {ι : Type} [Fintype ι] (v : ι → Plane × ℝ → ℝ)
    (h : ∀ i j, i ≠ j → separated (v i) (v j)) :
    ∀ᶠ x in 𝓝 (0 : Plane × ℝ), 0 < x.2 → Function.Injective (fun i => v i x) := by
  have h' : ∀ i j, ∀ᶠ x in 𝓝 (0 : Plane × ℝ), i ≠ j → 0 < x.2 → v i x ≠ v j x := by
    intro i j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    · exact (h i j e).mono fun _ hx _ => hx
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h' i)] with x hx hr
  exact fun i j he => Classical.byContradiction fun hn => hx i j hn hr he

end Sphere.Proofs.M625
