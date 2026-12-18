import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace Sphere.Proofs.M618Work
open Filter Set
open scoped Topology

/-- Uniformly shrink a neighbourhood so that each segment at fixed parameter
from radius zero to the indicated positive radius stays in the neighbourhood. -/
private theorem segments {P : ℝ × ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), P x) :
    ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ t ∈ Icc 0 x.2, P (x.1,t) := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hε] with x hx t ht
  apply he
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hx
  rw [dist_zero_right,Prod.norm_def,max_lt_iff]
  refine ⟨hx.1, ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact ht.2.trans_lt ((le_abs_self x.2).trans_lt hx.2)

def radial (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun r => f (x.1,r)) x.2

def regular (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ (fun r => f (x.1,r)) x.2

def separated (f g : ℝ × ℝ → ℝ) : Prop :=
  ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), 0 < x.2 → f x ≠ g x

theorem separated.base {f g : ℝ × ℝ → ℝ} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) (h : f 0 ≠ g 0) : separated f g := by
  filter_upwards [(hf.ne_iff_eventually_ne hg).mp h] with x hx _
  exact hx

/-- One application of Rolle's theorem, uniform in the perturbation parameter. -/
theorem separated.step {f g : ℝ × ℝ → ℝ} (hf : regular f) (hg : regular g)
    (h0 : ∀ᶠ q in 𝓝 (0 : ℝ), f (q,0) = g (q,0))
    (h : separated (radial f) (radial g)) : separated f g := by
  have hp : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), f (x.1,0) = g (x.1,0) :=
    (continuous_fst.tendsto (0 : ℝ × ℝ)).eventually h0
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
theorem joint_injective {ι : Type} [Fintype ι] (v : ι → ℝ × ℝ → ℝ)
    (h : ∀ i j, i ≠ j → separated (v i) (v j)) :
    ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), 0 < x.2 → Function.Injective (fun i => v i x) := by
  have h' : ∀ i j, ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), i ≠ j → 0 < x.2 → v i x ≠ v j x := by
    intro i j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    · exact (h i j e).mono fun _ hx _ => hx
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h' i)] with x hx hr
  exact fun i j he => Classical.byContradiction fun hn => hx i j hn hr he

end Sphere.Proofs.M618Work
