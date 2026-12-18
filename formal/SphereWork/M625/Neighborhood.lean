import SphereWork.M625.Recovery

/-! # Simultaneous control on a fixed neighborhood of the slice -/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


def lifted (L c : ℝ) (q : Plane) (x : Slice) := energy L c ((q,x.1),x.2)

def solution (W : Family) (q z : Plane) : Slice := (z,graph W (q,z))

def stationary (P : Profile) (q z : Plane) : Prop := grad (flat P) (q,pentInvariant z) = 0

structure Valid (L c : ℝ) (W : Family) (P : Profile) (δ : ℝ) (q z : Plane) : Prop where
  recovery : GraphAt L c W P (q,z)
  stable_an : AnalyticAt ℝ (energy L c) ((q,z),graph W (q,z))
  stable_pd : Positive (energy L c) ((q,z),graph W (q,z))
  pure_an : AnalyticAt ℝ (flat P) (q,pentInvariant z)
  pure_pd : Positive (flat P) (q,pentInvariant z)
  stable_min : ∀ w : S, ‖w‖ < δ → w ≠ graph W (q,z) →
    P q (pentInvariant z) < lifted L c q (z,w)
  pure_min : stationary P q z → ∀ y : Plane, ‖y‖ < δ → pentInvariant y ≠ pentInvariant z →
    P q (pentInvariant z) < P q (pentInvariant y)

structure Region (L c : ℝ) (W : Family) (P : Profile) (δ : ℝ) : Prop where
  pos : 0 < δ
  valid : ∀ q z : Plane, ‖q‖ < δ → ‖z‖ < δ → Valid L c W P δ q z

theorem make_region {L c : ℝ} {W : Family} {P : Profile} (h : Model L c W P) :
    ∃ δ, Region L c W P δ := by
  obtain ⟨r,hr,hs⟩ := strict_near (energy_analytic h) (energy_positive h)
  obtain ⟨s,ht,hi⟩ := strict_near (f := flat P) h.analyticP h.positive
  have hu := (graph_analytic h).continuousAt.tendsto
  rw [graph_zero h] at hu
  have hv := (invariant_analytic 0).continuousAt.tendsto
  rw [invariant_zero] at hv
  have hsub : ∀ᶠ x in 𝓝 (0:Key), ‖pentInvariant x.2‖ < s :=
    (hv.comp (continuous_snd.tendsto (0:Key))).norm.eventually (gt_mem_nhds (by simpa using ht))
  have hg : ∀ᶠ x in 𝓝 (0:Key), ‖graph W x‖ < r :=
    hu.norm.eventually (gt_mem_nhds (by simpa using hr))
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp ((graph_near h).and (hg.and hsub))
  let δ := min ε (min r s)
  have hδ : 0 < δ := by unfold δ; positivity
  have hr' : δ ≤ r := min_le_of_right_le (min_le_left _ _)
  have hs' : δ ≤ s := min_le_of_right_le (min_le_right _ _)
  have hb (q z : Plane) (hq : ‖q‖ < δ) (hz : ‖z‖ < δ) := hball (y := (q,z))
    (by rw [dist_zero_right,Prod.norm_def]; exact (max_lt hq hz).trans_le (min_le_left _ _))
  refine ⟨δ,hδ,fun q z hq hz => ?_⟩
  obtain ⟨hgraph,hu',hv'⟩ := hb q z hq hz
  have hp := hs (q,z) (graph W (q,z)) (by
    rw [Prod.norm_def]
    exact (max_lt hq hz).trans_le hr') hu'
  have hq' := hi q (pentInvariant z) (hq.trans_le hs') hv'
  refine ⟨hgraph,hp.1,hp.2.1,hq'.1,hq'.2.1,?_,?_⟩
  · intro w hw hn
    exact hgraph.value.symm.trans_lt (hp.2.2 hgraph.stationary w (hw.trans_le hr') hn)
  · intro hstat y hy hn
    exact hq'.2.2 hstat (pentInvariant y) (hb q y hq hy).2.2 hn

variable {L c δ : ℝ} {W : Family} {P : Profile} {q z : Plane}

theorem Valid.lower (a : Valid L c W P δ q z) (w : S) (hw : ‖w‖ < δ) :
    P q (pentInvariant z) ≤ lifted L c q (z,w) := by
  by_cases he : w = graph W (q,z)
  · subst w
    exact a.recovery.value.symm.le
  exact (a.stable_min w hw he).le

theorem Region.rigidity (d : Region L c W P δ) (hq : ‖q‖ < δ) (hz : ‖z‖ < δ)
    (hg : stationary P q z) {x : Slice} (hx : ‖x‖ < δ)
    (he : lifted L c q x ≤ lifted L c q (solution W q z)) :
    pentInvariant x.1 = pentInvariant z ∧ x = solution W q x.1 := by
  rw [Prod.norm_def,max_lt_iff] at hx
  have h := d.valid q z hq hz
  have h' := d.valid q x.1 hq hx.1
  have hl : lifted L c q x ≤ P q (pentInvariant z) := he.trans_eq h.recovery.value
  have ha : pentInvariant x.1 = pentInvariant z := by
    by_contra hn
    exact (h.pure_min hg _ hx.1 hn).not_ge ((h'.lower _ hx.2).trans hl)
  refine ⟨ha,Prod.ext rfl ?_⟩
  by_contra hn
  rw [← ha] at hl
  exact (h'.stable_min x.2 hx.2 hn).not_ge hl

end
end Sphere.Proofs.M625
