import SphereWork.M625.Unique
import SphereWork.M625.Tuning

/-!
# An interior minimum with 21 distinct edges

The exponent has already been fixed. Solve for the two coefficients at
the invariant pair (r², 0) and take r to zero through positive radii.
-/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


variable {L c δ : ℝ} {W : Family} {P : Profile}

theorem chart_ray {q : Plane} {r : ℝ} (h : Valid L c W P δ q (r • axis)) :
    chart (solution W q (r • axis)) = ray (W q) r := by
  unfold chart solution ray
  exact congrArg (pentChart (r • axis)) h.recovery.stable

/-- M613 is retained in the prescribed inputs. Its untuned fourth-order
bound is unnecessary here because M623 supplies the tuned Hessian. -/
theorem finish_model (hi : M611) (h : Model L c W P) (_ : M613) : M625 := by
  obtain ⟨δ,d⟩ := make_region h
  obtain ⟨a,ha,he⟩ := solve_parameters h
  let u := fun r : ℝ => ((r^2,0) : Plane)
  let q := fun r => a (u r)
  let z := fun r : ℝ => r • axis
  let x := fun r => solution W (q r) (z r)
  have hu : Tendsto u (𝓝 0) (𝓝 0) := by
    have ht := (show Continuous u by unfold u; fun_prop).tendsto 0
    rw [show u 0 = 0 from Prod.ext (by simp [u]) rfl] at ht
    exact ht
  have hq : Tendsto q (𝓝 0) (𝓝 0) := ha.comp hu
  have hz : Tendsto z (𝓝 0) (𝓝 0) := by
    have ht := (show Continuous z by unfold z; fun_prop).tendsto 0
    simpa [z] using ht
  have hw : Tendsto (graph W) (𝓝 0) (𝓝 0) := by
    simpa only [graph_zero h] using (graph_analytic h).continuousAt.tendsto
  have hx : Tendsto x (𝓝 0) (𝓝 0) :=
    hz.prodMk_nhds (hw.comp (hq.prodMk_nhds hz))
  have hX : Tendsto (chart ∘ x) (𝓝 0) (𝓝 bipyramid) := by
    simpa only [chart_zero] using (chart_analytic 0).continuousAt.tendsto.comp hx
  have hcfg := config_near (F := chart) (x := 0)
    (by rw [chart_zero]; exact h.minimum.1.1) (chart_analytic 0).continuousAt chart_unit
  have hpair := hq.prodMk_nhds hX
  have hlabel : Tendsto (fun r => (q r,r)) (𝓝 0) (𝓝 (0:Param)) :=
    hq.prodMk_nhds tendsto_id
  have hstep : ∀ᶠ r in 𝓝 (0:ℝ), 0 < r → M625 := by
    filter_upwards [hu.eventually he,hq.eventually h.coefficients,
      hq.norm.eventually (gt_mem_nhds (by simpa using d.pos : ‖(0:Plane)‖ < δ)),
      hx.norm.eventually (gt_mem_nhds (by simpa using d.pos : ‖(0:Slice)‖ < δ)),
      hx.eventually hcfg,hx.eventually (copies_near d.pos),hx.eventually frame_near,
      hpair.eventually (kernel_near h),hpair.eventually (localization h d.pos),
      hlabel.eventually (full_card h.family h.ring_sep)] with r hg hc hq' hx' hy ho hs hk hl hd
    intro hr
    have hz' : ‖z r‖ < δ := (norm_fst_le (x r)).trans_lt hx'
    have hstat : stationary P (q r) (z r) := by
      unfold stationary z
      rw [zero_phase hi]
      exact hg
    have hcard : (InnerValues (chart (x r))).ncard = 21 := by
      change (InnerValues (chart (solution W (q r) (r • axis)))).ncard = 21
      rw [chart_ray (d.valid (q r) _ hq' hz')]
      exact hd hr
    have hm := unique d hq' hz' hstat hcard ho (fibre_count hi hr) hy hl
    have hp := slice_positive d hq' hx' hstat (invariant_regular hi hr)
    exact ⟨L,c+(q r).2,(q r).1,chart (x r),h.L_pos,hc.1,hc.2,
      hm,restore hs hk hm.1 hp,hcard⟩
  obtain ⟨r,hr,hpos⟩ := ((hstep.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
    self_mem_nhdsWithin).exists
  exact hr hpos

end
end Sphere.Proofs.M625
