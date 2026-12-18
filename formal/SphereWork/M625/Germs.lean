import SphereWork.M625.Reduction
import SphereWork.M625.Labels

/-!
# Uniqueness of the stable response and transfer of the radial derivative

The minimizing balls need not be the same. Both responses tend to zero,
so their defining strict inequalities hold simultaneously for small z.
-/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


theorem zero_phase (hi : M611) (r : ℝ) :
    pentInvariant (r • axis) = (r^2,0) := by
  have h := hi.2.1 r φ
  rw [show 10*φ = Real.pi/2 by unfold φ; ring,Real.cos_pi_div_two,mul_zero] at h
  exact h

theorem same_response {f : ℝ → ℝ} {W W' : Plane → V} {P P' : Plane → ℝ}
    (hw : reducedPent f W P) (hw' : reducedPent f W' P') :
    ∀ᶠ z in 𝓝 0, W z = W' z ∧ P (pentInvariant z) = P' (pentInvariant z) := by
  have ht : Tendsto W (𝓝 0) (𝓝 0) := by simpa only [hw.1] using hw.2.1.continuousAt.tendsto
  have ht' : Tendsto W' (𝓝 0) (𝓝 0) := by simpa only [hw'.1] using hw'.2.1.continuousAt.tendsto
  obtain ⟨_,_,_,d,hd,h⟩ := hw
  obtain ⟨_,_,_,d',hd',h'⟩ := hw'
  filter_upwards [Metric.ball_mem_nhds (0:Plane) hd,Metric.ball_mem_nhds (0:Plane) hd',
    ht.eventually (Metric.ball_mem_nhds (0:V) hd'),
    ht'.eventually (Metric.ball_mem_nhds (0:V) hd)] with z hz hz' hv hv'
  simp only [Metric.mem_ball,dist_zero_right] at hz hz' hv hv'
  obtain ⟨hs,_,he,hl⟩ := h z hz
  obtain ⟨hs',_,he',hl'⟩ := h' z hz'
  have eq : W z = W' z := by
    by_contra hn
    have ha := hl _ hs' hv' (Ne.symm hn)
    have hb := hl' _ hs hv hn
    rw [← he'] at ha
    rw [← he] at hb
    exact ha.not_ge hb.le
  exact ⟨eq,by rw [he,he',eq]⟩

theorem same_radial (hi : M611) {f : ℝ → ℝ} {W W' : Plane → V} {P P' : Plane → ℝ}
    (hw : reducedPent f W P) (hw' : reducedPent f W' P') :
    radialDer P 1 = radialDer P' 1 := by
  have ht : Tendsto (fun s : ℝ => Real.sqrt s • axis) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => Real.sqrt s • axis) by fun_prop).tendsto 0
  have he : (fun s => P (s,0)) =ᶠ[𝓝[≥] 0] fun s => P' (s,0) := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [ht.eventually (same_response hw hw')] with s hs hpos
    have hv := hs.2
    rw [zero_phase hi,Real.sq_sqrt hpos] at hv
    exact hv
  have hd {R : Plane → ℝ} (ha : AnalyticAt ℝ R 0) :
      HasDerivWithinAt (fun s => R (s,0)) (radialDer R 1) (Ici 0) 0 := by
    rw [radialDer,iteratedDeriv_one]
    have hg : DifferentiableAt ℝ (fun s => R (s,0)) 0 :=
      ha.differentiableAt.comp 0 (f := fun s : ℝ => (s,(0:ℝ))) (by fun_prop)
    exact hg.hasDerivAt.hasDerivWithinAt
  have h := (hd hw'.2.2.1).congr_of_eventuallyEq_of_mem he (mem_Ici.mpr le_rfl)
  exact ((hd hw.2.2.1).derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (h.derivWithin (uniqueDiffWithinAt_Ici _))

theorem untuned_reduction (hm : M610) (he : M612) :
    ∃ W P, reducedPent invOne W P := by
  let F := fun _ : Plane => invOne
  have ha : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : Plane × ℝ => F p.1 p.2) (0,t) := by
    rintro _ ⟨i,j,hij,rfl⟩
    have ht := (edge_le hij).trans_lt c1_lt
    have hx : AnalyticAt ℝ (fun x : Plane × ℝ => x.2) (0,⟪bipyramid i,bipyramid j⟫) :=
      (ContinuousLinearMap.snd ℝ Plane ℝ).analyticAt _
    unfold F invOne
    simp only [one_div]
    exact (analyticAt_const.sub hx).inv (sub_ne_zero.mpr ht.ne')
  obtain ⟨W,P,_,_,hr⟩ := he F ha hm.2.2.1
  exact ⟨W 0,P 0,hr.self_of_nhds.1⟩

theorem ring_jet {W : Family} {W' : Plane → V} {f : ℝ → ℝ} {P P' : Plane → ℝ}
    (hw : reducedPent f (W 0) P) (hw' : reducedPent f W' P')
    (p : Side) (i : Rim) :
    ringSecondJet W p i = iteratedDeriv 2 (fun r : ℝ =>
      let z := (r*Real.cos φ,r*Real.sin φ)
      let X := pentChart z (W' z)
      ⟪X (pentRingIndex i.val),X (pentRingIndex (i.val+hop p))⟫) 0 := by
  let v := fun (A : Plane → V) (r : ℝ) =>
    ⟪ray A r (pentRingIndex i.val),ray A r (pentRingIndex (i.val+hop p))⟫
  have ht : Tendsto (fun r : ℝ => r • axis) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => r • axis) by fun_prop).tendsto 0
  have he : v (W 0) =ᶠ[𝓝 0] v W' := by
    filter_upwards [ht.eventually (same_response hw hw')] with r hr
    unfold v ray
    rw [hr.1]
  have h := he.iteratedDeriv_eq 2
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one] at h
  exact h

end
end Sphere.Proofs.M625
