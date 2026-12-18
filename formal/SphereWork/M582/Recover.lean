import SphereWork.M582.Capture
import SphereWork.M582.Lift
import SphereWork.M582.Penalty

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {X Y : Points 8} {f : ℝ → ℝ} {q H : ℝ}

/-- The extra pairs give a constant on the centred comparison domain. -/
private lemma comparison (m : Lowest (aug f q H) X) (sx : Centered X)
    (unique : ∀ Z : Points 8, Lowest (aug f q H) Z → shape Z = shape X)
    (Y : Points 8) (cy : Configuration Y) (sy : Centered Y) :
    Energy (dot (cappedPot f q 1 H)) X ≤ Energy (dot (cappedPot f q 1 H)) Y ∧
    (Energy (dot (cappedPot f q 1 H)) X = Energy (dot (cappedPot f q 1 H)) Y →
      shape X = shape Y) := by
  constructor
  · have h := m.2 _ cy.2
    rw [centered_eq f q H sx,centered_eq f q H sy] at h
    exact le_of_add_le_add_right h
  · intro e
    have a : aug f q H X = aug f q H Y := by
      rw [centered_eq f q H sx,centered_eq f q H sy,e]
    exact (unique Y ⟨cy.2,fun Z cz => a.symm.trans_le (m.2 Z cz)⟩).symm

set_option maxHeartbeats 680000 in
theorem recover (h501 : M501) (h507 : M507) (h512 : M512)
    (cap : Capped f q X) (rk : FullRank X) (tx : HasType X D2d [4,4])
    (hf : ContDiff ℝ 3 f) (hp : centeredPositive X q f) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ H in atTop, ∃ Y : Points 8, dist (shape Y) (shape X) < r ∧
      centeredRegular (cappedPot f q 1 H) Y ∧ HasType Y D2d [4,4] := by
  let e := coord (sectionSpace X)
  have cx := cap.feasible.1
  obtain ⟨b,hb,localMin⟩ := local_result e h512 cap rk tx hf hp
  obtain ⟨ρ,_,hρ,_,group,_⟩ := h501 _ _ _ _ cx rk tx
  have he : Tendsto e.symm (𝓝 (0 : sectionSpace X)) (𝓝 0) := by
    simpa using e.symm.continuous.tendsto 0
  have distNear : ∀ᶠ v in 𝓝 (0 : sectionSpace X),
      dist (shape (sliceMap X v)) (shape X) < r := by
    have c := (shape_lipschitz.continuous.comp (slice_smooth cx).continuous).dist
      (continuous_const (y := shape X))
    exact (c.tendsto 0).eventually (gt_mem_nhds (by simpa [slice_zero] using hr))
  have smallB : ∀ᶠ u in 𝓝 (0 : Vec _), u ∈ ball (0 : Vec (Module.finrank ℝ (sectionSpace X))) b :=
    ball_mem_nhds 0 hb
  have smallR : ∀ᶠ v in 𝓝 (0 : sectionSpace X), v ∈ ball (0 : sectionSpace X) ρ :=
    ball_mem_nhds 0 hρ
  have ev := (he.eventually smallB).and (smallR.and
    (distNear.and (he.eventually (lift_hessian e cx hf q))))
  obtain ⟨s,hs,all⟩ := Metric.eventually_nhds_iff.mp ev
  have size (v : sectionSpace X) (small : ‖v‖ < s) : ‖e.symm v‖ < b := by
    have h := (all (y := v) (by rwa [dist_zero_right])).1
    rwa [mem_ball,dist_zero_right] at h
  obtain ⟨δ,hδ,rep⟩ := align cx hs
  filter_upwards [localMin,locate h507 hf cap hδ] with H localH loc
  obtain ⟨x,_,_,uniq,hess⟩ := localH
  obtain ⟨small,m,unique,fix⟩ :=
    capture e cx size rep loc (lowest_exists hf q H cx.2) uniq
  obtain ⟨_,hρ',close,lift⟩ := all (y := e x) (by rwa [dist_zero_right])
  rw [mem_ball,dist_zero_right] at hρ'
  obtain ⟨cy,ty⟩ := group _ fix hρ'
  have sy := centered_of_type cy ty
  rw [e.symm_apply_apply] at lift
  exact ⟨chart e x,close,⟨cy,sy,comparison m sy unique,lift H cy sy m hess⟩,ty⟩

end Sphere.Proofs.M582Work
