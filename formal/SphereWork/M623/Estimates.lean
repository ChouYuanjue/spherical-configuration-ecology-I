import SphereWork.M623.Control

/-!
# A positive determinant for the tuned Hessian

After subtracting the untuned values, divide the mean value identities by
h⁶. This yields a uniform bound for h² times the mixed derivative, while
h¹⁰ times the phase derivative is bounded below by a positive constant.
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


def mixedBound (hm : M610) (P₀ : Plane → ℝ) (b : ℝ) :=
  |mixedPent P₀| + b*crossBound hm

structure Bounds (hm : M610) (P₀ : Plane → ℝ) (c₀ h : ℝ) : Prop where
  control : ∀ x ∈ Icc 0 (3*c₀/2), Controlled hm (param h x)
  small : h^2 < 1
  phase : -(c₀*pentOmega)/4 < h^10 * phaseDer P₀ 2
  mixed : h^6 * mixedBound hm P₀ (3*c₀/2)^2 < 2*c₀*pentOmega

theorem bounds_near (hm : M610) (hs : M615) (hq : M613)
    {W₀ : Plane → V} {P₀ : Plane → ℝ} (hw : reducedPent invOne W₀ P₀)
    {c₀ : ℝ} (hc : 0 < c₀) : ∀ᶠ h in 𝓝 0, Bounds hm P₀ c₀ h := by
  have hω := omega_positive hs
  have ht : Continuous (fun h : ℝ => h^2) := by fun_prop
  have hu : Continuous (fun h : ℝ => h^10*phaseDer P₀ 2) := by fun_prop
  have hv : Continuous (fun h : ℝ => h^6*mixedBound hm P₀ (3*c₀/2)^2) := by fun_prop
  have ha : (0:ℝ)^2 < 1 := by norm_num
  have hb : -(c₀*pentOmega)/4 < 0^10*phaseDer P₀ 2 := by
    norm_num
    linarith [mul_pos hc hω]
  have hd : 0^6*mixedBound hm P₀ (3*c₀/2)^2 < 2*c₀*pentOmega := by norm_num; positivity
  filter_upwards [uniform_param (control_near hm hs hq hw) (3*c₀/2),
    (ht.tendsto 0).eventually (gt_mem_nhds ha),
    (hu.tendsto 0).eventually (lt_mem_nhds hb),
    (hv.tendsto 0).eventually (gt_mem_nhds hd)] with h hr h₁ h₂ h₃
  exact ⟨hr,h₁,h₂,h₃⟩

variable (hm : M610) {W₀ W : Plane → V} {P₀ P : Plane → ℝ}
  (hw₀ : reducedPent invOne W₀ P₀) {h c₀ c : ℝ} (h₀ : 0 < c₀)
  (hh : h ≠ 0) (hb : Bounds hm P₀ c₀ h)
  (hc : c ∈ Ioo (3*c₀/4) (5*c₀/4)) (hw : reducedPent (tunedPent (h^2)⁻¹ c 0) W P)

include hw₀ h₀ hh hb hc hw in
theorem mixed_estimate : |h^2*mixedPent P| ≤ mixedBound hm P₀ (3*c₀/2) := by
  have hp : 0 < c := by linarith [hc.1]
  have hu : c ≤ 3*c₀/2 := by linarith [hc.2]
  have hg (x : ℝ) (hx : x ∈ Icc (0:ℝ) c) := hb.control x ⟨hx.1,hx.2.trans hu⟩
  obtain ⟨x,hx,he⟩ := scaled_difference (cross hm) hp (fun t ht => (hg t ht).cross_diff)
  have hz : reducedPent (tunedPent (h^2)⁻¹ 0 0) W₀ P₀ := by rw [no_tuning]; exact hw₀
  rw [cross_eq hm hh (hg c ⟨hp.le,le_rfl⟩).ready hw,
    cross_eq hm hh (hg 0 ⟨le_rfl,hp.le⟩).ready hz] at he
  let D := dd (0,1) (cross hm) (param h x)
  have hv : h^2*mixedPent P = h^2*mixedPent P₀ + c*D := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hh)
    unfold D
    linarith only [he]
  rw [hv]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (sq_nonneg h)]
    exact mul_le_of_le_one_left (abs_nonneg _) hb.small.le
  · rw [abs_mul,abs_of_pos hp]
    exact mul_le_mul hu (hg x hx).cross_lt.le (abs_nonneg _) (hp.le.trans hu)

include hw₀ h₀ hh hb hc hw in
theorem phase_estimate (hs : M615) : 2*c₀*pentOmega < h^10*phaseDer P 2 := by
  have hp : 0 < c := by linarith [hc.1]
  have hu : c ≤ 3*c₀/2 := by linarith [hc.2]
  have hg (x : ℝ) (hx : x ∈ Icc (0:ℝ) c) := hb.control x ⟨hx.1,hx.2.trans hu⟩
  obtain ⟨x,hx,he⟩ := scaled_difference (phase2 hm) hp (fun t ht => (hg t ht).phase_diff)
  have hz : reducedPent (tunedPent (h^2)⁻¹ 0 0) W₀ P₀ := by rw [no_tuning]; exact hw₀
  rw [phase2_eq_scaled hm hh (hg c ⟨hp.le,le_rfl⟩).ready hw,
    phase2_eq_scaled hm hh (hg 0 ⟨le_rfl,hp.le⟩).ready hz] at he
  let D := dd (0,1) (phase2 hm) (param h x)
  have hv : h^10*phaseDer P 2 = h^10*phaseDer P₀ 2 + c*D := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hh)
    unfold D
    linarith only [he]
  have hd : c*(3*pentOmega) < c*D := mul_lt_mul_of_pos_left (hg x hx).phase_gt hp
  linarith only [hv,hb.phase,hd,mul_lt_mul_of_pos_right hc.1 (omega_positive hs)]

include hw₀ h₀ hh hb hc hw in
theorem determinant (hs : M615) :
    0 < radialDer P 2 ∧ mixedPent P ^ 2 < radialDer P 2 * phaseDer P 2 ∧
    2*((h^2)⁻¹)^5*c₀*pentOmega < phaseDer P 2 := by
  have hg := hb.control c ⟨by linarith [hc.1],by linarith [hc.2]⟩
  have hr : 1 < radialDer P 2 := by rw [← pure_eq hm hh hg.ready hw]; exact hg.pure_gt
  have hq := phase_estimate hm hw₀ h₀ hh hb hc hw hs
  have ht : 0 < h^10 := by rw [show 10 = 5*2 by rfl,pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero 5 hh)
  have hp : 0 < phaseDer P 2 := by
    have hω := omega_positive hs
    exact pos_of_mul_pos_right (lt_trans (by positivity) hq) ht.le
  refine ⟨by linarith,?_,?_⟩
  · apply lt_trans _ (lt_mul_of_one_lt_left hp hr)
    apply lt_of_mul_lt_mul_left _ ht.le
    have hmixed := mixed_estimate hm hw₀ h₀ hh hb hc hw
    have hsquare := pow_le_pow_left₀ (abs_nonneg _) hmixed 2
    rw [sq_abs] at hsquare
    calc
      h^10 * mixedPent P ^ 2 = h^6 * (h^2 * mixedPent P)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsquare (by positivity)
      _ < _ := hb.mixed
      _ < _ := hq
  · rw [inv_pow,← pow_mul]
    apply lt_of_mul_lt_mul_left _ ht.le
    calc
      _ = 2*c₀*pentOmega := by field_simp
      _ < _ := hq

end
end Sphere.Proofs.M623
