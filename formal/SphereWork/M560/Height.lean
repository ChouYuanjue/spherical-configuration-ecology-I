import SphereWork.M560.Force
import SphereWork.M560.Curvature
import SphereWork.M560.Mixture

noncomputable section
open scoped Topology BigOperators RealInnerProductSpace
open Filter Set
namespace Sphere.Work.M560
open Sphere Sphere.Tasks

lemma min_slope_zero {p h : ℝ} (hp : 0≤p) (hh:h∈Ioo (0:ℝ) 1)
    (hm : Minimum (dot (rieszNormal p)) (antiprism h)) : D₀ p h = 0 := by
  have hl : IsLocalMin (E₀ p) h := by
    filter_upwards [Ioo_mem_nhds hh.1 hh.2] with b hb
    have he := hm.2 (antiprism b) (antiprism_config hb.1 hb.2)
    rw [antiprism_pairs hh.1.le hh.2.le,antiprism_pairs hb.1.le hb.2.le] at he
    exact he
  have hz := hl.hasDerivAt_eq_zero (E₀_hasDerivAt hp hh.1.le hh.2)
  linarith

lemma branch_below {H : ℝ → ℝ} (hc : ContinuousOn H (Ici 0))
    (hl : Tendsto H atTop (𝓝 codeQ))
    (hm : ∀ p, 0 ≤ p → H p ∈ Ioo (0:ℝ) 1 ∧ UniqueMin (rieszNormal p) (antiprism (H p)))
    {h : ℝ} (hcq : codeQ < h) (hn : ¬Realizable (antiprism h)) {p:ℝ} (hp:0<p) :
    H p < h := by
  by_contra! he
  have ev : ∀ᶠ x in atTop, H x < h := hl (Iio_mem_nhds hcq)
  obtain ⟨B,hB⟩ := (ev.and (eventually_ge_atTop p)).exists
  have inc : Icc p B ⊆ Ici 0 := fun _ hx => hp.le.trans hx.1
  have hu : h ∈ Icc (H B) (H p) := ⟨hB.1.le,he⟩
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc' hB.2 (hc.mono inc) hu
  apply hn; rw [←eq]
  exact normalized_is_realizable (hp.trans_le ha.1) (hm a (hp.le.trans ha.1)).2.1

def tilt (s p h : ℝ) : ℝ := -D₀ p h / angSlope (fun t => s * expPot s t) h

lemma tilt_positive {H : ℝ → ℝ} (hc : ContinuousOn H (Ici 0)) (hl : Tendsto H atTop (𝓝 codeQ))
    (hm : ∀ p, 0 ≤ p → H p ∈ Ioo (0:ℝ) 1 ∧ UniqueMin (rieszNormal p) (antiprism (H p)))
    {h s p:ℝ} (hh:h∈Ioo (0:ℝ) 1) (hcq : codeQ < h) (hn : ¬Realizable (antiprism h))
    (hp:0<p) (he:angSlope (fun t => s*expPot s t) h<0) : 0 < tilt s p h := by
  have hi := (hm p hp.le).1
  have hz := min_slope_zero hp.le hi (hm p hp.le).2.1
  have ha := D₀_strictMono hp.le ⟨hi.1.le,hi.2⟩ ⟨hh.1.le,hh.2⟩ (branch_below hc hl hm hcq hn hp)
  rw [hz] at ha
  exact div_pos_of_neg_of_neg (neg_neg_of_pos ha) he

lemma tilt_stationary {s p h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) (hp : 0≤p)
    (hn : angSlope (fun t => s*expPot s t) h ≠ 0) :
    Stationary (mixed s p (tilt s p h)) (antiprism h) := by
  apply stationary_of_slope hh.1.le hh.2.le
  obtain ⟨h1,h2,h3,h4⟩ := c_lt_one hh.1.le hh.2
  unfold angSlope
  rw [(mixed_deriv s _ hp h1).deriv,(mixed_deriv s _ hp h2).deriv,
      (mixed_deriv s _ hp h3).deriv,(mixed_deriv s _ hp h4).deriv]
  have he : D₀ p h + tilt s p h * angSlope (fun t => s*expPot s t) h = 0 := by
    unfold tilt; rw [div_mul_cancel₀ _ hn];ring
  unfold D₀ angSlope at he
  unfold slopeM
  linear_combination he

end Sphere.Work.M560
