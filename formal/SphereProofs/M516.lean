import SphereTasks.Part5
import SphereAudit
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Sphere.Proofs
open Sphere.Tasks Filter
open scoped Topology

private lemma dot_sym (g : ℝ → ℝ) (x y : E) : dot g x y = dot g y x := by
  simp [dot, real_inner_comm]

private lemma dot_inv (g : ℝ → ℝ) (Q : O) (x y : E) : dot g (Q x) (Q y) = dot g x y := by
  simp [dot, Q.inner_map_map]

private lemma min_of_shape_eq {n : ℕ} (g : ℝ → ℝ) {X Z : Points n}
    (hX : Configuration X) (hZ : Minimum (dot g) Z) (hs : shape Z = shape X) :
    Minimum (dot g) X := by
  refine ⟨hX, fun W hW => ?_⟩
  have hE : Energy (dot g) Z = Energy (dot g) X :=
    Sphere.energy_eq_of_shape_eq (dot g) (dot_sym g) (dot_inv g) hs
  exact hE ▸ hZ.2 W hW

theorem verifiedM516 (hM515 : M515) : M516 := by
  let _ := hM515
  intro n f X Y hX0 hY0 _ hnear a b hab hdA hdB
  let A : ℝ → ℝ := fun t => Energy (dot (f t)) (X t)
  let B : ℝ → ℝ := fun t => Energy (dot (f t)) (Y t)
  have hAB0 : A 0 = B 0 :=
    le_antisymm (hX0.2 (Y 0) hY0.1) (hY0.2 (X 0) hX0.1)
  let D : ℝ → ℝ := fun t => A t - B t
  have hD0 : D 0 = 0 := sub_eq_zero.mpr hAB0
  have hdD : HasDerivAt D (a - b) 0 := hdA.sub hdB
  have hslope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope D 0 t < 0 :=
    (tendsto_order.mp (hasDerivAt_iff_tendsto_slope.mp hdD)).2 0 (sub_neg.mpr hab)
  have hlt_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), A t < B t := by
    have hs_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope D 0 t < 0 :=
      hslope.filter_mono (nhdsWithin_mono 0 (fun _ ht => ne_of_gt ht))
    filter_upwards [hs_pos, self_mem_nhdsWithin] with t hst ht
    have ht_pos : 0 < t := ht
    have hdiv : D t / t < 0 := by
      simpa [slope_def_field, hD0, sub_zero] using hst
    have hDt : D t < 0 := by
      have hm := mul_neg_of_neg_of_pos hdiv ht_pos
      rwa [div_mul_cancel₀ _ ht_pos.ne'] at hm
    exact sub_neg.mp hDt
  have hlt_neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), B t < A t := by
    have hs_neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), slope D 0 t < 0 :=
      hslope.filter_mono (nhdsWithin_mono 0 (fun _ ht => ne_of_lt ht))
    filter_upwards [hs_neg, self_mem_nhdsWithin] with t hst ht
    have ht_neg : t < 0 := ht
    have hdiv : D t / t < 0 := by
      simpa [slope_def_field, hD0, sub_zero] using hst
    have hDt : 0 < D t := by
      have hm := mul_pos_of_neg_of_neg hdiv ht_neg
      rwa [div_mul_cancel₀ _ ht_neg.ne] at hm
    exact sub_pos.mp hDt
  have hnear_pos := hnear.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hnear_neg := hnear.filter_mono (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 0)
  constructor
  · filter_upwards [hnear_pos, hlt_pos] with t ⟨hXt, _, ⟨Z₀, hZ₀⟩, huniq⟩ hAB
    have hshape : ∀ Z : Points n, Minimum (dot (f t)) Z → shape Z = shape (X t) := by
      intro Z hZ
      rcases huniq Z hZ with hZX | hZY
      · exact hZX
      · exfalso
        have hEZ : Energy (dot (f t)) Z = B t :=
          Sphere.energy_eq_of_shape_eq (dot (f t)) (dot_sym (f t)) (dot_inv (f t)) hZY
        have hZX : Energy (dot (f t)) Z ≤ A t := hZ.2 (X t) hXt
        linarith
    exact ⟨min_of_shape_eq (f t) hXt hZ₀ (hshape Z₀ hZ₀), hshape⟩
  · filter_upwards [hnear_neg, hlt_neg] with t ⟨_, hYt, ⟨Z₀, hZ₀⟩, huniq⟩ hBA
    have hshape : ∀ Z : Points n, Minimum (dot (f t)) Z → shape Z = shape (Y t) := by
      intro Z hZ
      rcases huniq Z hZ with hZX | hZY
      · exfalso
        have hEZ : Energy (dot (f t)) Z = A t :=
          Sphere.energy_eq_of_shape_eq (dot (f t)) (dot_sym (f t)) (dot_inv (f t)) hZX
        have hZY : Energy (dot (f t)) Z ≤ B t := hZ.2 (Y t) hYt
        linarith
      · exact hZY
    exact ⟨min_of_shape_eq (f t) hYt hZ₀ (hshape Z₀ hZ₀), hshape⟩

end Sphere.Proofs
