import SphereWork.M545.Sums

/-!
# M545：全局极小者的驻点式

沿切向量的单位化路径在小参数下仍是构型，全局极小性给出两侧的一阶条件，故
`firstVar g X v = 0`。带罚项势 `g = f + (c/H) e^{H(t - M)}` 的导数为 `f' + c e^{H(t - M)}`，
于是驻点式把原势的一阶变分与各边的罚项力 `λ_e = c e^{H(G_e - M)}` 联系起来。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

section stat
variable {n : ℕ}

theorem firstVar_neg (g : ℝ → ℝ) (X v : Points n) : firstVar g X (-v) = -firstVar g X v := by
  unfold firstVar edgeD
  simp only [Pi.neg_apply, inner_neg_left, inner_neg_right, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem tangent_neg {X v : Points n} (hv : Tangent X v) : Tangent X (-v) := by
  intro i; simp [hv i]

/-- 小参数下单位化路径仍是构型。 -/
theorem npath_config {X : Points n} (hX : Configuration X) {u : Points n} (hu : Tangent X u) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Configuration (npath X u t) := by
  have hX1 : ∀ i j, i ≠ j → ⟪X i, X j⟫ < 1 := fun i j hij =>
    inner_lt_one (hX.2 i) (hX.2 j) (hX.1.ne hij)
  have hev : ∀ i j : Fin n, ∀ᶠ t in 𝓝 (0 : ℝ), i ≠ j → ⟪npath X u t i, npath X u t j⟫ < 1 := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun t h => absurd hij h
    · have hc := (hasDerivAt_npath_inner X u i j).continuousAt
      have : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪npath X u t i, npath X u t j⟫ < 1 := by
        apply hc.eventually_lt continuousAt_const
        rw [npath_zero]; exact hX1 i j hij
      filter_upwards [this] with t ht _ using ht
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => hev i j] with t ht
  refine ⟨fun i j hij => ?_, npath_norm hX.2 hu t⟩
  by_contra hne
  have := ht i j hne
  rw [hij, real_inner_self_eq_norm_sq, npath_norm hX.2 hu t j] at this
  norm_num at this

/-- 全局极小者的驻点式。 -/
theorem stationary_of_min {g : ℝ → ℝ} (hg : ∀ t, t < 1 → DifferentiableAt ℝ g t)
    {X : Points n} (hX : Minimum (dot g) X) (v : Points n) (hv : Tangent X v) :
    firstVar g X v = 0 := by
  have hX1 : ∀ i j, i < j → ⟪X i, X j⟫ < 1 := fun i j hij =>
    inner_lt_one (hX.1.2 i) (hX.1.2 j) (hX.1.1.ne hij.ne)
  have key : ∀ u, Tangent X u → 0 ≤ firstVar g X u := fun u hu =>
    deriv_nonneg_of_min (hasDerivAt_energy_npath hg hX1) (by
      filter_upwards [nhdsWithin_le_nhds (npath_config hX.1 hu)] with t ht
      rw [npath_zero]; exact hX.2 _ ht)
  have h1 := key v hv
  have h2 := key (-v) (tangent_neg hv)
  rw [firstVar_neg] at h2
  linarith

end stat

/-! ## 罚项力 -/

/-- 罚项力。 -/
def pen (c H M t : ℝ) : ℝ := c * Real.exp (H * (t - M))

theorem pen_pos {c H M : ℝ} (hc : 0 < c) (t : ℝ) : 0 < pen c H M t := by
  unfold pen; positivity

theorem hasDerivAt_capped {f : ℝ → ℝ} {M c H t f' : ℝ} (hH : H ≠ 0) (hf : HasDerivAt f f' t) :
    HasDerivAt (cappedPot f M c H) (f' + pen c H M t) t := by
  have h1 : HasDerivAt (fun x => H * (x - M)) H t := by
    simpa using ((hasDerivAt_id t).sub_const M).const_mul H
  have h2 := (h1.exp).const_mul (c / H)
  have h3 := hf.add h2
  have e1 : cappedPot f M c H = fun y => f y + c / H * Real.exp (H * (y - M)) := by
    funext y; unfold cappedPot; ring
  have e2 : f' + pen c H M t = f' + c / H * (Real.exp (H * (t - M)) * H) := by
    unfold pen; field_simp
  rw [e1, e2]
  exact h3

theorem firstVar_capped {n : ℕ} {f : ℝ → ℝ} {M c H : ℝ} (hH : H ≠ 0)
    (hfd : ∀ t, t < 1 → DifferentiableAt ℝ f t) {Y : Points n}
    (hY1 : ∀ i j, i < j → ⟪Y i, Y j⟫ < 1) (v : Points n) :
    firstVar (cappedPot f M c H) Y v = firstVar f Y v +
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ * edgeD Y v i j := by
  unfold firstVar
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hij := (mem_filter.mp hj).2
  rw [(hasDerivAt_capped (M := M) (c := c) hH (hfd _ (hY1 i j hij)).hasDerivAt).deriv]
  ring

theorem capped_diff {f : ℝ → ℝ} {M c H : ℝ} (hH : H ≠ 0)
    (hfd : ∀ t, t < 1 → DifferentiableAt ℝ f t) :
    ∀ t, t < 1 → DifferentiableAt ℝ (cappedPot f M c H) t := fun t ht =>
  (hasDerivAt_capped (M := M) (c := c) hH (hfd t ht).hasDerivAt).differentiableAt

end Sphere.Work.M545
