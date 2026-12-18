/- Adapted from SphereWork/M537/Tilted.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Bounds

/-!
# M537：倾斜后的点组

在编码附近：所有内积小于一、`Ψ > m`、下环定向为正。对标准化后的 `P = nrm X` 取
`Y = tilt P φ`。`Y` 是 `ring8` 形式；沿 `Z(α) = rotOdd κ α Y` 两端都与 `P` 全等，
故 `E(Y) ≤ E(P) - m φ²/2`，跨环边不超过 `M + φ²/2`；高度与两条跨环内积离编码值 `O(r + φ)`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-! ## 编码附近的开条件 -/

/-- 编码附近所需的开条件。 -/
def NearO (f : ℝ → ℝ) (m : ℝ) (W : Points 8) : Prop :=
  (∀ i j : Fin 8, i < j → ⟪W i, W j⟫ < 1) ∧
  (∀ k1 k2 : ℝ, k1 ^ 2 + k2 ^ 2 = 1 → m < Psi f k1 k2 W) ∧
  (0 < W 1 0 * W 3 1 - W 1 1 * W 3 0 ∧ 0 < W 1 0 ∧ 0 < W 1 1)

theorem near_lt1 : ∀ᶠ W in 𝓝 optEight, ∀ i j : Fin 8, i < j → ⟪W i, W j⟫ < 1 := by
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  by_cases hij : i < j
  · have hc : Continuous (fun W : Points 8 => ⟪W i, W j⟫) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (optEight_inner_lt i j hij)] with W hW _
    exact hW
  · exact Filter.Eventually.of_forall (fun W h => absurd h hij)

theorem O_odd_vals : 0 < optEight 1 0 * optEight 3 1 - optEight 1 1 * optEight 3 0 ∧
    0 < optEight 1 0 ∧ 0 < optEight 1 1 := by
  rw [optEight_ring8, ring8_1, ring8_3]
  simp only [xyz_apply0, xyz_apply1]
  have hR := Rzq_pos
  have hc : 0 < cq := by unfold cq; positivity
  have h := mul_pos hR hc
  exact ⟨by nlinarith, h, h⟩

theorem near_odd : ∀ᶠ W in 𝓝 optEight,
    0 < W 1 0 * W 3 1 - W 1 1 * W 3 0 ∧ 0 < W 1 0 ∧ 0 < W 1 1 := by
  obtain ⟨h1, h2, h3⟩ := O_odd_vals
  have c1 : Continuous (fun W : Points 8 => W 1 0 * W 3 1 - W 1 1 * W 3 0) := by fun_prop
  have c2 : Continuous (fun W : Points 8 => W 1 0) := by fun_prop
  have c3 : Continuous (fun W : Points 8 => W 1 1) := by fun_prop
  filter_upwards [continuousAt_const.eventually_lt c1.continuousAt h1,
    continuousAt_const.eventually_lt c2.continuousAt h2,
    continuousAt_const.eventually_lt c3.continuousAt h3] with W a b c
  exact ⟨a, b, c⟩

section near
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
  (hM535 : M535) (hM519 : M519)
  (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)
  (hpos : ∀ j, 0 < w j ∧ 0 < lam j) (hk0 : 0 < k)
include hM535 hM519 hf hpos hk0

theorem near_ball : ∃ m : ℝ, 0 < m ∧ ∃ ρ > 0, ∀ W, dist W optEight < ρ → NearO f m W := by
  obtain ⟨m, hm, hev⟩ := Psi_unif hM535 hM519 hf hpos hk0
  refine ⟨m, hm, Metric.eventually_nhds_iff.mp ?_⟩
  filter_upwards [near_lt1, hev, near_odd] with W h1 h2 h3
  exact ⟨h1, h2, h3⟩

end near

/-! ## 距离 -/

theorem rotOdd_dist {k1 k2 : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1) {W : Points 8}
    (hW : ∀ j, ‖W j‖ = 1) (α : ℝ) (j : Fin 8) : ‖rotOdd k1 k2 α W j - W j‖ ≤ |α| := by
  rcases parity j with h | h
  · rw [rotOdd_even _ h, sub_self, norm_zero]
    exact abs_nonneg α
  · rw [rotOdd_odd _ h]
    exact rotH_dist hk α (hW j)

theorem dist_le_of_pts {W V : Points 8} {r : ℝ} (hr : 0 ≤ r) (h : ∀ j, ‖W j - V j‖ ≤ r) :
    dist W V ≤ r :=
  (dist_pi_le_iff hr).mpr (fun j => by rw [dist_eq_norm]; exact h j)

theorem ne_add1 (j : Fin 8) : j ≠ j + 1 := by revert j; decide

theorem ne_add14 (j : Fin 8) : j + 4 ≠ j + 1 + 4 := by revert j; decide

/-! ## 倾斜后的点组 -/

section tilted
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c0 : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = c0 + ∑ j, w j * expPot (lam j) t)
  {m M r ρ : ℝ} {X : Points 8} (hXn : ∀ j, ‖X j‖ = 1) (hs : sv X ≠ 0) (hd : dv X ≠ 0)
  (hXO : ∀ i, ‖optEight i - X i‖ ≤ r) (hr : r < 1 / 10)

include hXn hs hd hXO hr in
/-- 两层高度与倾斜角。 -/
theorem tilt_base :
    0 < ‖sv X‖ / 2 ∧ |‖sv X‖ / 2 - Real.sqrt codeQ| ≤ r ∧
    0 < ‖oddSum (nrm X)‖ / 2 ∧ |‖oddSum (nrm X)‖ / 2 - Real.sqrt codeQ| ≤ r ∧
    oddSum (nrm X) ≠ 0 ∧ 0 ≤ phi (nrm X) ∧ phi (nrm X) ≤ 13 * r := by
  have hzq := sqrt_q_bounds
  have ha_close : |‖sv X‖ / 2 - Real.sqrt codeQ| ≤ r := half_close hXO norm_sv_O
  have hb_close : |‖X 1 + X 5‖ / 2 - Real.sqrt codeQ| ≤ r := half_close hXO norm_odd_O
  obtain ⟨ha1, -⟩ := abs_le.mp ha_close
  obtain ⟨hb1, -⟩ := abs_le.mp hb_close
  have hS : X 1 + X 5 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hb1
    linarith
  have ht : ‖oddSum (nrm X)‖ = ‖X 1 + X 5‖ := norm_oddSum_nrm hXn hs hd
  rw [← ht] at hb_close hb1
  exact ⟨by linarith, ha_close, by linarith, hb_close, oddSum_ne hXn hs hd hS,
    Real.arccos_nonneg _, phi_close hXO hXn hs hd hS⟩

end tilted

section near2
variable {f : ℝ → ℝ} {m ρ φ : ℝ} {P : Points 8}

/-- 倾斜路径在编码附近。 -/
theorem tilt_near (hPn : ∀ j, ‖P j‖ = 1) (hφ0 : 0 ≤ φ) (hPO : dist P optEight < ρ / 2)
    (hφρ : φ < ρ / 4) (hnear : ∀ W, dist W optEight < ρ → NearO f m W) :
    NearO f m (tilt P φ) ∧
      ∀ α ∈ Set.Icc (-φ) φ, NearO f m (rotOdd (k1 P) (k2 P) α (tilt P φ)) := by
  have hk := k_sq P
  have hYn : ∀ j, ‖tilt P φ j‖ = 1 := tilt_norm hPn φ
  have hYP : dist (tilt P φ) P ≤ φ := dist_le_of_pts hφ0 (fun j => by
    have := tilt_dist hPn φ j
    rwa [abs_of_nonneg hφ0] at this)
  constructor
  · apply hnear
    calc dist (tilt P φ) optEight ≤ dist (tilt P φ) P + dist P optEight := dist_triangle _ _ _
      _ < ρ := by linarith
  · intro α hα
    apply hnear
    have hαφ : |α| ≤ φ := abs_le.mpr ⟨hα.1, hα.2⟩
    have h1 : dist (rotOdd (k1 P) (k2 P) α (tilt P φ)) (tilt P φ) ≤ φ :=
      dist_le_of_pts hφ0 (fun j => (rotOdd_dist hk hYn α j).trans hαφ)
    calc dist (rotOdd (k1 P) (k2 P) α (tilt P φ)) optEight
        ≤ dist (rotOdd (k1 P) (k2 P) α (tilt P φ)) (tilt P φ) + dist (tilt P φ) P +
          dist P optEight := dist_triangle4 _ _ _ _
      _ < ρ := by linarith

end near2

section ring
variable {f : ℝ → ℝ} {m M : ℝ} {X : Points 8} (hXn : ∀ j, ‖X j‖ = 1)
  (hinj : Function.Injective X) (hA : ∀ i, ⟪X i, X (i + 2)⟫ = M) (hs : sv X ≠ 0)
  (hd : dv X ≠ 0) (hy : 0 < ⟪X 2, cross (f3v X) (f1v X)⟫)
include hXn hinj hA hs hd hy

/-- 倾斜后点组的 `ring8` 形式。 -/
theorem tilt_ring (hS : oddSum (nrm X) ≠ 0) (hb1 : ‖oddSum (nrm X)‖ / 2 < 1)
    (hN : NearO f m (tilt (nrm X) (phi (nrm X)))) :
    tilt (nrm X) (phi (nrm X)) = ring8 (‖sv X‖ / 2) (‖oddSum (nrm X)‖ / 2)
      (M / (‖sv X‖ / 2)) (M / (‖oddSum (nrm X)‖ / 2))
      (tilt (nrm X) (phi (nrm X)) 1 0 / R (‖oddSum (nrm X)‖ / 2))
      (tilt (nrm X) (phi (nrm X)) 1 1 / R (‖oddSum (nrm X)‖ / 2)) ∧
    (tilt (nrm X) (phi (nrm X)) 1 0 / R (‖oddSum (nrm X)‖ / 2)) ^ 2 +
      (tilt (nrm X) (phi (nrm X)) 1 1 / R (‖oddSum (nrm X)‖ / 2)) ^ 2 = 1 ∧
    0 < tilt (nrm X) (phi (nrm X)) 1 0 / R (‖oddSum (nrm X)‖ / 2) ∧
    0 < tilt (nrm X) (phi (nrm X)) 1 1 / R (‖oddSum (nrm X)‖ / 2) := by
  have hPn : ∀ j, ‖nrm X j‖ = 1 := nrm_norm hXn hs hd
  have hPA : ∀ i, ⟪nrm X i, nrm X (i + 2)⟫ = M := fun i => by
    rw [nrm_inner hXn hs hd]; exact hA i
  obtain ⟨e0, e4, e2, e6⟩ := nrm_even hXn hs hd hinj hA hy
  have hYn := tilt_norm hPn (phi (nrm X))
  have hYA := tilt_A hPA (phi (nrm X))
  have hYsum := tilt_sum hS
  have htpos : 0 < ‖oddSum (nrm X)‖ := norm_pos_iff.mpr hS
  obtain ⟨hlt, _, hodd, hY10, hY11⟩ := hN
  have hinjY : tilt (nrm X) (phi (nrm X)) 3 ≠ tilt (nrm X) (phi (nrm X)) 7 := by
    intro h
    have := hlt 3 7 (by decide)
    rw [h, real_inner_self_eq_norm_sq, hYn] at this
    norm_num at this
  have hMa : 2 * M / ‖sv X‖ = M / (‖sv X‖ / 2) := by field_simp
  have hY0 := tilt_even (P := nrm X) (phi (nrm X)) (j := 0) (by decide)
  have hY4 := tilt_even (P := nrm X) (phi (nrm X)) (j := 4) (by decide)
  have hY2 := tilt_even (P := nrm X) (phi (nrm X)) (j := 2) (by decide)
  have hY6 := tilt_even (P := nrm X) (phi (nrm X)) (j := 6) (by decide)
  rw [e0] at hY0
  rw [e4] at hY4
  rw [e2, hMa] at hY2
  rw [e6, hMa] at hY6
  have hring := ring8_of_coords hYn hYA hYsum htpos hinjY hb1 hodd hY0 hY4 hY2 hY6
  obtain ⟨-, -, e12, -⟩ := odd_coords hYn hYA hYsum htpos hinjY hb1 hodd
  have hbsq : (‖oddSum (nrm X)‖ / 2) ^ 2 < 1 := by nlinarith
  have hRb : 0 < R (‖oddSum (nrm X)‖ / 2) := R_pos hbsq
  refine ⟨hring, ?_, div_pos hY10 hRb, div_pos hY11 hRb⟩
  apply cs_of_unit hbsq
  have := unit_coords hYn 1
  rw [e12] at this
  linarith

end ring

section energy
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c0 : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = c0 + ∑ j, w j * expPot (lam j) t)
  {m M φ : ℝ} {P : Points 8}
include hf

/-- 中点能量下降与跨环边上升的估计。 -/
theorem tilt_energy {a b h e cc ss : ℝ} (hPn : ∀ j, ‖P j‖ = 1) (hmax : MaxLe P M)
    (hφ0 : 0 ≤ φ) (hring : tilt P φ = ring8 a b h e cc ss)
    (hZ : ∀ α ∈ Set.Icc (-φ) φ, NearO f m (rotOdd (k1 P) (k2 P) α (tilt P φ))) :
    Energy (dot f) (tilt P φ) ≤ Energy (dot f) P - m * φ ^ 2 / 2 ∧
      ∀ j, ⟪tilt P φ j, tilt P φ (j + 1)⟫ ≤ M + φ ^ 2 / 2 := by
  have hk := k_sq P
  have hYn : ∀ j, ‖tilt P φ j‖ = 1 := tilt_norm hPn φ
  have hsym : ∀ i, rotOdd (k1 P) (k2 P) φ P (i + 4) = hz (rotOdd (k1 P) (k2 P) φ P i) := by
    intro i
    show tilt P φ (i + 4) = hz (tilt P φ i)
    rw [hring]
    exact ring8_hz _ _ _ _ _ _ i
  have hfwd : ∀ i, rotOdd (k1 P) (k2 P) φ (tilt P φ) i = hz (P (i + 4)) :=
    rotOdd_fwd hk hsym
  have hback : rotOdd (k1 P) (k2 P) (-φ) (tilt P φ) = P := rotOdd_back hk
  constructor
  · have hEmid := energy_mid hf hk hφ0 (fun α hα => (hZ α hα).1)
      (fun α hα => ((hZ α hα).2.1 _ _ hk).le)
    rw [hback] at hEmid
    have hshape : shape (rotOdd (k1 P) (k2 P) φ (tilt P φ)) = shape P :=
      shape_of_pts hzO (Equiv.addRight 4) (fun i => by rw [hzO_apply, hfwd]; rfl)
    rw [energy_shape f hshape] at hEmid
    linarith
  · intro j
    have h := pair_mid hk hYn j φ
    rw [hback, hfwd, hfwd, inner_hz] at h
    have h1 := maxLe_ne hmax (ne_add1 j)
    have h2 := maxLe_ne hmax (ne_add14 j)
    linarith

end energy

section inner2
variable {M r φ : ℝ} {X : Points 8} (hXn : ∀ j, ‖X j‖ = 1) (hs : sv X ≠ 0) (hd : dv X ≠ 0)
  (hXO : ∀ i, ‖optEight i - X i‖ ≤ r)
include hXn hs hd hXO

/-- 两条跨环内积离编码值 `2r + φ`。 -/
theorem tilt_inner (hφ0 : 0 ≤ φ) :
    |⟪tilt (nrm X) φ 0, tilt (nrm X) φ 1⟫ - codeQ| ≤ 2 * r + φ ∧
      |⟪tilt (nrm X) φ 1, tilt (nrm X) φ 2⟫ - codeQ| ≤ 2 * r + φ := by
  have hPn : ∀ j, ‖nrm X j‖ = 1 := nrm_norm hXn hs hd
  have hYP : ∀ j, ‖tilt (nrm X) φ j - nrm X j‖ ≤ φ := fun j => by
    have := tilt_dist hPn φ j
    rwa [abs_of_nonneg hφ0] at this
  have hX01 := inner_close hXO hXn 0 1
  have hX12 := inner_close hXO hXn 1 2
  rw [O_C01] at hX01
  rw [O_C12] at hX12
  have hP01 : ⟪nrm X 0, nrm X 1⟫ = ⟪X 0, X 1⟫ := nrm_inner hXn hs hd 0 1
  have hP12 : ⟪nrm X 1, nrm X 2⟫ = ⟪X 1, X 2⟫ := nrm_inner hXn hs hd 1 2
  have hY0P : tilt (nrm X) φ 0 = nrm X 0 := tilt_even φ (by decide)
  have hY2P : tilt (nrm X) φ 2 = nrm X 2 := tilt_even φ (by decide)
  constructor
  · have h1 : |⟪nrm X 0, tilt (nrm X) φ 1 - nrm X 1⟫| ≤ φ := by
      have := abs_real_inner_le_norm (nrm X 0) (tilt (nrm X) φ 1 - nrm X 1)
      rw [hPn 0, one_mul] at this
      exact this.trans (hYP 1)
    rw [inner_sub_right] at h1
    rw [hY0P]
    have e : ⟪nrm X 0, tilt (nrm X) φ 1⟫ - codeQ =
        (⟪nrm X 0, tilt (nrm X) φ 1⟫ - ⟪nrm X 0, nrm X 1⟫) + (⟪X 0, X 1⟫ - codeQ) := by
      rw [hP01]; ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  · have h1 : |⟪tilt (nrm X) φ 1 - nrm X 1, nrm X 2⟫| ≤ φ := by
      have := abs_real_inner_le_norm (tilt (nrm X) φ 1 - nrm X 1) (nrm X 2)
      rw [hPn 2, mul_one] at this
      exact this.trans (hYP 1)
    rw [inner_sub_left] at h1
    rw [hY2P]
    have e : ⟪tilt (nrm X) φ 1, nrm X 2⟫ - codeQ =
        (⟪tilt (nrm X) φ 1, nrm X 2⟫ - ⟪nrm X 1, nrm X 2⟫) + (⟪X 1, X 2⟫ - codeQ) := by
      rw [hP12]; ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)

end inner2

end Sphere.Proofs.M549Work
