import SphereWork.M543.Bases

/-!
# M543：反棱柱的类型

`inHalf M 0 0 0` 是平方高度为 `M` 的正方反棱柱（与 `antiprism M` 全等）。
在编码点 `optEight = inHalf q 0 0 0` 处取沿经线的截面向量
`v j = κ ((z_j/√q) e_z - √q X_j)`。框架算子 `w ↦ Σ ⟪X_j, w⟫ X_j` 在竖直方向与水平方向的
特征值不同，故 `optEight` 的每个对称保持竖直轴，`v` 被所有对称固定。
再由 M501，小的 `κ` 给出与 `optEight` 同类型的构型，恰好是 `inHalf M 0 0 0`。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M543
open Sphere Sphere.Tasks

/-- 竖直单位向量。 -/
def ez : E := xyz 0 0 1

theorem inHalf_zero (M : ℝ) : inHalf M 0 0 0 = ring8 (Real.sqrt M) (Real.sqrt M) (Real.sqrt M)
    (Real.sqrt M) (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) := by
  rw [inHalf_ring8]
  simp

theorem optEight_ring8 : optEight = ring8 (Real.sqrt codeQ) (Real.sqrt codeQ) (Real.sqrt codeQ)
    (Real.sqrt codeQ) (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) := by
  rw [← inHalf_base, inHalf_zero]

/-- 框架算子。 -/
def frameOp (X : Points 8) (w : E) : E := ∑ j, ⟪X j, w⟫ • X j

/-- `optEight` 的框架算子。 -/
theorem frame_opt (w : E) : frameOp optEight w =
    (4 * (1 - codeQ)) • w + ((12 * codeQ - 4) * ⟪w, ez⟫) • ez := by
  have hq := q_pos
  set a := Real.sqrt codeQ with ha
  set c := Real.sqrt 2 / 2 with hc
  have ha2 : a ^ 2 = codeQ := sq_sqrt_q
  have hc2 : c ^ 2 = 1 / 2 := by rw [hc, div_pow, sqrt2_sq]; norm_num
  have hR2 : R a ^ 2 = 1 - codeQ := Rq_sq
  rw [frameOp, optEight_ring8, Fin.sum_univ_eight]
  apply PiLp.ext; intro k
  simp only [ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7, ez, ip3,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases k <;> simp [xyz_apply0, xyz_apply1, xyz_apply2]
  · linear_combination (4 * R a ^ 2 * w 0) * hc2 + (4 * w 0) * hR2
  · linear_combination (4 * R a ^ 2 * w 1) * hc2 + (4 * w 1) * hR2
  · linear_combination (8 * w 2) * ha2

theorem frame_comm {Q : O} {σ : Equiv.Perm (Fin 8)} {X : Points 8}
    (hsym : ∀ i, X (σ i) = Q (X i)) (w : E) : frameOp X (Q w) = Q (frameOp X w) := by
  unfold frameOp
  rw [← Equiv.sum_comp σ (fun j => ⟪X j, Q w⟫ • X j), map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hsym, LinearIsometryEquiv.inner_map_map, map_smul]

theorem ez_norm : ‖ez‖ = 1 := norm_xyz_of_sq 0 0 1 (by norm_num)

theorem ez_inner : ⟪ez, ez⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ez_norm, one_pow]

/-- `optEight` 的对称保持竖直轴。 -/
theorem ez_fixed {Q : O} {σ : Equiv.Perm (Fin 8)} (hsym : ∀ i, optEight (σ i) = Q (optEight i)) :
    Q ez = ⟪Q ez, ez⟫ • ez ∧ (⟪Q ez, ez⟫ = 1 ∨ ⟪Q ez, ez⟫ = -1) := by
  have hq := q_bounds
  have h1 := frame_comm hsym ez
  rw [frame_opt, frame_opt, ez_inner, map_add, map_smul, map_smul] at h1
  have hβ : (12 * codeQ - 4) ≠ 0 := by linarith
  have hfix : Q ez = ⟪Q ez, ez⟫ • ez := by
    have h2 : (12 * codeQ - 4) • (Q ez - ⟪Q ez, ez⟫ • ez) = 0 := by
      rw [smul_sub, smul_smul]
      have : (4 * (1 - codeQ)) • Q ez + ((12 * codeQ - 4) * ⟪Q ez, ez⟫) • ez =
          (4 * (1 - codeQ)) • Q ez + ((12 * codeQ - 4) * 1) • Q ez := h1
      rw [mul_one] at this
      have h3 := congrArg (fun z => z - (4 * (1 - codeQ)) • Q ez) this
      simp only [add_sub_cancel_left] at h3
      rw [h3]; abel
    have := smul_eq_zero.mp h2
    rcases this with h | h
    · exact absurd h hβ
    · exact sub_eq_zero.mp h
  refine ⟨hfix, ?_⟩
  have hn : ‖Q ez‖ = 1 := by rw [Q.norm_map, ez_norm]
  rw [hfix, norm_smul, ez_norm, mul_one, Real.norm_eq_abs] at hn
  rcases abs_eq (zero_le_one) |>.mp hn with h | h
  · exact Or.inl h
  · exact Or.inr h

/-! ## 编码点的数值界 -/

theorem good_base : Good (Real.sqrt codeQ) (Real.sqrt codeQ) (Real.sqrt codeQ) (Real.sqrt codeQ)
    (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) := by
  have h := good_near.self_of_nhds
  obtain ⟨vA, vB, vH, vE, vC, vS⟩ := base_vals
  rwa [vA, vB, vH, vE, vC, vS] at h

theorem opt_config : Configuration optEight := by rw [optEight_ring8]; exact good_base.config

theorem opt_fullRank : FullRank optEight := by rw [optEight_ring8]; exact fullRank_ring8 good_base

theorem opt_norm (j : Fin 8) : ‖optEight j‖ = 1 := opt_config.2 j

theorem z_sq (j : Fin 8) : ⟪optEight j, ez⟫ ^ 2 = codeQ := by
  rw [optEight_ring8]
  have h := sq_sqrt_q
  fin_cases j <;>
  simp [ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7, ez, ip3,
    xyz_apply0, xyz_apply1, xyz_apply2, h]

/-! ## 经线截面向量 -/

/-- 沿经线的截面向量。 -/
def merid (κ : ℝ) : Points 8 := fun j =>
  κ • ((⟪optEight j, ez⟫ / Real.sqrt codeQ) • ez - Real.sqrt codeQ • optEight j)

theorem merid_tangent (κ : ℝ) : Tangent optEight (merid κ) := by
  intro j
  have hz := z_sq j
  have hs := sqrt_q_pos
  have hs2 := sq_sqrt_q
  simp only [merid, inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq, opt_norm, one_pow, mul_one]
  have : ⟪optEight j, ez⟫ / Real.sqrt codeQ * ⟪optEight j, ez⟫ - Real.sqrt codeQ = 0 := by
    field_simp
    rw [hz, hs2]
    ring
  rw [this, mul_zero]

theorem self_skew {A : E →ₗ[ℝ] E} (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) (x : E) :
    ⟪x, A x⟫ = 0 := by
  have h := hA x x
  have hc := real_inner_comm (A x) x
  linarith

theorem merid_normal (κ : ℝ) : normalSlice optEight (merid κ) := by
  refine ⟨merid_tangent κ, ?_⟩
  rintro w ⟨A, hA, hw⟩
  have hframe : ∑ j, ⟪optEight j, ez⟫ • optEight j = (8 * codeQ) • ez := by
    have h := frame_opt ez
    rw [ez_inner, mul_one, ← add_smul] at h
    rw [← frameOp, h]
    congr 1; ring
  have hsum : ∑ j, ⟪merid κ j, w j⟫ = κ * (1 / Real.sqrt codeQ) *
      ⟪ez, A (∑ j, ⟪optEight j, ez⟫ • optEight j)⟫ := by
    rw [map_sum, inner_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hw, map_smul, real_inner_smul_right]
    simp only [merid, inner_smul_left, inner_sub_left, RCLike.conj_to_real, self_skew hA]
    ring
  rw [hsum, hframe, map_smul, real_inner_smul_right, self_skew hA, mul_zero, mul_zero]

theorem merid_fixed (κ : ℝ) : fixedSlice optEight (merid κ) := by
  refine ⟨merid_normal κ, fun Q σ hsym i => ?_⟩
  obtain ⟨hfix, hε⟩ := ez_fixed hsym
  set ε := ⟪Q ez, ez⟫ with hεdef
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hz : ⟪optEight (σ i), ez⟫ = ε * ⟪optEight i, ez⟫ := by
    have hez : ez = ε • Q ez := by
      rw [hfix, smul_smul, hε2, one_smul]
    rw [hsym]
    conv_lhs => rw [hez]
    rw [real_inner_smul_right, LinearIsometryEquiv.inner_map_map]
  show κ • ((⟪optEight (σ i), ez⟫ / Real.sqrt codeQ) • ez - Real.sqrt codeQ • optEight (σ i)) =
    Q (κ • ((⟪optEight i, ez⟫ / Real.sqrt codeQ) • ez - Real.sqrt codeQ • optEight i))
  rw [hz, hsym, map_smul, map_sub, map_smul, map_smul, hfix, smul_smul]
  congr 2
  congr 1
  ring

theorem merid_norm_le (κ : ℝ) : ‖merid κ‖ ≤ 2 * |κ| := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have hs := sqrt_q_pos
  have hsb := sqrt_q_bounds
  have hz : |⟪optEight j, ez⟫| = Real.sqrt codeQ := by
    rw [← Real.sqrt_sq_eq_abs, z_sq]
  simp only [merid, norm_smul, Real.norm_eq_abs]
  have hw : ‖(⟪optEight j, ez⟫ / Real.sqrt codeQ) • ez - Real.sqrt codeQ • optEight j‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, ez_norm, opt_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, hz,
      abs_of_pos hs, div_self hs.ne']
    linarith [hsb.2]
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg κ)

/-! ## 截面点就是反棱柱 -/

theorem inHalf_decomp {M : ℝ} (j : Fin 8) :
    inHalf M 0 0 0 j = (R (Real.sqrt M) / R (Real.sqrt codeQ)) • optEight j +
      ((⟪optEight j, ez⟫ / Real.sqrt codeQ) *
        (Real.sqrt M - R (Real.sqrt M) * Real.sqrt codeQ / R (Real.sqrt codeQ))) • ez := by
  have hR := good_base.Ra
  have hs := sqrt_q_pos
  rw [inHalf_zero, optEight_ring8]
  fin_cases j <;> apply PiLp.ext <;> intro k <;> fin_cases k <;>
  simp [ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7, ez, ip3,
    xyz_apply0, xyz_apply1, xyz_apply2] <;> field_simp <;> ring

theorem merid_onSlice {M : ℝ} (hqM : codeQ < M) (hM1 : M < 1) :
    onSlice optEight (merid ((Real.arcsin (Real.sqrt M) - Real.arcsin (Real.sqrt codeQ)) /
      R (Real.sqrt codeQ))) = inHalf M 0 0 0 := by
  have hq := q_pos
  have hs := sqrt_q_pos
  have hsq := sq_sqrt_q
  have hR := good_base.Ra
  have hRq2 : R (Real.sqrt codeQ) ^ 2 = 1 - codeQ := Rq_sq
  have hM0 : 0 < M := lt_trans hq hqM
  have hsM := Real.sq_sqrt hM0.le
  have hsMpos := Real.sqrt_pos.mpr hM0
  have hsM1 : Real.sqrt M ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hsq1 : Real.sqrt codeQ ≤ 1 := by rw [Real.sqrt_le_one]; linarith [q_bounds.2]
  set ρ := R (Real.sqrt codeQ) with hρ
  set α := Real.arcsin (Real.sqrt codeQ) with hα
  set β := Real.arcsin (Real.sqrt M) with hβ
  have hsa : Real.sin α = Real.sqrt codeQ := Real.sin_arcsin (by linarith) hsq1
  have hca : Real.cos α = ρ := by rw [hα, Real.cos_arcsin]; rfl
  have hsb : Real.sin β = Real.sqrt M := Real.sin_arcsin (by linarith) hsM1
  have hcb : Real.cos β = R (Real.sqrt M) := by rw [hβ, Real.cos_arcsin]; rfl
  set Θ := β - α with hΘ
  have hlt : α < β := Real.strictMonoOn_arcsin ⟨by linarith, hsq1⟩ ⟨by linarith, hsM1⟩
    (Real.sqrt_lt_sqrt hq.le hqM)
  have hΘpos : 0 < Θ := by rw [hΘ]; linarith
  have hsinΘ : Real.sin Θ = Real.sqrt M * ρ - R (Real.sqrt M) * Real.sqrt codeQ := by
    rw [hΘ, Real.sin_sub, hsa, hca, hsb, hcb]
  have hcosΘ : Real.cos Θ = R (Real.sqrt M) * ρ + Real.sqrt M * Real.sqrt codeQ := by
    rw [hΘ, Real.cos_sub, hsa, hca, hsb, hcb]
  set κ := Θ / ρ with hκ
  have hκpos : 0 < κ := div_pos hΘpos hR
  funext j
  rw [onSlice_eq, inHalf_decomp]
  set z := ⟪optEight j, ez⟫ with hzdef
  have hz2 : z ^ 2 = codeQ := z_sq j
  set w := (z / Real.sqrt codeQ) • ez - Real.sqrt codeQ • optEight j with hw
  have hwn : ‖w‖ = ρ := by
    have hzz : ⟪ez, optEight j⟫ = z := real_inner_comm (optEight j) ez
    have h2 : ‖w‖ ^ 2 = ρ ^ 2 := by
      rw [hw, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        ez_norm, opt_norm, hzz, hRq2, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs]
      have hm : z / Real.sqrt codeQ * (Real.sqrt codeQ * z) = codeQ := by
        field_simp
        rw [← hz2]
      rw [mul_one, mul_one, sq_abs, div_pow, hz2, hsq, hm, div_self hq.ne']
      ring
    nlinarith [norm_nonneg w, h2]
  have hvn : ‖merid κ j‖ = Θ := by
    show ‖κ • w‖ = Θ
    rw [norm_smul, hwn, Real.norm_eq_abs, abs_of_pos hκpos, hκ]
    field_simp
  show point (optEight j) (κ • w) = _
  rw [point]
  rw [show ‖κ • w‖ = Θ from hvn]
  have e : Real.cos Θ • optEight j + (Real.sin Θ / Θ) • (κ • w) =
      (Real.cos Θ - Real.sin Θ / Θ * κ * Real.sqrt codeQ) • optEight j +
        (Real.sin Θ / Θ * κ * (z / Real.sqrt codeQ)) • ez := by
    rw [hw]; module
  rw [e]
  have c1 : Real.cos Θ - Real.sin Θ / Θ * κ * Real.sqrt codeQ = R (Real.sqrt M) / ρ := by
    rw [hκ, hsinΘ, hcosΘ]
    field_simp
    linear_combination (R (Real.sqrt M)) * hRq2 + R (Real.sqrt M) * hsq
  have c2 : Real.sin Θ / Θ * κ * (z / Real.sqrt codeQ) =
      z / Real.sqrt codeQ * (Real.sqrt M - R (Real.sqrt M) * Real.sqrt codeQ / ρ) := by
    rw [hκ, hsinΘ]
    field_simp
  rw [c1, c2]

/-- 小放宽量时 `inHalf M 0 0 0` 与编码点同类型。 -/
theorem antiprism_type (hM501 : M501) (hM534 : M534) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasType (inHalf (codeQ + δ) 0 0 0) D4d [8] := by
  obtain ⟨r0, δ0, hr0, -, h0, -⟩ := hM501 8 optEight D4d [8] opt_config opt_fullRank hM534.1
  have hc : Continuous (fun δ : ℝ => (Real.arcsin (Real.sqrt (codeQ + δ)) -
      Real.arcsin (Real.sqrt codeQ)) / R (Real.sqrt codeQ)) := by
    have := Real.continuous_arcsin
    fun_prop
  have ht : Tendsto (fun δ : ℝ => (Real.arcsin (Real.sqrt (codeQ + δ)) -
      Real.arcsin (Real.sqrt codeQ)) / R (Real.sqrt codeQ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hc.tendsto 0
    simp only [add_zero, sub_self, zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hq1 : (0 : ℝ) < 1 - codeQ := by linarith [q_bounds.2]
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (half_pos hr0)), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds hq1)] with δ hκ hδ0 hδ1
  rw [Real.dist_eq, sub_zero] at hκ
  have hδ0' : 0 < δ := hδ0
  have hn := (merid_norm_le _).trans_lt (show 2 * |_| < r0 by linarith)
  have h := (h0 _ (merid_fixed _) hn).2
  rwa [merid_onSlice (by linarith) (by linarith)] at h

end Sphere.Work.M543
