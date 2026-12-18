/- Adapted from SphereWork/M543/Anti.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #831, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. Retained the axis and height formulas. The type will follow directly by equivariance. -/
import SphereWork.M549.Bases
import SphereWork.M549.Stable

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset
namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-- 竖直单位向量。 -/
def ez : E := xyz 0 0 1

theorem inHalf_zero (M : ℝ) : inHalf M 0 0 0 = ring8 (Real.sqrt M) (Real.sqrt M) (Real.sqrt M)
    (Real.sqrt M) (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) := by
  rw [inHalf_ring8]
  simp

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
  rw [frameOp, optEight_ring8,zq,cq, Fin.sum_univ_eight]
  apply PiLp.ext; intro k
  simp only [ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7, ez, ip,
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

theorem inHalf_decomp {M : ℝ} (j : Fin 8) :
    inHalf M 0 0 0 j = (R (Real.sqrt M) / R (Real.sqrt codeQ)) • optEight j +
      ((⟪optEight j, ez⟫ / Real.sqrt codeQ) *
        (Real.sqrt M - R (Real.sqrt M) * Real.sqrt codeQ / R (Real.sqrt codeQ))) • ez := by
  have hR := good_base.Ra
  have hs := sqrt_q_pos
  rw [inHalf_zero,optEight_ring8,zq,cq]
  fin_cases j <;> apply PiLp.ext <;> intro k <;> fin_cases k <;>
  simp [ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7, ez, ip,
    xyz_apply0, xyz_apply1, xyz_apply2] <;> field_simp <;> ring


lemma preserve_anti {Q : O} {σ : Equiv.Perm (Fin 8)} (hs : ∀ i, optEight (σ i) = Q (optEight i))
    (M : ℝ) (i) : inHalf M 0 0 0 (σ i) = Q (inHalf M 0 0 0 i) := by
  obtain ⟨u,c⟩ := ez_fixed hs
  have e : ⟪Q (optEight i), Q ez⟫ = ⟪optEight i,ez⟫ := Q.inner_map_map _ _
  rw [u,real_inner_smul_right] at e
  rw [inHalf_decomp,inHalf_decomp,hs,map_add,map_smul,map_smul,u,smul_smul]
  congr 2
  rcases c with c|c
  · rw [c,one_mul] at e
    rw [e,c,mul_one]
  · rw [c,neg_one_mul] at e
    rw [← e,c]
    ring

lemma type_anti (h : M534) :
    ∀ᶠ δ in 𝓝 (0:ℝ), HasType (inHalf (cap δ) 0 0 0) D4d [8] := by
  have e : Tendsto (fun t : ℝ => (t,(0:Coord))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have t : Tendsto (fun δ => inHalf (cap δ) 0 0 0) (𝓝 0) (𝓝 optEight) := by
    simpa [Function.comp_def,Function.uncurry,shapeAt,uh,vh] using (shapeAt_tendsto 0).comp e
  filter_upwards [t.eventually (Stability.type_near opt_config opt_fullRank h.1),
    e.eventually (params_good 0)] with δ u v
  apply u
  · simpa [shapeAt,uh,vh] using config_at v
  · exact fun _ _ a => preserve_anti a _

end Sphere.Proofs.M549Work
