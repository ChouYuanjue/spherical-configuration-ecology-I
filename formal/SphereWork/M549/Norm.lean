/- Adapted from SphereWork/M537/Norm.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Rot

/-!
# M537：按上环标准化

在上环标架下写出构型：`nrm X j = (⟪X_j, f₁⟫, ⟪X_j, f₃ × f₁⟫, ⟪X_j, f₃⟫)`。它与 `X` 全等，
上环成为 `(Ra, 0, a)`、`(0, Rh, h)`、`(-Ra, 0, a)`、`(0, -Rh, h)`，其中 `a = ‖X_0 + X_4‖/2`、
`ah = M`（`X_2` 的第二坐标为正时）。在编码处标架就是坐标标架，故标准化关于构型在编码处连续，
且编码附近 `X_2` 的第二坐标为正。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-- 上环标架下的坐标。 -/
def nrm (X : Points 8) : Points 8 :=
  fun j => xyz ⟪X j, f1v X⟫ ⟪X j, cross (f3v X) (f1v X)⟫ ⟪X j, f3v X⟫

section std
variable {M : ℝ} {X : Points 8} (hX : ∀ j, ‖X j‖ = 1) (hs : sv X ≠ 0) (hd : dv X ≠ 0)
include hX hs hd

theorem nrm_frameO (j : Fin 8) :
    nrm X j = frameO (unit_of_ne hd) (unit_of_ne hs) (f1v_f3v hX) (X j) := rfl

theorem shape_nrm : shape (nrm X) = shape X := by
  rw [shape_eq_iff]
  exact ⟨frameO (unit_of_ne hd) (unit_of_ne hs) (f1v_f3v hX), Equiv.refl _, fun j => rfl⟩

theorem nrm_norm (j : Fin 8) : ‖nrm X j‖ = 1 := by
  rw [nrm_frameO hX hs hd, LinearIsometryEquiv.norm_map, hX j]

theorem nrm_inner (i j : Fin 8) : ⟪nrm X i, nrm X j⟫ = ⟪X i, X j⟫ := by
  rw [nrm_frameO hX hs hd, nrm_frameO hX hs hd, LinearIsometryEquiv.inner_map_map]

theorem nrm_inj (hinj : Function.Injective X) : Function.Injective (nrm X) := by
  intro i j hij
  rw [nrm_frameO hX hs hd, nrm_frameO hX hs hd] at hij
  exact hinj ((frameO _ _ _).injective hij)

omit hs hd in
theorem R_half_sv : R (‖sv X‖ / 2) = ‖dv X‖ / 2 := by
  have h := sv_dv_sq hX
  unfold R
  rw [show 1 - (‖sv X‖ / 2) ^ 2 = (‖dv X‖ / 2) ^ 2 by linarith]
  exact Real.sqrt_sq (by positivity)

/-- 标准化后的上环。 -/
theorem nrm_even (hinj : Function.Injective X) (hA : ∀ i, ⟪X i, X (i + 2)⟫ = M)
    (hy : 0 < ⟪X 2, cross (f3v X) (f1v X)⟫) :
    nrm X 0 = xyz (R (‖sv X‖ / 2)) 0 (‖sv X‖ / 2) ∧
    nrm X 4 = xyz (-R (‖sv X‖ / 2)) 0 (‖sv X‖ / 2) ∧
    nrm X 2 = xyz 0 (R (2 * M / ‖sv X‖)) (2 * M / ‖sv X‖) ∧
    nrm X 6 = xyz 0 (-R (2 * M / ‖sv X‖)) (2 * M / ‖sv X‖) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c3⟩, ⟨d1, d3⟩⟩ := ring_coords hX hA hs hd
  -- 第二坐标
  set y2 := ⟪X 2, cross (f3v X) (f1v X)⟫ with hy2
  set y6 := ⟪X 6, cross (f3v X) (f1v X)⟫ with hy6
  set h := 2 * M / ‖sv X‖ with hh
  have n2 := nrm_norm hX hs hd 2
  have n6 := nrm_norm hX hs hd 6
  have e2 : nrm X 2 = xyz 0 y2 h := by
    show xyz _ _ _ = _; rw [c1, c3]
  have e6 : nrm X 6 = xyz 0 y6 h := by
    show xyz _ _ _ = _; rw [d1, d3]
  have s2 : y2 ^ 2 + h ^ 2 = 1 := by
    have := congrArg (· ^ 2) n2
    simp only [one_pow] at this
    rw [← real_inner_self_eq_norm_sq, e2, inner_xyz] at this
    linarith
  have s6 : y6 ^ 2 + h ^ 2 = 1 := by
    have := congrArg (· ^ 2) n6
    simp only [one_pow] at this
    rw [← real_inner_self_eq_norm_sq, e6, inner_xyz] at this
    linarith
  have hRh : R h = y2 := by
    unfold R
    rw [show 1 - h ^ 2 = y2 ^ 2 by linarith]
    exact Real.sqrt_sq hy.le
  have hne : y6 ≠ y2 := by
    intro heq
    have : nrm X 6 = nrm X 2 := by rw [e2, e6, heq]
    exact absurd (nrm_inj hX hs hd hinj this) (by decide)
  have hy6 : y6 = -y2 := by
    have : (y6 - y2) * (y6 + y2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (by linarith) hne
    · linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · show xyz _ _ _ = _; rw [a1, a2, a3, R_half_sv hX]
  · show xyz _ _ _ = _; rw [b1, b2, b3, R_half_sv hX]
  · rw [e2, hRh]
  · rw [e6, hRh, hy6]

end std

/-! ## 编码处 -/

theorem xyz_add (a b c d e f : ℝ) : xyz a b c + xyz d e f = xyz (a + d) (b + e) (c + f) := by
  ext k; fin_cases k <;> simp [xyz]

theorem xyz_sub (a b c d e f : ℝ) : xyz a b c - xyz d e f = xyz (a - d) (b - e) (c - f) := by
  ext k; fin_cases k <;> simp [xyz]

theorem xyz_smul (r a b c : ℝ) : r • xyz a b c = xyz (r * a) (r * b) (r * c) := by
  ext k; fin_cases k <;> simp [xyz]

theorem sv_O : sv optEight = xyz 0 0 (2 * zq) := by
  rw [sv, optEight_ring8, ring8_0, ring8_4, xyz_add]
  exact xyz_ext (by ring) (by ring) (by ring)

theorem dv_O : dv optEight = xyz (2 * R zq) 0 0 := by
  rw [dv, optEight_ring8, ring8_0, ring8_4, xyz_sub]
  exact xyz_ext (by ring) (by ring) (by ring)

theorem Rzq_pos : 0 < R zq := by
  have := one_sub_zq_pos
  exact Real.sqrt_pos.mpr this

theorem zq_pos : 0 < zq := sqrt_q_pos

theorem norm_xyz3 (x y z : ℝ) : ‖xyz x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_xyz]
  ring_nf

theorem f3v_O : f3v optEight = xyz 0 0 1 := by
  have hz := zq_pos
  unfold f3v
  rw [sv_O, norm_xyz3, show (0 : ℝ) ^ 2 + 0 ^ 2 + (2 * zq) ^ 2 = (2 * zq) ^ 2 by ring,
    Real.sqrt_sq (by positivity), xyz_smul]
  exact xyz_ext (by ring) (by ring) (by field_simp)

theorem f1v_O : f1v optEight = xyz 1 0 0 := by
  have hr := Rzq_pos
  unfold f1v
  rw [dv_O, norm_xyz3, show (2 * R zq) ^ 2 + 0 ^ 2 + (0 : ℝ) ^ 2 = (2 * R zq) ^ 2 by ring,
    Real.sqrt_sq (by positivity), xyz_smul]
  exact xyz_ext (by field_simp) (by ring) (by ring)

theorem nrm_O : nrm optEight = optEight := by
  funext j
  rw [nrm, f3v_O, f1v_O, xyz_eta (optEight j)]
  simp only [cross, inner_xyz, xyz_apply0, xyz_apply1, xyz_apply2]
  refine xyz_ext ?_ ?_ ?_ <;> ring

theorem sv_O_ne : sv optEight ≠ 0 := by
  rw [sv_O]
  intro h
  have := congrArg (fun v : E => v 2) h
  simp [xyz] at this
  exact (ne_of_gt zq_pos) this

theorem dv_O_ne : dv optEight ≠ 0 := by
  rw [dv_O]
  intro h
  have := congrArg (fun v : E => v 0) h
  simp [xyz] at this
  exact (ne_of_gt Rzq_pos) this

/-! ## 连续性 -/

theorem contAt_normalize {g : Points 8 → E} {X0 : Points 8} (hg : Continuous g)
    (h0 : g X0 ≠ 0) : ContinuousAt (fun X => ‖g X‖⁻¹ • g X) X0 :=
  ((hg.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h0))).smul hg.continuousAt

theorem contAt_f3v : ContinuousAt f3v optEight := by
  unfold f3v
  exact contAt_normalize (g := sv) (by unfold sv; fun_prop) sv_O_ne

theorem contAt_f1v : ContinuousAt f1v optEight := by
  unfold f1v
  exact contAt_normalize (g := dv) (by unfold dv; fun_prop) dv_O_ne

theorem cont_cross : Continuous (fun p : E × E => cross p.1 p.2) := by
  unfold cross xyz
  fun_prop

theorem cont_xyz3 : Continuous (fun p : ℝ × ℝ × ℝ => xyz p.1 p.2.1 p.2.2) := by
  unfold xyz; fun_prop

theorem contAt_xyz {f g k : Points 8 → ℝ} {X0 : Points 8} (hf : ContinuousAt f X0)
    (hg : ContinuousAt g X0) (hk : ContinuousAt k X0) :
    ContinuousAt (fun X => xyz (f X) (g X) (k X)) X0 :=
  cont_xyz3.continuousAt.comp (f := fun X => (f X, g X, k X)) (hf.prodMk (hg.prodMk hk))

theorem contAt_cross_v : ContinuousAt (fun X : Points 8 => cross (f3v X) (f1v X)) optEight :=
  cont_cross.continuousAt.comp (f := fun X => (f3v X, f1v X)) (contAt_f3v.prodMk contAt_f1v)

theorem contAt_nrm : ContinuousAt nrm optEight := by
  refine continuousAt_pi.mpr fun j => ?_
  have h1 : ContinuousAt (fun X : Points 8 => X j) optEight := (continuous_apply j).continuousAt
  exact contAt_xyz (h1.inner contAt_f1v) (h1.inner contAt_cross_v) (h1.inner contAt_f3v)

theorem nrm_tendsto : Tendsto nrm (𝓝 optEight) (𝓝 optEight) := by
  have := contAt_nrm.tendsto
  rwa [nrm_O] at this

/-- 编码附近 `X_2` 在标架中的第二坐标为正，且上环两组和差非零。 -/
theorem near_frame : ∀ᶠ X in 𝓝 optEight,
    sv X ≠ 0 ∧ dv X ≠ 0 ∧ 0 < ⟪X 2, cross (f3v X) (f1v X)⟫ := by
  have h1 : ∀ᶠ X in 𝓝 optEight, sv X ≠ 0 :=
    (show Continuous sv by unfold sv; fun_prop).continuousAt.eventually_ne sv_O_ne
  have h2 : ∀ᶠ X in 𝓝 optEight, dv X ≠ 0 :=
    (show Continuous dv by unfold dv; fun_prop).continuousAt.eventually_ne dv_O_ne
  have hc : ContinuousAt (fun X : Points 8 => ⟪X 2, cross (f3v X) (f1v X)⟫) optEight :=
    ((continuous_apply 2).continuousAt).inner contAt_cross_v
  have h0 : 0 < ⟪optEight 2, cross (f3v optEight) (f1v optEight)⟫ := by
    rw [f3v_O, f1v_O, optEight_ring8, ring8_2]
    simp only [cross, inner_xyz, xyz_apply0, xyz_apply1, xyz_apply2]
    have := Rzq_pos
    nlinarith
  have h3 := continuousAt_const.eventually_lt hc h0
  filter_upwards [h1, h2, h3] with X a b c
  exact ⟨a, b, c⟩

end Sphere.Proofs.M549Work
