import SphereWork.M539.CurveDer

/-!
# M539：编码处的扭角斜率

`M = q` 时 `curveD` 关于 `v` 在零处导数为零，`e = √q e⁻ᵛ` 的导数为 `-√q`；
`zz = (q + de)/(R(d)R(e))` 的导数为 `-q(1 + q)/(1 - q)²`，再经反余弦得
`ψ₁ = √2·q(1 + q)/(1 - q)²`，且 `(1 + q)/(1 - q) = K`。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M539
open Sphere Sphere.Tasks

theorem dcd_zero (M : ℝ) : dcd M 0 = 0 := by
  have h1 : dck M 0 = 0 := by rw [dck, cb_zero, ce_zero]; ring
  have h2 : dcr M 0 = 0 := by rw [dcr, h1, cb_zero, ce_zero]; ring
  rw [dcd, h1, h2]; simp

theorem hasDerivAt_R {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) (h1 : g x ^ 2 < 1) :
    HasDerivAt (fun v => R (g v)) (-(g x * g') / R (g x)) x := by
  have hpos : 0 < 1 - g x ^ 2 := by linarith
  have h := ((hasDerivAt_const x (1 : ℝ)).sub (hg.pow 2)).sqrt hpos.ne'
  unfold R
  refine h.congr_deriv ?_
  have hs : Real.sqrt (1 - g x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- `(1 + q)/(1 - q) = K`。 -/
theorem K_eq : (1 + codeQ) = eightK * (1 - codeQ) := by
  have h := q_mul
  have hs := sqrt2_sq
  have hsp : 0 < Real.sqrt 2 := by positivity
  unfold eightK
  field_simp
  linear_combination h

/-- 扭角在编码处的斜率。 -/
theorem hasDerivAt_psi_q :
    HasDerivAt (fun v => curvePsi codeQ v)
      (Real.sqrt 2 * codeQ * (1 + codeQ) / (1 - codeQ) ^ 2) 0 := by
  have hq := q_bounds
  have hr := sqrt_q_pos
  have hr2 := sq_sqrt_q
  have hcr := cr_q0_pos
  have hcd0 := cd_q0
  have hce0 := ce_zero codeQ
  have hRq2 := Rq_sq
  have hRq : 0 < R (Real.sqrt codeQ) := R_pos (by rw [hr2]; linarith)
  -- 两个高度的导数
  have hd : HasDerivAt (fun v => cd codeQ v) 0 0 := by
    have := hasDerivAt_cd (M := codeQ) (v := 0) hcr.ne'
    rwa [dcd_zero] at this
  have he : HasDerivAt (fun v => ce codeQ v) (-ce codeQ 0) 0 := hasDerivAt_ce codeQ 0
  have hd1 : cd codeQ 0 ^ 2 < 1 := by rw [hcd0, hr2]; linarith
  have he1 : ce codeQ 0 ^ 2 < 1 := by rw [hce0, hr2]; linarith
  have hRd := hasDerivAt_R hd hd1
  have hRe := hasDerivAt_R he he1
  have hN := (hasDerivAt_const (0 : ℝ) codeQ).add (hd.mul he)
  have hD := hRd.mul hRe
  have hDne : R (cd codeQ 0) * R (ce codeQ 0) ≠ 0 := by
    rw [hcd0, hce0]; positivity
  have hz := hN.div hD hDne
  -- 反余弦
  have hz0 : (codeQ + cd codeQ 0 * ce codeQ 0) / (R (cd codeQ 0) * R (ce codeQ 0)) =
      Real.sqrt 2 / 2 := zz_q0
  have hs2 := sqrt2_bounds
  have ha := Real.hasDerivAt_arccos (x := Real.sqrt 2 / 2) (by linarith) (by linarith)
  rw [← hz0] at ha
  have hψ := (ha.comp (0 : ℝ) hz).sub_const (Real.pi / 4)
  simp only [curvePsi_eq, cpsi]
  refine hψ.congr_deriv ?_
  -- 化简
  rw [hz0]
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [hcd0, hce0]
  have hsq : Real.sqrt (1 - (Real.sqrt 2 / 2) ^ 2) = Real.sqrt 2 / 2 := by
    rw [div_pow, sqrt2_sq]
    rw [show (1 : ℝ) - 2 / 2 ^ 2 = (Real.sqrt 2 / 2) ^ 2 by rw [div_pow, sqrt2_sq]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [hsq]
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have h1q : (1 - codeQ) ≠ 0 := by linarith
  generalize Real.sqrt codeQ = r at hr hr2 hRq hRq2 ⊢
  generalize R r = ρ at hRq hRq2 ⊢
  have hs := sqrt2_sq
  field_simp
  linear_combination (2 * (codeQ - 1) ^ 2 * (2 * codeQ + r ^ 2 + ρ ^ 2)) * hr2 +
    (codeQ * (codeQ ^ 2 * Real.sqrt 2 ^ 2 + 2 * codeQ ^ 2 - codeQ * ρ ^ 2 * Real.sqrt 2 ^ 2 -
      4 * codeQ - ρ ^ 2 * Real.sqrt 2 ^ 2 - Real.sqrt 2 ^ 2 + 2)) * hRq2 +
    (-codeQ * (codeQ - 1) ^ 2 * (codeQ + 1)) * hs

end Sphere.Work.M539
