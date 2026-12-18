import SphereWork.M541.A.Final

/-!
# M541（A）：对混合权的一致化

两原子势 `mixSoft w = softExp (1/10) + w • softExp 20` 关于 `w` 仿射。固定构型与方向后，
一阶变分、沿奇方向转动的二阶导数 `Psi` 与 `inHalf` 能量都关于 `w` 仿射，
故在正权闭区间 `[w₁, w₂]` 两端成立的严格不等式在整个区间上成立。
据此把 M537 证明中依赖势的三处（奇方向曲率下界、八个步距二等式、能量的二阶导数上界）
换成对整个区间一致的形式。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter

namespace Sphere.Work.M541.A
open Sphere Sphere.Tasks

/-! ## 两原子势 -/

abbrev f1 : ℝ → ℝ := softExp (1 / 10)
abbrev f2 : ℝ → ℝ := softExp 20

theorem mix_rep (w t : ℝ) : mixSoft w t = (-10 - w / 20) +
    ∑ j : Fin 2, (![10, w / 20] : Fin 2 → ℝ) j * expPot ((![1 / 10, 20] : Fin 2 → ℝ) j) t := by
  simp only [mixSoft, softExp, expPot, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  ring

theorem mix_pos {w : ℝ} (hw : 0 < w) :
    ∀ j : Fin 2, 0 < (![10, w / 20] : Fin 2 → ℝ) j ∧ 0 < (![1 / 10, 20] : Fin 2 → ℝ) j := by
  intro j
  fin_cases j
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by simp; positivity, by norm_num⟩

theorem mix_hf (w : ℝ) : ∀ t : ℝ, t < 1 → mixSoft w t = (-10 - w / 20) +
    ∑ j : Fin 2, (![10, w / 20] : Fin 2 → ℝ) j * expPot ((![1 / 10, 20] : Fin 2 → ℝ) j) t :=
  fun t _ => mix_rep w t

theorem deriv_mix (w : ℝ) : deriv (mixSoft w) = fun t => deriv f1 t + w * deriv f2 t := by
  funext t
  have h1 := hasDerivAt_softExp (s := 1 / 10) (by norm_num) t
  have h2 := hasDerivAt_softExp (s := 20) (by norm_num) t
  have h : HasDerivAt (mixSoft w) (Real.exp (1 / 10 * t) + w * Real.exp (20 * t)) t :=
    h1.add (h2.const_mul w)
  rw [h.deriv, h1.deriv, h2.deriv]

theorem deriv2_mix (w t : ℝ) :
    iteratedDeriv 2 (mixSoft w) t = iteratedDeriv 2 f1 t + w * iteratedDeriv 2 f2 t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_mix, deriv2_softExp (by norm_num),
    deriv2_softExp (by norm_num), deriv_softExp (by norm_num), deriv_softExp (by norm_num)]
  have h1 := hasDerivAt_exp_mul (1 / 10) t
  have h2 := hasDerivAt_exp_mul 20 t
  have h : HasDerivAt (fun t => Real.exp (1 / 10 * t) + w * Real.exp (20 * t))
      (Real.exp (1 / 10 * t) * (1 / 10) + w * (Real.exp (20 * t) * 20)) t := h1.add (h2.const_mul w)
  show deriv (fun t => Real.exp (1 / 10 * t) + w * Real.exp (20 * t)) t = _
  rw [h.deriv]
  ring

theorem Psi_mix (w k1 k2 : ℝ) (W : Points 8) :
    Psi (mixSoft w) k1 k2 W = Psi f1 k1 k2 W + w * Psi f2 k1 k2 W := by
  unfold Psi
  simp only [deriv_mix, deriv2_mix, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem firstVar_mix (w : ℝ) (X v : Points 8) :
    firstVar (mixSoft w) X v = firstVar f1 X v + w * firstVar f2 X v := by
  unfold firstVar
  simp only [deriv_mix, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem F_mix (w : ℝ) (p : P4) : F (mixSoft w) p = F f1 p + w * F f2 p := by
  unfold F Energy dot mixSoft
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]

/-- 仿射函数在区间上大于两端的公共下界。 -/
theorem affine_gt {a b m w w1 w2 : ℝ} (hw : w ∈ Set.Icc w1 w2) (h1 : m < a + w1 * b)
    (h2 : m < a + w2 * b) : m < a + w * b := by
  rcases le_or_gt 0 b with hb | hb
  · nlinarith [hw.1]
  · nlinarith [hw.2]

/-- 仿射函数在区间上小于两端的公共上界。 -/
theorem affine_lt {a b m w w1 w2 : ℝ} (hw : w ∈ Set.Icc w1 w2) (h1 : a + w1 * b < m)
    (h2 : a + w2 * b < m) : a + w * b < m := by
  have := affine_gt (a := -a) (b := -b) (m := -m) hw (by linarith) (by linarith)
  linarith

theorem mix_diff (w : ℝ) : ∀ t, t < 1 → DifferentiableAt ℝ (mixSoft w) t := by
  intro t _
  exact ((hasDerivAt_softExp (s := 1 / 10) (by norm_num) t).add
    ((hasDerivAt_softExp (s := 20) (by norm_num) t).const_mul w)).differentiableAt

/-- 由编码附近的符号得到八个步距二等式（与势的具体形式无关）。 -/
theorem eq_core {f : ℝ → ℝ} (hdiff : ∀ t, t < 1 → DifferentiableAt ℝ f t) {X : Points 8}
    (hs : ∀ i₀ : Fin 8, (∀ i, i ≠ i₀ → edgeD X (vf i₀ X) i (i + 2) < 0) ∧
      (∀ i, edgeD X (vf i₀ X) i (i + 1) < 0) ∧ firstVar f X (vf i₀ X) < 0)
    (hfar : ∀ i : Fin 8, ⟪X i, X (i + 3)⟫ < codeQ ∧ ⟪X i, X (i + 4)⟫ < codeQ) :
    ∀ M : ℝ, codeQ ≤ M → M < 1 → capMin f M X → ∀ i : Fin 8, ⟪X i, X (i + 2)⟫ = M := by
  intro M hM hM1 hcap i₀
  by_contra hne
  have hlt : ⟪X i₀, X (i₀ + 2)⟫ < M :=
    lt_of_le_of_ne (maxLe_ne hcap.2.1 (by
      intro h
      have := congrArg (fun x => x - i₀) h
      simp at this)) hne
  have hfo := first_order hcap hM1 hdiff (vf i₀ X) (vf_tangent hcap.1.2 i₀) (by
    intro i j hij heq
    obtain ⟨d, rfl⟩ : ∃ d : Fin 8, j = i + d := ⟨j - i, by abel⟩
    rcases fin8_cases d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hij
    · exact (hs i₀).2.1 i
    · by_cases hi : i = i₀
      · subst hi; exact absurd heq hlt.ne
      · exact (hs i₀).1 i hi
    · exact absurd heq (ne_of_lt ((hfar i).1.trans_le hM))
    · exact absurd heq (ne_of_lt ((hfar i).2.trans_le hM))
    · have e : i + 5 + 3 = i := by rw [add_assoc]; exact add_eq_left.mpr rfl
      have : ⟪X i, X (i + 5)⟫ = ⟪X (i + 5), X (i + 5 + 3)⟫ := by
        rw [e, real_inner_comm]
      exact absurd heq (by rw [this]; exact ne_of_lt ((hfar (i + 5)).1.trans_le hM))
    · have e : i + 6 + 2 = i := by rw [add_assoc]; exact add_eq_left.mpr rfl
      rw [edgeD_symm]
      have h6 := (hs i₀).1 (i + 6)
      rw [e] at h6
      by_cases hi : i + 6 = i₀
      · exfalso
        have : ⟪X i₀, X (i₀ + 2)⟫ = M := by
          rw [← hi, e, real_inner_comm]; exact heq
        exact hlt.ne this
      · exact h6 hi
    · have e : i + 7 + 1 = i := by rw [add_assoc]; exact add_eq_left.mpr rfl
      rw [edgeD_symm]
      have h7 := (hs i₀).2.1 (i + 7)
      rwa [e] at h7)
  linarith [(hs i₀).2.2]


/-! ## 能量的光滑性与二阶导数上界 -/

theorem F_contDiff {f : ℝ → ℝ} {ε : ℝ}
    (hgood : ∀ p, dist p base < ε → Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
    (hf : ∀ t < 1, ContDiffAt ℝ 2 f t) : ContDiffOn ℝ 2 (F f) (Metric.ball base ε) := by
  intro p hp
  have hG := hgood p hp
  have h1 : ContDiffAt ℝ 2 (Fc f) p := cd_Fc hf hG
  have h2 : F f =ᶠ[𝓝 p] Fc f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with q hq
    exact F_eq_Fc f (hgood q hq)
  exact (h1.congr_of_eventuallyEq h2).contDiffWithinAt

theorem softExp_smooth (s : ℝ) : ∀ t < 1, ContDiffAt ℝ 2 (softExp s) t := by
  intro t _
  unfold softExp
  fun_prop

/-- 混合能量的二阶导数对区间一致有界。 -/
theorem D2_mix {ε : ℝ} (hε : 0 < ε)
    (hgood : ∀ p, dist p base < ε → Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
    {w1 w2 : ℝ} (hw1 : 0 ≤ w1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ Set.Icc w1 w2,
      ∀ x ∈ Metric.closedBall base (ε / 2), ‖fderiv ℝ (fderiv ℝ (F (mixSoft w))) x‖ ≤ K := by
  have h1 := F_contDiff hgood (softExp_smooth (1 / 10))
  have h2 := F_contDiff hgood (softExp_smooth 20)
  obtain ⟨K1, hK10, hK1⟩ := D2_bound hε h1
  obtain ⟨K2, hK20, hK2⟩ := D2_bound hε h2
  refine ⟨K1 + |w2| * K2, by positivity, fun w hw x hx => ?_⟩
  have hU : IsOpen (Metric.ball base ε) := Metric.isOpen_ball
  have hxU : x ∈ Metric.ball base ε := Metric.closedBall_subset_ball (by linarith) hx
  have d1 : ∀ p ∈ Metric.ball base ε, DifferentiableAt ℝ (F f1) p := fun p hp =>
    ((h1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num))
  have d2 : ∀ p ∈ Metric.ball base ε, DifferentiableAt ℝ (F f2) p := fun p hp =>
    ((h2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num))
  have e1 : ContDiffOn ℝ 1 (fderiv ℝ (F f1)) (Metric.ball base ε) :=
    h1.fderiv_of_isOpen hU (by norm_num)
  have e2 : ContDiffOn ℝ 1 (fderiv ℝ (F f2)) (Metric.ball base ε) :=
    h2.fderiv_of_isOpen hU (by norm_num)
  have dd1 : DifferentiableAt ℝ (fderiv ℝ (F f1)) x :=
    (e1.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
  have dd2 : DifferentiableAt ℝ (fderiv ℝ (F f2)) x :=
    (e2.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
  have hfun : F (mixSoft w) = fun p => F f1 p + w * F f2 p := funext (F_mix w)
  have hev : fderiv ℝ (F (mixSoft w)) =ᶠ[𝓝 x]
      fun p => fderiv ℝ (F f1) p + w • fderiv ℝ (F f2) p := by
    filter_upwards [hU.mem_nhds hxU] with p hp
    rw [hfun, fderiv_fun_add (d1 p hp) ((d2 p hp).const_mul w), fderiv_const_mul (d2 p hp)]
  have dd2' : DifferentiableAt ℝ (fun y => w • fderiv ℝ (F f2) y) x := dd2.const_smul w
  rw [hev.fderiv_eq, fderiv_fun_add dd1 dd2', fderiv_fun_const_smul dd2]
  have hwabs : |w| ≤ |w2| := by
    rw [abs_of_nonneg (le_trans hw1 hw.1), abs_of_nonneg (le_trans hw1 (hw.1.trans hw.2))]
    exact hw.2
  have a1 := hK1 x hx
  have a2 := hK2 x hx
  have s1 := ContinuousLinearMap.opNorm_add_le (fderiv ℝ (fderiv ℝ (F f1)) x)
    (w • fderiv ℝ (fderiv ℝ (F f2)) x)
  have s2 := ContinuousLinearMap.opNorm_smul_le w (fderiv ℝ (fderiv ℝ (F f2)) x)
  rw [Real.norm_eq_abs] at s2
  have s3 := mul_le_mul hwabs a2 (ContinuousLinearMap.opNorm_nonneg _) (abs_nonneg _)
  linarith

section fam
variable (hM535 : M535) (hM519 : M519) {w1 w2 : ℝ} (hw1 : 0 < w1) (hw12 : w1 ≤ w2)
include hM535 hM519 hw1 hw12

/-- 奇方向曲率下界对区间一致。 -/
theorem near_ball_fam : ∃ m : ℝ, 0 < m ∧ ∃ ρ > 0, ∀ w ∈ Set.Icc w1 w2, ∀ W,
    dist W optEight < ρ → NearO (mixSoft w) m W := by
  obtain ⟨m1, hm1, ρ1, hρ1, h1⟩ :=
    near_ball hM535 hM519 (mix_hf w1) (mix_pos hw1) (by norm_num : 0 < 2)
  obtain ⟨m2, hm2, ρ2, hρ2, h2⟩ :=
    near_ball hM535 hM519 (mix_hf w2) (mix_pos (lt_of_lt_of_le hw1 hw12)) (by norm_num : 0 < 2)
  refine ⟨min m1 m2, lt_min hm1 hm2, min ρ1 ρ2, lt_min hρ1 hρ2, fun w hw W hW => ?_⟩
  obtain ⟨a1, b1, c1⟩ := h1 W (lt_of_lt_of_le hW (min_le_left _ _))
  obtain ⟨-, b2, -⟩ := h2 W (lt_of_lt_of_le hW (min_le_right _ _))
  refine ⟨a1, fun k1 k2 hk => ?_, c1⟩
  have e1 := b1 k1 k2 hk
  have e2 := b2 k1 k2 hk
  rw [Psi_mix] at e1 e2 ⊢
  exact affine_gt (a := Psi f1 k1 k2 W) (b := Psi f2 k1 k2 W) hw
    (lt_of_le_of_lt (min_le_left _ _) e1) (lt_of_le_of_lt (min_le_right _ _) e2)

/-- 八个步距二等式对区间一致。 -/
theorem eq_A_fam : ∀ᶠ X in 𝓝 optEight, ∀ w ∈ Set.Icc w1 w2, ∀ M : ℝ, codeQ ≤ M → M < 1 →
    capMin (mixSoft w) M X → ∀ i : Fin 8, ⟪X i, X (i + 2)⟫ = M := by
  filter_upwards [near_signs hM535 hM519 (mix_hf w1) (mix_pos hw1) (by norm_num : 0 < 2),
    near_signs hM535 hM519 (mix_hf w2) (mix_pos (lt_of_lt_of_le hw1 hw12)) (by norm_num : 0 < 2),
    near_far] with X h1 h2 hfar
  intro w hw
  have hs : ∀ i₀ : Fin 8, (∀ i, i ≠ i₀ → edgeD X (vf i₀ X) i (i + 2) < 0) ∧
      (∀ i, edgeD X (vf i₀ X) i (i + 1) < 0) ∧ firstVar (mixSoft w) X (vf i₀ X) < 0 := by
    intro i₀
    refine ⟨(h1 i₀).1, (h1 i₀).2.1, ?_⟩
    have e1 := (h1 i₀).2.2
    have e2 := (h2 i₀).2.2
    rw [firstVar_mix] at e1 e2 ⊢
    generalize firstVar f1 X (vf i₀ X) = A at e1 e2 ⊢
    generalize firstVar f2 X (vf i₀ X) = B at e1 e2 ⊢
    exact affine_lt hw e1 e2
  exact eq_core (f := mixSoft w) (mix_diff w) hs hfar

/-- 离编码 `Cδ` 以内的约束极小者是 `inHalf`（对区间内的权一致）。 -/
theorem half_fam (C : ℝ) (hC : 0 < C) : ∃ C2 : ℝ, 0 < C2 ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ w ∈ Set.Icc w1 w2, ∀ X : Points 8, capMin (mixSoft w) (codeQ + δ) X →
      (∀ i, ‖optEight i - X i‖ ≤ C * δ) →
      ∃ u v ψ : ℝ, |u| + |v| + |ψ| ≤ C2 * δ ∧ shape X = shape (inHalf (codeQ + δ) u v ψ) := by
  obtain ⟨m, hm, ρ, hρ, hnear⟩ := near_ball_fam hM535 hM519 hw1 hw12
  obtain ⟨ε, hε, hgood⟩ := good_ball
  have hF : ∀ w, ContDiffOn ℝ 2 (F (mixSoft w)) (Metric.ball base ε) := fun w =>
    F_contDiff hgood (smooth_f (mix_hf w))
  obtain ⟨hC1, hC2, hC3, hC4⟩ := cd_C_ball hgood
  obtain ⟨KF, hKF0, hKF⟩ := D2_mix hε hgood hw1.le
  obtain ⟨K1, hK10, hK1⟩ := D2_bound hε hC1
  obtain ⟨K2, hK20, hK2⟩ := D2_bound hε hC2
  obtain ⟨K3, hK30, hK3⟩ := D2_bound hε hC3
  obtain ⟨K4, hK40, hK4⟩ := D2_bound hε hC4
  set K := KF + K1 + K2 + K3 + K4 with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨Ku, hKu, ru, hru, hlu⟩ := lip_parU
  obtain ⟨Kψ, hKψ, rψ, hrψ, hlψ⟩ := lip_parPsi
  have hev : ∀ᶠ X in 𝓝 optEight,
      (∀ w ∈ Set.Icc w1 w2, ∀ M, codeQ ≤ M → M < 1 → capMin (mixSoft w) M X →
        ∀ i, ⟪X i, X (i + 2)⟫ = M) ∧
      (sv X ≠ 0 ∧ dv X ≠ 0 ∧ 0 < ⟪X 2, cross (f3v X) (f1v X)⟫) ∧
      dist (nrm X) optEight < ρ / 2 := by
    filter_upwards [eq_A_fam hM535 hM519 hw1 hw12, near_frame,
      nrm_tendsto (Metric.ball_mem_nhds optEight (by linarith : (0 : ℝ) < ρ / 2))]
      with X h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r1, hr1, hX1⟩ := Metric.eventually_nhds_iff.mp hev
  set Kp := 2 * Ku * (1 + C) + Kψ * (1 + 15 * C) with hKp
  have hKp0 : 0 ≤ Kp := by positivity
  refine ⟨Kp + 1, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ev_mul_lt C hr1,
    ev_mul_lt C (by norm_num : (0 : ℝ) < 1 / 10), ev_mul_lt 1 (by norm_num : (0 : ℝ) < 1 / 100),
    ev_mul_lt (13 * C) (by linarith : 0 < ρ / 4), ev_mul_lt 1 hru, ev_mul_lt C hru,
    ev_mul_lt (1 + 15 * C) hrψ, ev_mul_lt 1 (by linarith : 0 < ε / 2),
    ev_mul_lt Kp (by linarith : 0 < ε / 2), ev_mul_lt (169 * C ^ 2) (by norm_num : (0 : ℝ) < 2),
    ev_mul_lt (K * Kp ^ 2) one_pos, ev_mul_lt (K * Kp ^ 2) hm]
    with δ hδ d1 d2 d3 d4 d5a d5b d6 d7a d7b d8 d9 d10
  intro w hw X hcap hXO
  have hδ' : 0 < δ := hδ
  have hX1w : ∀ X' : Points 8, dist X' optEight < r1 →
      (∀ M, codeQ ≤ M → M < 1 → capMin (mixSoft w) M X' → ∀ i, ⟪X' i, X' (i + 2)⟫ = M) ∧
      (sv X' ≠ 0 ∧ dv X' ≠ 0 ∧ 0 < ⟪X' 2, cross (f3v X') (f1v X')⟫) ∧
      dist (nrm X') optEight < ρ / 2 :=
    fun X' hX' => ⟨(hX1 hX').1 w hw, (hX1 hX').2.1, (hX1 hX').2.2⟩
  obtain ⟨u, v, ψ, hb, hsh⟩ := half_step (mix_hf w) (hnear w hw) hε hgood (hF w) hC1 hC2 hC3
    hC4 hK0
    (fun y hy => (hKF w hw y hy).trans (by linarith)) (fun y hy => (hK1 y hy).trans (by linarith))
    (fun y hy => (hK2 y hy).trans (by linarith)) (fun y hy => (hK3 y hy).trans (by linarith))
    (fun y hy => (hK4 y hy).trans (by linarith)) hlu hlψ hKu hKψ hX1w hC hδ' d1 d2
    (by linarith) d4 (by linarith) d5b d6 (by linarith) d7b d8 d9 d10 hcap hXO
  have hle : (2 * Ku * (1 + C) + Kψ * (1 + 15 * C)) * δ ≤ (Kp + 1) * δ :=
    mul_le_mul_of_nonneg_right (by linarith) hδ'.le
  exact ⟨u, v, ψ, hb.trans hle, hsh⟩


end fam

/-- M537 的结论对正权闭区间一致。 -/
theorem m537_fam (hM519 : M519) (hM534 : M534) (hM535 : M535) {w1 w2 : ℝ} (hw1 : 0 < w1)
    (hw12 : w1 ≤ w2) : ∃ C2 : ℝ, 0 < C2 ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ w ∈ Set.Icc w1 w2,
      ∀ X : Points 8, capMin (mixSoft w) (codeQ + δ) X → ∃ u v ψ : ℝ,
        |u| + |v| + |ψ| ≤ C2 * δ ∧ shape X = shape (inHalf (codeQ + δ) u v ψ) := by
  obtain ⟨C, hC, hloc⟩ := localize hM519 hM534
  obtain ⟨C2, hC2, hhalf⟩ := half_fam hM535 hM519 hw1 hw12 C hC
  refine ⟨C2, hC2, ?_⟩
  filter_upwards [hloc, hhalf] with δ hl hh
  intro w hw X hcap
  obtain ⟨Q, σ, hQ⟩ := hl X hcap.1 hcap.2.1
  have hsh : shape (fun i => Q (X (σ i))) = shape X := shape_of_pts Q σ (fun i => rfl)
  have hcap' : capMin (mixSoft w) (codeQ + δ) (fun i => Q (X (σ i))) :=
    capMin_shape hcap hsh.symm
  obtain ⟨u, v, ψ, hb, hs⟩ := hh w hw _ hcap' hQ
  exact ⟨u, v, ψ, hb, hsh.symm.trans hs⟩

end Sphere.Work.M541.A
