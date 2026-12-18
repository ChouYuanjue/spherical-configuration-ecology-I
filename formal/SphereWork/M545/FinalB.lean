import SphereWork.M545.FinalA

/-!
# M545：单个放宽量与罚项指数下的结论

固定满足各项小量条件的 `δ`、`H`。给定接近 `W = inHalf(q+δ, u, v, ψ)` 的全局极小构型 `Y`：
由驻点式和 `FBound` 得到罚项力的界；按上环标准化得到 `Z`，它满足 `Z_4 = τ Z_0`、
与对称点组 `W` 接近，于是由 `Main3` 的对称性定理 `Z_i = τ Z_{i+4}`，`Y` 有半转对称。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

theorem inner_diff_le {a b a' b' : E} (ha' : ‖a'‖ = 1) (hb : ‖b‖ = 1) :
    |⟪a, b⟫ - ⟪a', b'⟫| ≤ ‖a - a'‖ + ‖b - b'‖ := by
  have e : ⟪a, b⟫ - ⟪a', b'⟫ = ⟪a - a', b⟫ + ⟪a', b - b'⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have := abs_real_inner_le_norm (a - a') b; rwa [hb, mul_one] at this
  · have := abs_real_inner_le_norm a' (b - b'); rwa [ha', one_mul] at this

section step
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {cf : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = cf + ∑ j, w j * expPot (lam j) t)
  (hpos : ∀ j, 0 < w j ∧ 0 < lam j)

include hf in
theorem stat_capped {c H M : ℝ} (hH : 0 < H) {Y : Points 8}
    (hY : Minimum (dot (cappedPot f M c H)) Y) :
    ∀ v, Tangent Y v → firstVar f Y v +
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ * edgeD Y v i j = 0 := by
  have hfd : ∀ t, t < 1 → DifferentiableAt ℝ f t := fun t ht =>
    (hasDerivAt_f hf ht).differentiableAt
  have hY1 : ∀ i j, i < j → ⟪Y i, Y j⟫ < 1 := fun i j hij =>
    inner_lt_one (hY.1.2 i) (hY.1.2 j) (hY.1.1.ne hij.ne)
  intro v hv
  have h := stationary_of_min (capped_diff (M := M) (c := c) hH.ne' hfd) hY v hv
  rwa [firstVar_capped hH.ne' hfd hY1] at h

include hf hpos in
/-- 单个 `δ`、`H` 下的结论。 -/
theorem local_step {K c0 ρc KT ρT K' Cu ρu εn ρn A1 A2 : ℝ}
    (hK : 0 ≤ K) (hc0 : 0 < c0)
    (hcoerc : ∀ m : Points 8, dist m optEight < ρc → (∀ i, ‖m i‖ = 1) →
      (∀ i, m (i + 4) = tau (m i)) → ∀ v : Points 8, Tangent m v →
      (∀ i, v (i + 4) = -tau (v i)) → v 0 = 0 →
      c0 * ∑ i, ‖v i‖ ^ 2 ≤ Qf w lam (betaF w lam) m v + K * LA m v)
    (hKT : 0 ≤ KT)
    (hTgL : ∀ Y : Points 8, dist Y optEight < ρT →
      ∀ i, ‖Tg w lam (betaF w lam) Y i‖ ≤ KT * dist Y optEight)
    (hK' : 0 ≤ K') (hCu0 : 0 ≤ Cu)
    (hudL : ∀ Y : Points 8, dist Y optEight < ρu →
      (∀ m j, |edgeD Y (ud m Y) j (j + 2) - (if j = m then 1 else 0)| ≤
        K' * dist Y optEight) ∧ ∀ m, ‖ud m Y‖ ≤ Cu)
    (hnrmL : ∀ Y : Points 8, dist Y optEight < ρn →
      dist (nrm Y) optEight < εn ∧ sv Y ≠ 0 ∧ dv Y ≠ 0)
    (hεn : 0 < εn) (hεn8 : 2 * εn ≤ 1 / 4) (hεnρ : 5 * εn < ρc)
    (hεnS : 64 * K * (2 * (2 * εn)) ^ 4 + CL w lam (betaF w lam) * (2 * (2 * εn)) ≤ c0 / 2)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hβ : 0 < betaF w lam)
    {c δ H u v ψ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hWn : ∀ i, ‖inHalf (codeQ + δ) u v ψ i‖ = 1)
    (hWA : ∀ m, ⟪inHalf (codeQ + δ) u v ψ m, inHalf (codeQ + δ) u v ψ (m + 2)⟫ = codeQ + δ)
    (hWO : dist (inHalf (codeQ + δ) u v ψ) optEight ≤ εn)
    (hWO2 : dist (inHalf (codeQ + δ) u v ψ) optEight + δ ^ 2 / 2 ≤ A1 * δ)
    (hBO : dist (inHalf (codeQ + δ) 0 0 0) optEight + A1 * δ ≤ A2 * δ)
    (hdT : A1 * δ < ρT) (hdu : A1 * δ < ρu) (hdn : A1 * δ < ρn) (hd2 : A1 * δ ≤ 2)
    (hdδ : 2 * (A1 * δ) ^ 2 ≤ δ / 4) (hA2δ : A2 * δ ≤ 2)
    (hsmall2 : 2 * (A2 * δ) ^ 2 + 16 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * Cu) ≤ δ / 2)
    (hEc : δ * Ecc w lam KT K' Cu A1 A2 ≤ betaF w lam / 2)
    (hEP : 64 * (δ * Ecc w lam KT K' Cu A1 A2) + 8 * (δ * Pcc w lam KT K' Cu A1 A2) < c0 / 2)
    (hH : 0 < H) (hHK : K ≤ H * betaF w lam / 4)
    (hexp : c * Real.exp (-(H * (δ / 2))) ≤ δ ^ 2)
    {Y : Points 8} (hYmin : Minimum (dot (cappedPot f (codeQ + δ) c H)) Y)
    (hYW : dist (inHalf (codeQ + δ) u v ψ) Y ≤ δ ^ 2 / 2) :
    HasHalfTurn Y := by
  set M := codeQ + δ with hM
  set W := inHalf M u v ψ with hWdef
  set B := inHalf M 0 0 0 with hBdef
  have hYn : ∀ i, ‖Y i‖ = 1 := hYmin.1.2
  have hY1 : ∀ i j, i < j → ⟪Y i, Y j⟫ < 1 := fun i j hij =>
    inner_lt_one (hYn i) (hYn j) (hYmin.1.1.ne hij.ne)
  have hst := stat_capped hf hH hYmin
  -- 距离
  have hdY : dist Y optEight ≤ A1 * δ := by
    have := dist_triangle Y W optEight
    rw [dist_comm Y W] at this
    linarith
  have hdY2 : 2 * dist Y optEight ^ 2 ≤ δ / 4 := by
    have h0 : 0 ≤ dist Y optEight := dist_nonneg
    have : dist Y optEight ^ 2 ≤ (A1 * δ) ^ 2 := pow_le_pow_left₀ h0 hdY 2
    linarith
  obtain ⟨hud, hCu⟩ := hudL Y (lt_of_le_of_lt hdY hdu)
  have hTg := hTgL Y (lt_of_le_of_lt hdY hdT)
  -- 步距二内积的偏差
  have hηa : ∀ m, |⟪Y m, Y (m + 2)⟫ - M| ≤ δ ^ 2 := by
    intro m
    rw [← hWA m]
    have h1 := inner_diff_le (a := Y m) (b := Y (m + 2)) (a' := W m) (b' := W (m + 2))
      (hWn m) (hYn (m + 2))
    have h2 : ‖Y m - W m‖ ≤ δ ^ 2 / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact (dist_le_pi_dist W Y m).trans hYW
    have h3 : ‖Y (m + 2) - W (m + 2)‖ ≤ δ ^ 2 / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact (dist_le_pi_dist W Y (m + 2)).trans hYW
    linarith
  -- 基准反棱柱
  have hδ0 : 0 ≤ δ := hδ.le
  have hBn : ∀ i, ‖B i‖ = 1 := base_unit hδ0 hδ1
  have hBA : ∀ m, ⟪B m, B (m + 2)⟫ = M := by
    have hq := q_bounds
    have hMn : 0 ≤ M := by linarith
    have hz1 : (Real.sqrt M * Real.exp 0) ^ 2 ≤ 1 := by
      rw [Real.exp_zero, mul_one, Real.sq_sqrt hMn]; linarith
    have hz1' : (Real.sqrt M * Real.exp (-0)) ^ 2 ≤ 1 := by rw [neg_zero]; exact hz1
    exact fun m => inHalf_A hMn hz1 hz1 hz1' hz1' m
  have hBC : ∀ i j, i < j → ¬ isA i j → ⟪B i, B j⟫ ≤ M - 2 * δ := fun i j hij hA => by
    have := base_nonA hδ0 hδ1 i j hij hA; rw [hM]; linarith
  have hrB : ∀ i, ‖B i - Y i‖ ≤ A2 * δ := by
    intro i
    rw [← dist_eq_norm]
    refine (dist_le_pi_dist B Y i).trans ?_
    have := dist_triangle B optEight Y
    rw [dist_comm optEight Y] at this
    linarith
  -- 罚项力
  have hβ0 := hβ.le
  have hP := fb_nonA hf hpos hc hH hYn hY1 hst hKT hK' hCu0 hA1 hA2 hβ0 hTg hud hCu hδ
    (by linarith) hM hdY (hdY.trans hd2) hdY2 hexp hBn hBA hBC hrB hA2δ hηa hsmall2
  have hAε := fb_A hf hpos hc hH hYn hY1 hst hKT hK' hCu0 hA1 hA2 hβ0 hTg hud hCu hδ
    (by linarith) hM hdY (hdY.trans hd2) hdY2 hexp hBn hBA hBC hrB hA2δ hηa hsmall2
  -- 标准化
  obtain ⟨hZO, hs, hd⟩ := hnrmL Y (lt_of_le_of_lt hdY hdn)
  set Z := nrm Y with hZdef
  have hZn : ∀ i, ‖Z i‖ = 1 := nrm_norm hYn hs hd
  have hZin : ∀ i j, ⟪Z i, Z j⟫ = ⟪Y i, Y j⟫ := nrm_inner hYn hs hd
  have hZ04 : Z 4 = tau (Z 0) := nrm_04 hYn hs hd
  have hZsh : shape Z = shape Y := shape_nrm hYn hs hd
  have hZmin : Minimum (dot (cappedPot f M c H)) Z := minimum_shape hYmin hZsh.symm
  have hZ1 : ∀ i j, i < j → ⟪Z i, Z j⟫ < 1 := fun i j hij => by rw [hZin]; exact hY1 i j hij
  have hstZ := stat_capped hf hH hZmin
  have hAZ : ∀ m, |pen c H M ⟪Z m, Z (m + 2)⟫ - betaF w lam| ≤
      δ * Ecc w lam KT K' Cu A1 A2 := fun m => by rw [hZin]; exact hAε m
  have hPZ : ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j), pen c H M ⟪Z i, Z j⟫ ≤
      δ * Pcc w lam KT K' Cu A1 A2 := by
    simp only [hZin]; exact hP
  -- 与对称点组的距离
  have hZW : ∀ i, ‖Z i - W i‖ ≤ 2 * εn := by
    intro i
    rw [← dist_eq_norm]
    refine (dist_le_pi_dist Z W i).trans ?_
    have := dist_triangle Z optEight W
    rw [dist_comm optEight W] at this
    linarith
  have hdd : ∀ i, ‖dd Z i‖ ≤ 2 * εn := dd_le_of_sym (inHalf_sym M u v ψ) hZW
  have hmc : dist (mm Z) optEight < ρc := by
    rw [dist_pi_lt_iff (by linarith)]
    intro i
    have h1 := mm_sub_le hZn i (lt_of_le_of_lt (hdd i) (by linarith))
    have h2 : dist (Z i) (optEight i) < εn := lt_of_le_of_lt (dist_le_pi_dist Z optEight i) hZO
    rw [dist_eq_norm] at h2 ⊢
    calc ‖mm Z i - optEight i‖ ≤ ‖mm Z i - Z i‖ + ‖Z i - optEight i‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 2 * (2 * εn) + εn := by linarith [hdd i]
      _ ≤ ρc := by linarith
  -- 对称性
  have hsm : 64 * K * (2 * (2 * εn)) ^ 4 + CL w lam (betaF w lam) * (2 * (2 * εn)) +
      64 * (δ * Ecc w lam KT K' Cu A1 A2) + 8 * (δ * Pcc w lam KT K' Cu A1 A2) < c0 := by
    linarith
  have hsym := sym_of_stationary hf hpos hK hc0 hcoerc hc hH hZn hZ1 hZ04 hstZ hβ0 hAZ hEc hPZ
    hHK hdd hεn8 hmc hsm
  exact hasHalfTurn_of_shape hZsh.symm (hasHalfTurn_of_sym hsym)

end step

end Sphere.Work.M545
