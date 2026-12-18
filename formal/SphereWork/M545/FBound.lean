import SphereWork.M545.Global

/-!
# M545：罚项力的 `O(δ)` 界

把 `Force1`–`Force3` 中的量代入 `dist(Y, 编码) ≤ A₁δ`、`dist(B, Y) ≤ A₂δ`、
步距二内积偏差 `≤ δ²` 与指数项 `c e^{-Hδ/2} ≤ δ²`：全部罚项力之和至多常数 `L₀`，
步距二以外的力之和至多 `δ P_c`，每条步距二边的力与 `β` 相差至多 `δ E_c`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

section consts
variable {k : ℕ} (w lam : Fin k → ℝ) (KT K' Cu A1 A2 : ℝ)

def L0c : ℝ := 448 * Fm w lam * A1 + 112 * (1 / 4 + 4 * A1)
def e1c : ℝ := 1 + 2 * A2 ^ 2
def s1c : ℝ := 2 * A2 + 8 * (e1c A2 * Cu)
def Pcc : ℝ := 2 * (8 * s1c Cu A2 * KT * A1 + 64 * betaF w lam * e1c A2 * K' * A1 +
  8 * L0c w lam A1 * e1c A2 * K' * A1 + 20 * (1 / 2 + 2 * s1c Cu A2))
def Ecc : ℝ := 8 * Cu * KT * A1 + 8 * betaF w lam * K' * A1 + L0c w lam A1 * K' * A1 +
  2 * Cu * Pcc w lam KT K' Cu A1 A2

end consts

section fb
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {cf : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = cf + ∑ j, w j * expPot (lam j) t)
  (hpos : ∀ j, 0 < w j ∧ 0 < lam j)
  {c H M δ : ℝ} (hc : 0 < c) (hH : 0 < H)
  {Y : Points 8} (hYn : ∀ i, ‖Y i‖ = 1) (hY1 : ∀ i j, i < j → ⟪Y i, Y j⟫ < 1)
  (hst : ∀ v, Tangent Y v → firstVar f Y v +
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ * edgeD Y v i j = 0)
  {KT K' Cu A1 A2 : ℝ} (hKT : 0 ≤ KT) (hK' : 0 ≤ K') (hCu0 : 0 ≤ Cu) (hA1 : 0 ≤ A1)
  (hA2 : 0 ≤ A2) (hβ : 0 ≤ betaF w lam)
  (hTg : ∀ i, ‖Tg w lam (betaF w lam) Y i‖ ≤ KT * dist Y optEight)
  (hud : ∀ m j, |edgeD Y (ud m Y) j (j + 2) - (if j = m then 1 else 0)| ≤
    K' * dist Y optEight)
  (hCu : ∀ m, ‖ud m Y‖ ≤ Cu)
  (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hMq : M = codeQ + δ)
  (hd : dist Y optEight ≤ A1 * δ) (hd2 : dist Y optEight ≤ 2)
  (hdδ : 2 * dist Y optEight ^ 2 ≤ δ / 4)
  (hexp : c * Real.exp (-(H * (δ / 2))) ≤ δ ^ 2)
include hpos in
theorem fm_nonneg : 0 ≤ Fm w lam :=
  (fd_bound w lam hpos (le_refl (1 : ℝ))).1.trans (fd_bound w lam hpos (le_refl (1 : ℝ))).2

include hf hpos hc hH hYn hY1 hst hA1 hδ hδ1 hMq hd hd2 hdδ hexp in
/-- 全部罚项力之和。 -/
theorem fb_total :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ ≤ L0c w lam A1 := by
  have hdo : ∀ i, ‖optEight i - Y i‖ ≤ dist Y optEight := fun i => by
    rw [← dist_eq_norm, dist_comm]; exact dist_le_pi_dist Y optEight i
  have h := force_total hf hpos hc hH hYn hY1 hst hδ hdo hd2 hdδ hMq
  have hFm := fm_nonneg hpos
  have hd0 : 0 ≤ dist Y optEight := dist_nonneg
  have h2 : 4 / δ * (28 * (Fm w lam * (2 * (2 * dist Y optEight))) +
      28 * ((δ / 4 + 4 * dist Y optEight) * (c * Real.exp (-(H * (δ / 2)))))) ≤
      4 / δ * (28 * (Fm w lam * (2 * (2 * (A1 * δ)))) +
        28 * ((δ / 4 + 4 * (A1 * δ)) * δ ^ 2)) := by gcongr
  have h3 : 4 / δ * (28 * (Fm w lam * (2 * (2 * (A1 * δ)))) +
      28 * ((δ / 4 + 4 * (A1 * δ)) * δ ^ 2)) =
      448 * Fm w lam * A1 + 112 * (1 / 4 + 4 * A1) * δ ^ 2 := by
    field_simp; ring
  have h4 : 112 * (1 / 4 + 4 * A1) * δ ^ 2 ≤ 112 * (1 / 4 + 4 * A1) := by
    have : δ ^ 2 ≤ 1 := by nlinarith
    have hp : 0 ≤ 112 * (1 / 4 + 4 * A1) := by positivity
    nlinarith
  unfold L0c
  linarith


/-- 代入后的代数界。 -/
theorem nonA_alg {δ A1 A2 KT K' Cu β L0 D X2 : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hKT : 0 ≤ KT) (hK' : 0 ≤ K') (hCu : 0 ≤ Cu) (hβ : 0 ≤ β)
    (hL0 : 0 ≤ L0) (hD : D ≤ A1 * δ) (hX2 : X2 ≤ δ ^ 2) :
    2 / δ * (8 * ((2 * (A2 * δ) + 8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * Cu)) * (KT * D)) +
      β * (8 * (8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * (K' * D)))) +
      L0 * (8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * (K' * D))) +
      20 * ((δ / 2 + 2 * (2 * (A2 * δ) + 8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * Cu))) * X2)) ≤
    δ * (2 * (8 * (2 * A2 + 8 * ((1 + 2 * A2 ^ 2) * Cu)) * KT * A1 +
      64 * β * (1 + 2 * A2 ^ 2) * K' * A1 + 8 * L0 * (1 + 2 * A2 ^ 2) * K' * A1 +
      20 * (1 / 2 + 2 * (2 * A2 + 8 * ((1 + 2 * A2 ^ 2) * Cu))))) := by
  have h1 : 2 / δ * (8 * ((2 * (A2 * δ) + 8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * Cu)) * (KT * D)) +
      β * (8 * (8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * (K' * D)))) +
      L0 * (8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * (K' * D))) +
      20 * ((δ / 2 + 2 * (2 * (A2 * δ) + 8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * Cu))) * X2)) ≤
      2 / δ * (8 * ((2 * (A2 * δ) + 8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * Cu)) * (KT * (A1 * δ))) +
      β * (8 * (8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * (K' * (A1 * δ))))) +
      L0 * (8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * (K' * (A1 * δ)))) +
      20 * ((δ / 2 + 2 * (2 * (A2 * δ) + 8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * Cu))) * δ ^ 2)) := by
    gcongr
  refine h1.trans ?_
  set e1 := 1 + 2 * A2 ^ 2 with he1
  have he10 : 0 ≤ e1 := by positivity
  set X := 16 * A2 * KT * A1 with hX
  set Q1 := 64 * e1 * Cu * KT * A1 + 64 * β * e1 * K' * A1 + 8 * L0 * e1 * K' * A1 + 10 +
    80 * A2 with hQ1
  set Q2 := 320 * e1 * Cu with hQ2
  have hQ10 : 0 ≤ Q1 := by positivity
  have hQ20 : 0 ≤ Q2 := by positivity
  have e2 : 2 / δ * (8 * ((2 * (A2 * δ) + 8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * Cu)) *
      (KT * (A1 * δ))) +
      β * (8 * (8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * (K' * (A1 * δ))))) +
      L0 * (8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * (K' * (A1 * δ)))) +
      20 * ((δ / 2 + 2 * (2 * (A2 * δ) + 8 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * Cu))) * δ ^ 2)) =
      2 * (δ * X + δ ^ 2 * Q1 + δ ^ 3 * Q2) := by
    rw [hX, hQ1, hQ2, he1]; field_simp; ring
  have e3 : δ * (2 * (8 * (2 * A2 + 8 * (e1 * Cu)) * KT * A1 + 64 * β * e1 * K' * A1 +
      8 * L0 * e1 * K' * A1 + 20 * (1 / 2 + 2 * (2 * A2 + 8 * (e1 * Cu))))) =
      2 * (δ * X + δ * Q1 + δ * Q2) := by
    rw [hX, hQ1, hQ2]; ring
  rw [e2, e3]
  have h2 : δ ^ 2 * Q1 ≤ δ * Q1 := mul_le_mul_of_nonneg_right (by nlinarith) hQ10
  have h3 : δ ^ 3 * Q2 ≤ δ * Q2 := mul_le_mul_of_nonneg_right (by nlinarith) hQ20
  linarith

include hf hpos hc hH hYn hY1 hst hKT hK' hCu0 hA1 hA2 hβ hTg hud hCu hδ hδ1 hMq hd hd2 hdδ hexp in
/-- 步距二以外的罚项力。 -/
theorem fb_nonA {B : Points 8} (hBn : ∀ i, ‖B i‖ = 1) (hBA : ∀ m, ⟪B m, B (m + 2)⟫ = M)
    (hBC : ∀ i j, i < j → ¬ isA i j → ⟪B i, B j⟫ ≤ M - 2 * δ)
    (hrB : ∀ i, ‖B i - Y i‖ ≤ A2 * δ) (hA2δ : A2 * δ ≤ 2)
    (hηa : ∀ m, |⟪Y m, Y (m + 2)⟫ - M| ≤ δ ^ 2)
    (hsmall : 2 * (A2 * δ) ^ 2 + 16 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * Cu) ≤ δ / 2) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j), pen c H M ⟪Y i, Y j⟫ ≤
      δ * Pcc w lam KT K' Cu A1 A2 := by
  have hΛ := fb_total hf hpos hc hH hYn hY1 hst hA1 hδ hδ1 hMq hd hd2 hdδ hexp
  have hd0 : 0 ≤ dist Y optEight := dist_nonneg
  have h := force_nonA hf hc hH hYn hY1 hst hβ hK' hCu0 hd0 hTg hud hCu hBn hBA hBC hA2δ hrB hηa
    hδ hΛ hsmall
  have hX2 : c * Real.exp (-(H * δ)) ≤ δ ^ 2 := by
    refine le_trans ?_ hexp
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc.le
  have hL0 : 0 ≤ L0c w lam A1 := by unfold L0c; have := fm_nonneg hpos; positivity
  have h2 := nonA_alg hδ hδ1 hA1 hA2 hKT hK' hCu0 hβ hL0 hd hX2
  unfold Pcc s1c e1c
  exact h.trans h2


include hf hpos hc hH hYn hY1 hst hKT hK' hCu0 hA1 hA2 hβ hTg hud hCu hδ hδ1 hMq hd hd2 hdδ hexp in
/-- 每条步距二边的罚项力。 -/
theorem fb_A {B : Points 8} (hBn : ∀ i, ‖B i‖ = 1) (hBA : ∀ m, ⟪B m, B (m + 2)⟫ = M)
    (hBC : ∀ i j, i < j → ¬ isA i j → ⟪B i, B j⟫ ≤ M - 2 * δ)
    (hrB : ∀ i, ‖B i - Y i‖ ≤ A2 * δ) (hA2δ : A2 * δ ≤ 2)
    (hηa : ∀ m, |⟪Y m, Y (m + 2)⟫ - M| ≤ δ ^ 2)
    (hsmall : 2 * (A2 * δ) ^ 2 + 16 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * Cu) ≤ δ / 2) (m : Fin 8) :
    |pen c H M ⟪Y m, Y (m + 2)⟫ - betaF w lam| ≤ δ * Ecc w lam KT K' Cu A1 A2 := by
  have hΛ := fb_total hf hpos hc hH hYn hY1 hst hA1 hδ hδ1 hMq hd hd2 hdδ hexp
  have hP := fb_nonA hf hpos hc hH hYn hY1 hst hKT hK' hCu0 hA1 hA2 hβ hTg hud hCu hδ hδ1 hMq hd
    hd2 hdδ hexp hBn hBA hBC hrB hA2δ hηa hsmall
  have hd0 : 0 ≤ dist Y optEight := dist_nonneg
  have h := force_A hf hc hYn hY1 hst hβ hK' hCu0 hd0 hTg hud hCu hP hΛ m
  have hL0 : 0 ≤ L0c w lam A1 := by unfold L0c; have := fm_nonneg hpos; positivity
  have h2 : 8 * (Cu * (KT * dist Y optEight)) + betaF w lam * (8 * (K' * dist Y optEight)) +
      L0c w lam A1 * (K' * dist Y optEight) + δ * Pcc w lam KT K' Cu A1 A2 * (2 * Cu) ≤
      8 * (Cu * (KT * (A1 * δ))) + betaF w lam * (8 * (K' * (A1 * δ))) +
      L0c w lam A1 * (K' * (A1 * δ)) + δ * Pcc w lam KT K' Cu A1 A2 * (2 * Cu) := by
    gcongr
  have e : 8 * (Cu * (KT * (A1 * δ))) + betaF w lam * (8 * (K' * (A1 * δ))) +
      L0c w lam A1 * (K' * (A1 * δ)) + δ * Pcc w lam KT K' Cu A1 A2 * (2 * Cu) =
      δ * Ecc w lam KT K' Cu A1 A2 := by
    unfold Ecc; ring
  linarith

end fb

end Sphere.Work.M545
