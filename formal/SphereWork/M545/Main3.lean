import SphereWork.M545.Main2

/-!
# M545：驻点构型的半转对称

沿弧在 `Z` 处求能量导数（驻点式给出零）：光滑部分由中值定理与强制性给出
`c₀∑θ_i² - K·LA - C_LΘ³`，步距二边由指数单调性给出 `(Hβ/8)∑Δ_k² - 64ε_AΘ²`，
其余边至少 `-8PΘ²`。当 `K ≤ Hβ/4` 时 `LA` 中的 `Δ_k²` 被吸收，得
`0 ≥ Θ²(c₀ - 64K(2r)⁴ - C_L(2r) - 64ε_A - 8P)`，故在小参数下 `Θ = 0`，即 `Z_i = τ Z_{i+4}`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

/-- 二阶导数变化的常数。 -/
def CL {k : ℕ} (w lam : Fin k → ℝ) (β : ℝ) : ℝ :=
  28 * (8 * F3 w lam + 24 * F2 w lam + 8 * Fm w lam) + 64 * β

section main
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {cf : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = cf + ∑ j, w j * expPot (lam j) t)
  (hpos : ∀ j, 0 < w j ∧ 0 < lam j)

include hf hpos in
/-- 驻点构型的半转对称。 -/
theorem sym_of_stationary {K c0 ρc : ℝ} (hK : 0 ≤ K) (hc0 : 0 < c0)
    (hcoerc : ∀ m : Points 8, dist m optEight < ρc → (∀ i, ‖m i‖ = 1) →
      (∀ i, m (i + 4) = tau (m i)) → ∀ v : Points 8, Tangent m v →
      (∀ i, v (i + 4) = -tau (v i)) → v 0 = 0 →
      c0 * ∑ i, ‖v i‖ ^ 2 ≤ Qf w lam (betaF w lam) m v + K * LA m v)
    {c H M : ℝ} (hc : 0 < c) (hH : 0 < H)
    {Z : Points 8} (hZ : ∀ i, ‖Z i‖ = 1) (hZ1 : ∀ i j, i < j → ⟪Z i, Z j⟫ < 1)
    (h04 : Z 4 = tau (Z 0))
    (hst : ∀ v, Tangent Z v → firstVar f Z v +
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Z i, Z j⟫ * edgeD Z v i j = 0)
    {εA P r : ℝ} (hβ : 0 ≤ betaF w lam)
    (hA : ∀ m, |pen c H M ⟪Z m, Z (m + 2)⟫ - betaF w lam| ≤ εA) (hεA : εA ≤ betaF w lam / 2)
    (hP : ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j), pen c H M ⟪Z i, Z j⟫ ≤ P)
    (hHK : K ≤ H * betaF w lam / 4)
    (hdd : ∀ i, ‖dd Z i‖ ≤ r) (hr : r ≤ 1 / 4) (hmc : dist (mm Z) optEight < ρc)
    (hsmall : 64 * K * (2 * r) ^ 4 + CL w lam (betaF w lam) * (2 * r) + 64 * εA + 8 * P < c0) :
    ∀ i, Z i = tau (Z (i + 4)) := by
  set β := betaF w lam with hβdef
  have hr1 : r < 1 := by linarith
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hdd 0)
  have hθr : ∀ i, th Z i ≤ 2 * r := fun i => (th_le hZ i).trans (by linarith [hdd i])
  set Θ := univ.sup' univ_nonempty (th Z) with hΘdef
  have hΘ : ∀ i, th Z i ≤ Θ := fun i => le_sup' (th Z) (mem_univ i)
  obtain ⟨i0, -, hi0⟩ := exists_mem_eq_sup' univ_nonempty (th Z)
  have hΘ0 : 0 ≤ Θ := (th_nonneg 0).trans (hΘ 0)
  have hΘr : Θ ≤ 2 * r := by rw [← hΘdef] at hi0; rw [hi0]; exact hθr i0
  have hΘ1 : Θ ≤ 1 := by linarith
  have hεA0 : 0 ≤ εA := (abs_nonneg _).trans (hA 0)
  have hP0 : 0 ≤ P := (sum_nonA_nonneg fun i j => (pen_pos hc ⟪Z i, Z j⟫).le).trans hP
  -- 驻点式
  set v := fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1 with hvdef
  have htan := arcv_tangent hZ hdd hr1
  have hs := hst v htan
  rw [sum_split_pen] at hs
  have hL1 := L1_one_eq hf hZ hZ1 β (w := w) (lam := lam)
  have hge := L1_one_ge hpos hβ (fun i => mm_unit hZ hdd hr1 i) (fun i => nn_norm_le i)
    (fun i => mm_nn_inner hZ i) (fun i => th_abs hΘ i) (w := w) (lam := lam) (β := β)
  rw [L1_zero_eq, L2_zero_eq] at hge
  -- 强制性
  set wv : Points 8 := fun i => th Z i • nn Z i with hwv
  have hwodd : ∀ i, wv (i + 4) = -tau (wv i) := fun i => by
    simp only [hwv]; rw [th_four, nn_four, smul_neg, tau_smul]
  have hwtan : Tangent (mm Z) wv := fun i => by
    simp only [hwv]; rw [real_inner_smul_right, mm_nn_inner hZ i, mul_zero]
  have hw0 : wv 0 = 0 := by
    simp only [hwv]; unfold nn; rw [dd_zero_of h04, smul_zero, smul_zero]
  have hco := hcoerc (mm Z) hmc (fun i => mm_unit hZ hdd hr1 i) (mm_four Z) wv hwtan hwodd hw0
  have hwn : ∑ i, ‖wv i‖ ^ 2 = ∑ i, th Z i ^ 2 := sum_congr rfl fun i _ => w_norm_sq i
  have hΘsq : Θ ^ 2 ≤ ∑ i, th Z i ^ 2 := by
    rw [← hΘdef] at hi0; rw [hi0]
    exact single_le_sum (f := fun i => th Z i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i0)
  have hLA := LA_le hZ hdd hr1 hΘ hΘ1
  -- 罚项部分
  have hApart := A_part hZ hdd hr1 hΘ hc hH hA hεA
  have hNpart := nonA_part hZ hdd hr1 hΘ hc hH hP
  -- 组合
  set D := ∑ k, (⟪Z k, Z (k + 2)⟫ - ⟪Z (k + 4), Z (k + 4 + 2)⟫) ^ 2 with hD
  have hD0 : 0 ≤ D := sum_nonneg fun k _ => sq_nonneg _
  have hsplit : ∑ m, pen c H M ⟪Z m, Z (m + 2)⟫ * edgeD Z v m (m + 2) =
      ∑ m, (pen c H M ⟪Z m, Z (m + 2)⟫ - β) * edgeD Z v m (m + 2) +
        β * ∑ m, edgeD Z v m (m + 2) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun m _ => by ring
  rw [hsplit] at hs
  have key : c0 * Θ ^ 2 ≤ 64 * K * Θ ^ 6 + CL w lam β * Θ ^ 3 + (64 * εA + 8 * P) * Θ ^ 2 := by
    have e1 : c0 * Θ ^ 2 ≤ c0 * ∑ i, ‖wv i‖ ^ 2 := by
      rw [hwn]; exact mul_le_mul_of_nonneg_left hΘsq hc0.le
    have e2 : K * LA (mm Z) wv ≤ K * ((1 / 2) * D + 64 * Θ ^ 6) :=
      mul_le_mul_of_nonneg_left hLA hK
    have e3 : K * ((1 / 2) * D) ≤ H * β / 8 * D := by
      have h1 : K / 2 ≤ H * β / 8 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hD0
      linarith
    have e4 : K * ((1 / 2) * D + 64 * Θ ^ 6) = K * ((1 / 2) * D) + 64 * K * Θ ^ 6 := by ring
    have e5 : (64 * εA + 8 * P) * Θ ^ 2 = 64 * εA * Θ ^ 2 + 8 * P * Θ ^ 2 := by ring
    have hCLe : CL w lam β * Θ ^ 3 =
        (28 * (8 * F3 w lam + 24 * F2 w lam + 8 * Fm w lam) + 64 * β) * Θ ^ 3 := rfl
    rw [hCLe, e5]
    linarith only [hs, hL1, hge, hco, e1, e2, e3, e4, hApart, hNpart]
  -- 结论
  have hΘz : Θ = 0 := by
    by_contra hne
    have hpos' : 0 < Θ := lt_of_le_of_ne hΘ0 (Ne.symm hne)
    have h6 : Θ ^ 6 ≤ Θ ^ 2 * (2 * r) ^ 4 := by
      have h4 : Θ ^ 4 ≤ (2 * r) ^ 4 := pow_le_pow_left₀ hΘ0 hΘr 4
      have := mul_le_mul_of_nonneg_left h4 (sq_nonneg Θ)
      have e : Θ ^ 6 = Θ ^ 2 * Θ ^ 4 := by ring
      linarith
    have h3 : Θ ^ 3 ≤ Θ ^ 2 * (2 * r) := by
      have := mul_le_mul_of_nonneg_left hΘr (sq_nonneg Θ)
      have e : Θ ^ 3 = Θ ^ 2 * Θ := by ring
      linarith
    have hCL : 0 ≤ CL w lam β := by
      unfold CL
      have a1 := (fddd_bound w lam hpos (le_refl (1 : ℝ))).1.trans
        (fddd_bound w lam hpos (le_refl (1 : ℝ))).2
      have a2 := (fdd_bound w lam hpos (le_refl (1 : ℝ))).1.trans
        (fdd_bound w lam hpos (le_refl (1 : ℝ))).2
      have a3 := (fd_bound w lam hpos (le_refl (1 : ℝ))).1.trans
        (fd_bound w lam hpos (le_refl (1 : ℝ))).2
      positivity
    have h6' := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 64 * K)
    have h3' := mul_le_mul_of_nonneg_left h3 hCL
    have hb : c0 * Θ ^ 2 ≤ (64 * K * (2 * r) ^ 4 + CL w lam β * (2 * r) + 64 * εA + 8 * P) *
        Θ ^ 2 := by
      have e : (64 * K * (2 * r) ^ 4 + CL w lam β * (2 * r) + 64 * εA + 8 * P) * Θ ^ 2 =
          64 * K * (Θ ^ 2 * (2 * r) ^ 4) + CL w lam β * (Θ ^ 2 * (2 * r)) +
            (64 * εA + 8 * P) * Θ ^ 2 := by ring
      have e' : 64 * K * Θ ^ 6 = 64 * K * Θ ^ 6 := rfl
      rw [e]
      linarith only [key, h6', h3']
    have hΘ2 : 0 < Θ ^ 2 := by positivity
    have := lt_of_le_of_lt hb (mul_lt_mul_of_pos_right hsmall hΘ2)
    linarith
  intro i
  have hti : th Z i = 0 := le_antisymm (hΘz ▸ hΘ i) (th_nonneg i)
  have hd : dd Z i = 0 := by
    have := sin_th hZ i
    rw [hti, Real.sin_zero] at this
    exact norm_eq_zero.mp this.symm
  have e := pp_add_dd (Z := Z) i
  have e' := pp_sub_dd (Z := Z) i
  rw [hd, add_zero] at e
  rw [hd, sub_zero] at e'
  rw [← e, e']
  rfl

end main

end Sphere.Work.M545
