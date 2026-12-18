import SphereWork.M545.Force1

/-!
# M545：步距二以外的罚项力

把驻点式投影到指向 `B`（步距二内积都等于 `M`、其余内积至多 `M - 2δ`）的切向量，
并用近似对偶方向扣除其步距二分量。于是步距二边的一阶变化至多 `O(E·dist)`，
其余内积不小于 `M - δ` 的边下降至少 `δ/2`。由切向梯度的线性界，原势项为 `O(s·dist)`，
故步距二以外的罚项力之和为 `O((s + E)·dist/δ)` 加指数小量。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

theorem sum_ite_mul (e : Fin 8 → ℝ) (j : Fin 8) :
    ∑ m, e m * (if j = m then (1 : ℝ) else 0) = e j := by
  simp

/-- 步距二边上的罚项力之和不超过总和。 -/
theorem sumA_pen_le (c H M : ℝ) (hc : 0 < c) (Y : Points 8) :
    ∑ m, pen c H M ⟪Y m, Y (m + 2)⟫ ≤
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ := by
  rw [sum_lt_split, sum_A_eq _ (fun i j => pen_symm c H M Y i j)]
  have := sum_nonA_nonneg (F := fun i j => pen c H M ⟪Y i, Y j⟫)
    (fun i j => (pen_pos hc _).le)
  linarith

theorem sum_split_pen (c H M : ℝ) (Y v : Points 8) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ * edgeD Y v i j =
      ∑ m, pen c H M ⟪Y m, Y (m + 2)⟫ * edgeD Y v m (m + 2) +
        ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
          pen c H M ⟪Y i, Y j⟫ * edgeD Y v i j := by
  rw [sum_lt_split, sum_A_eq _ (fun i j => by rw [pen_symm c H M Y i j, edgeD_symm])]

section forces
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {cf : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = cf + ∑ j, w j * expPot (lam j) t)
  {c H M δ : ℝ} (hc : 0 < c) (hH : 0 < H)
  {Y : Points 8} (hYn : ∀ i, ‖Y i‖ = 1) (hY1 : ∀ i j, i < j → ⟪Y i, Y j⟫ < 1)
  (hst : ∀ v, Tangent Y v → firstVar f Y v +
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ * edgeD Y v i j = 0)
  {β K K' Cu d : ℝ} (hβ : 0 ≤ β) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hCu0 : 0 ≤ Cu) (hd : 0 ≤ d)
  (hTg : ∀ i, ‖Tg w lam β Y i‖ ≤ K * d)
  (hud : ∀ m j, |edgeD Y (ud m Y) j (j + 2) - (if j = m then 1 else 0)| ≤ K' * d)
  (hCu : ∀ m, ‖ud m Y‖ ≤ Cu)

include hf hY1 in
theorem firstVar_split (v : Points 8) (hv : Tangent Y v) :
    firstVar f Y v = ∑ i, ⟪v i, Tg w lam β Y i⟫ - β * ∑ m, edgeD Y v m (m + 2) := by
  have := dL_eq hf β hY1 v hv
  linarith

include hTg in
theorem Tg_pair_bound {v : Points 8} {s : ℝ} (hv : ∀ i, ‖v i‖ ≤ s) :
    |∑ i, ⟪v i, Tg w lam β Y i⟫| ≤ 8 * (s * (K * d)) := by
  have h8 : ∑ _i : Fin 8, s * (K * d) = 8 * (s * (K * d)) := by simp
  rw [← h8]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul (hv i) (hTg i) (norm_nonneg _) ((norm_nonneg _).trans (hv i))

theorem ud_pt_le (hCu : ∀ m, ‖ud m Y‖ ≤ Cu) (m i : Fin 8) : ‖ud m Y i‖ ≤ Cu :=
  (norm_le_pi_norm (ud m Y) i).trans (hCu m)

include hf hc hH hYn hY1 hst hβ hK' hCu0 hd hTg hud hCu in
/-- 步距二以外的罚项力之和。 -/
theorem force_nonA {B : Points 8} (hBn : ∀ i, ‖B i‖ = 1) (hBA : ∀ m, ⟪B m, B (m + 2)⟫ = M)
    (hBC : ∀ i j, i < j → ¬ isA i j → ⟪B i, B j⟫ ≤ M - 2 * δ) {rB ηa Λ : ℝ} (hrB2 : rB ≤ 2)
    (hrB : ∀ i, ‖B i - Y i‖ ≤ rB) (hηa : ∀ m, |⟪Y m, Y (m + 2)⟫ - M| ≤ ηa) (hδ : 0 < δ)
    (hΛ : ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pen c H M ⟪Y i, Y j⟫ ≤ Λ)
    (hsmall : 2 * rB ^ 2 + 16 * ((ηa + 2 * rB ^ 2) * Cu) ≤ δ / 2) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j), pen c H M ⟪Y i, Y j⟫ ≤
      2 / δ * (8 * ((2 * rB + 8 * ((ηa + 2 * rB ^ 2) * Cu)) * (K * d)) +
        β * (8 * (8 * ((ηa + 2 * rB ^ 2) * (K' * d)))) +
        Λ * (8 * ((ηa + 2 * rB ^ 2) * (K' * d))) +
        20 * ((δ / 2 + 2 * (2 * rB + 8 * ((ηa + 2 * rB ^ 2) * Cu))) *
          (c * Real.exp (-(H * δ))))) := by
  set E := ηa + 2 * rB ^ 2 with hE
  set s := 2 * rB + 8 * (E * Cu) with hsdef
  have hrB0 : 0 ≤ rB := (norm_nonneg _).trans (hrB 0)
  have hηa0 : 0 ≤ ηa := (abs_nonneg _).trans (hηa 0)
  have hE0 : 0 ≤ E := by positivity
  -- 步距二方向的系数
  set e : Fin 8 → ℝ := fun m => edgeD Y (pdir Y B) m (m + 2) with hedef
  have he : ∀ m, |e m| ≤ E := by
    intro m
    have h1 := pdir_edgeD_bound hYn hrB m (m + 2)
    rw [hBA m] at h1
    have h2 := hηa m
    calc |e m| = |(edgeD Y (pdir Y B) m (m + 2) - (M - ⟪Y m, Y (m + 2)⟫)) +
          (M - ⟪Y m, Y (m + 2)⟫)| := by rw [hedef]; ring_nf
      _ ≤ |edgeD Y (pdir Y B) m (m + 2) - (M - ⟪Y m, Y (m + 2)⟫)| +
          |M - ⟪Y m, Y (m + 2)⟫| := abs_add_le _ _
      _ ≤ 2 * rB ^ 2 + ηa := by rw [abs_sub_comm M]; exact add_le_add h1 h2
      _ = E := by rw [hE]; ring
  set u : Points 8 := pdir Y B - ∑ m, e m • ud m Y with hudef
  have htan : Tangent Y u :=
    tangent_sub (pdir_tangent hYn hBn) (tangent_sum e _ fun m => ud_tangent hYn m)
  -- 范数
  have hun : ∀ i, ‖u i‖ ≤ s := by
    intro i
    have h1 := pdir_norm_le hYn hrB2 hrB i
    have h2 : ‖∑ m, e m • ud m Y i‖ ≤ 8 * (E * Cu) := by
      have h8 : ∑ _m : Fin 8, E * Cu = 8 * (E * Cu) := by simp
      rw [← h8]
      refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (he m) (ud_pt_le hCu m i) (norm_nonneg _) hE0
    have : u i = pdir Y B i - ∑ m, e m • ud m Y i := by
      rw [hudef]; simp [Finset.sum_apply]
    rw [this]
    calc ‖pdir Y B i - ∑ m, e m • ud m Y i‖ ≤ ‖pdir Y B i‖ + ‖∑ m, e m • ud m Y i‖ :=
          norm_sub_le _ _
      _ ≤ 2 * rB + 8 * (E * Cu) := add_le_add h1 h2
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hun 0)
  have hedge_u : ∀ i j, edgeD Y u i j =
      edgeD Y (pdir Y B) i j - ∑ m, e m * edgeD Y (ud m Y) i j := by
    intro i j; rw [hudef, edgeD_sub, edgeD_sum]
  -- 步距二边
  have hA : ∀ j, |edgeD Y u j (j + 2)| ≤ 8 * (E * (K' * d)) := by
    intro j
    rw [hedge_u]
    have e1 : edgeD Y (pdir Y B) j (j + 2) - ∑ m, e m * edgeD Y (ud m Y) j (j + 2) =
        -∑ m, e m * (edgeD Y (ud m Y) j (j + 2) - (if j = m then 1 else 0)) := by
      have := sum_ite_mul e j
      simp only [mul_sub, sum_sub_distrib]
      rw [this]
      ring
    rw [e1, abs_neg]
    have h8 : ∑ _m : Fin 8, E * (K' * d) = 8 * (E * (K' * d)) := by simp
    rw [← h8]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (he m) (hud m j) (abs_nonneg _) hE0
  -- 其余近边
  have hcorr : ∀ i j, |∑ m, e m * edgeD Y (ud m Y) i j| ≤ 16 * (E * Cu) := by
    intro i j
    have h8 : ∑ _m : Fin 8, E * (2 * Cu) = 16 * (E * Cu) := by simp; ring
    rw [← h8]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (he m) (edgeD_bound hYn (ud_pt_le hCu m) i j) (abs_nonneg _) hE0
  set P1 := c * Real.exp (-(H * δ)) with hP1
  have hP1n : 0 ≤ P1 := by positivity
  have hC : ∀ i j, i < j → ¬ isA i j → pen c H M ⟪Y i, Y j⟫ * edgeD Y u i j ≤
      -(δ / 2) * pen c H M ⟪Y i, Y j⟫ + (δ / 2 + 2 * s) * P1 := by
    intro i j hij hnA
    have hp := pen_pos (H := H) (M := M) hc ⟪Y i, Y j⟫
    by_cases hnear : M - δ ≤ ⟪Y i, Y j⟫
    · have hb := pdir_edgeD_bound hYn hrB i j
      have hBij := hBC i j hij hnA
      have hc2 := hcorr i j
      have : edgeD Y u i j ≤ -(δ / 2) := by
        rw [hedge_u]
        rw [abs_le] at hb hc2
        linarith [hb.2, hc2.1]
      have h1 : pen c H M ⟪Y i, Y j⟫ * edgeD Y u i j ≤ pen c H M ⟪Y i, Y j⟫ * (-(δ / 2)) :=
        mul_le_mul_of_nonneg_left this hp.le
      have h2 : 0 ≤ (δ / 2 + 2 * s) * P1 := by positivity
      linarith
    · have hle := pen_le (t := ⟪Y i, Y j⟫) (M := M) hc hH (δ := δ) (by linarith)
      have he2 := edgeD_bound hYn hun i j
      have h1 : edgeD Y u i j ≤ 2 * s := by rw [abs_le] at he2; linarith [he2.2]
      have h2 : pen c H M ⟪Y i, Y j⟫ * (edgeD Y u i j + δ / 2) ≤
          pen c H M ⟪Y i, Y j⟫ * (2 * s + δ / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hp.le
      have h3 : pen c H M ⟪Y i, Y j⟫ * (2 * s + δ / 2) ≤ P1 * (2 * s + δ / 2) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      nlinarith
  -- 求和
  have hsA : ∑ m, pen c H M ⟪Y m, Y (m + 2)⟫ * edgeD Y u m (m + 2) ≤
      Λ * (8 * (E * (K' * d))) := by
    have h1 : ∑ m, pen c H M ⟪Y m, Y (m + 2)⟫ * edgeD Y u m (m + 2) ≤
        ∑ m, pen c H M ⟪Y m, Y (m + 2)⟫ * (8 * (E * (K' * d))) := by
      refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (pen_pos hc _).le
      exact (le_abs_self _).trans (hA m)
    rw [← sum_mul] at h1
    have h2 := (sumA_pen_le c H M hc Y).trans hΛ
    have h3 : 0 ≤ 8 * (E * (K' * d)) := by positivity
    nlinarith
  have hsC := sum_nonA_le hC
  rw [show (∑ i : Fin 8, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
      (-(δ / 2) * pen c H M ⟪Y i, Y j⟫ + (δ / 2 + 2 * s) * P1)) =
      -(δ / 2) * ∑ i : Fin 8, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
        pen c H M ⟪Y i, Y j⟫ + 20 * ((δ / 2 + 2 * s) * P1) by
    rw [← sum_nonA_const, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]] at hsC
  have hst' := hst u htan
  rw [sum_split_pen] at hst'
  have hfv := firstVar_split hf hY1 (β := β) u htan
  have hT := Tg_pair_bound hTg hun
  have hAs : |∑ m, edgeD Y u m (m + 2)| ≤ 8 * (8 * (E * (K' * d))) := by
    have h8 : ∑ _m : Fin 8, 8 * (E * (K' * d)) = 8 * (8 * (E * (K' * d))) := by simp
    rw [← h8]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => hA m)
  have hfv2 : firstVar f Y u ≤ 8 * (s * (K * d)) + β * (8 * (8 * (E * (K' * d)))) := by
    rw [hfv]
    rw [abs_le] at hT hAs
    nlinarith [hT.2, hAs.1]
  set P := ∑ i : Fin 8, ∑ j ∈ univ.filter (fun j => i < j ∧ ¬ isA i j),
    pen c H M ⟪Y i, Y j⟫ with hPdef
  set X := 8 * (s * (K * d)) + β * (8 * (8 * (E * (K' * d)))) +
    Λ * (8 * (E * (K' * d))) + 20 * ((δ / 2 + 2 * s) * P1) with hX
  have key : δ / 2 * P ≤ X := by linarith
  calc P = 2 / δ * (δ / 2 * P) := by field_simp
    _ ≤ 2 / δ * X := mul_le_mul_of_nonneg_left key (by positivity)

end forces

end Sphere.Work.M545
