/- Adapted from SphereWork/M537/Conv.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.PsiUnif

/-!
# M537：一维凸性估计

若在区间上 `g'' ≥ -L`，则 `g + L x²/2` 是凸函数。由此得到三个估计：
二阶导数不小于 `m` 时中点值不超过两端平均减 `m r²/2`；
区间内的值不超过端点插值加 `L t(1-t)/2`；
起点导数为零时，从右端点向起点回退 `s` 的增量不超过 `L s`。
-/

noncomputable section
open Set

namespace Sphere.Proofs.M549Work

section conv
variable {g g' g'' : ℝ → ℝ} {a b L : ℝ}

theorem hasDerivAt_half_sq (L x : ℝ) : HasDerivAt (fun x => L / 2 * x ^ 2) (L * x) x := by
  have := (hasDerivAt_pow 2 x).const_mul (L / 2)
  convert this using 1
  push_cast
  ring

theorem hasDerivAt_lin (L x : ℝ) : HasDerivAt (fun x => L * x) L x := by
  simpa using (hasDerivAt_id x).const_mul L

/-- `g'' ≥ -L` 时 `g + L x²/2` 凸。 -/
theorem convex_shift (h1 : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (h2 : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x) (hL : ∀ x ∈ Icc a b, -L ≤ g'' x) :
    ConvexOn ℝ (Icc a b) (fun x => g x + L / 2 * x ^ 2) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) (f' := fun x => g' x + L * x)
    (f'' := fun x => g'' x + L)
  · intro x hx
    exact ((h1 x hx).add (hasDerivAt_half_sq L x)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact ((h1 x (Ioo_subset_Icc_self hx)).add (hasDerivAt_half_sq L x)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact ((h2 x (Ioo_subset_Icc_self hx)).add (hasDerivAt_lin L x)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have := hL x (Ioo_subset_Icc_self hx)
    show 0 ≤ g'' x + L
    linarith

/-- 中点估计。 -/
theorem mid_bound {m r : ℝ} (hr : 0 ≤ r) (h1 : ∀ x ∈ Icc (-r) r, HasDerivAt g (g' x) x)
    (h2 : ∀ x ∈ Icc (-r) r, HasDerivAt g' (g'' x) x) (hm : ∀ x ∈ Icc (-r) r, m ≤ g'' x) :
    g 0 ≤ (g (-r) + g r) / 2 - m * r ^ 2 / 2 := by
  have hc := convex_shift (L := -m) h1 h2 (fun x hx => by have := hm x hx; linarith)
  have hm1 : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hm2 : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have key := hc.2 hm1 hm2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : (1 / 2 : ℝ) • -r + (1 / 2 : ℝ) • r = 0 := by simp only [smul_eq_mul]; ring
  rw [e] at key
  simp only [smul_eq_mul] at key
  nlinarith [key]

/-- 端点插值估计。 -/
theorem interp_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' x) x) (hL : ∀ x ∈ Icc (0 : ℝ) 1, -L ≤ g'' x) :
    g t ≤ (1 - t) * g 0 + t * g 1 + L / 2 * (t * (1 - t)) := by
  have hc := convex_shift h1 h2 hL
  have key := hc.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1) (by linarith [ht.2] : 0 ≤ 1 - t) ht.1
    (by ring)
  have e : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp only [smul_eq_mul]; ring
  rw [e] at key
  simp only [smul_eq_mul] at key
  nlinarith [key]

/-- 零导数起点的回退估计。 -/
theorem back_bound {s : ℝ} (hL0 : 0 ≤ L) (hs : s ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' x) x) (hL : ∀ x ∈ Icc (0 : ℝ) 1, -L ≤ g'' x)
    (h0 : g' 0 = 0) : g (1 - s) ≤ g 1 + L * s := by
  have m1 : MonotoneOn (fun x => g' x + L * x) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (f' := fun x => g'' x + L)
    · intro x hx
      exact ((h2 x hx).add (hasDerivAt_lin L x)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((h2 x (Ioo_subset_Icc_self hx)).add (hasDerivAt_lin L x)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have := hL x (Ioo_subset_Icc_self hx)
      show 0 ≤ g'' x + L
      linarith
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g' x + L := by
    intro x hx
    have := m1 ⟨le_rfl, zero_le_one⟩ hx hx.1
    simp only [h0, mul_zero, zero_add] at this
    nlinarith [hx.2]
  have m2 : MonotoneOn (fun x => g x + L * x) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (f' := fun x => g' x + L)
    · intro x hx
      exact ((h1 x hx).add (hasDerivAt_lin L x)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((h1 x (Ioo_subset_Icc_self hx)).add (hasDerivAt_lin L x)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hd x (Ioo_subset_Icc_self hx)
  have := m2 (⟨by linarith [hs.2], by linarith [hs.1]⟩ : 1 - s ∈ Icc (0 : ℝ) 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1) (by linarith [hs.1])
  simp only at this
  linarith

end conv

end Sphere.Proofs.M549Work
