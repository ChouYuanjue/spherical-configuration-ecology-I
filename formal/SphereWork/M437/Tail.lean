import SphereTasks.Part4

namespace Sphere.Proofs.M437Tail

open Sphere.Tasks
open scoped BigOperators

/-- Midpoint squaring on the part of the first quadrant used for pole edges.
The geometric hypothesis is obtained from α,β ≤ π/6 by the difference law. -/
theorem sin_midpoint_square (α β : ℝ)
    (hs : 0 ≤ Real.sin ((α + β) / 2))
    (hc : 0 ≤ Real.cos ((α - β) / 2))
    (hcap : 2 * Real.sin ((α + β) / 2) ≤ Real.cos ((α - β) / 2)) :
    (1 + Real.sin ((α + β) / 2))^2 ≤
      ((1 + Real.sin α)^2 + (1 + Real.sin β)^2) / 2 := by
  let m := (α + β) / 2
  let d := (α - β) / 2
  let s := Real.sin m
  let c := Real.cos d
  change 0 ≤ s at hs
  change 0 ≤ c at hc
  change 2 * s ≤ c at hcap
  have hc' : c ≤ 1 := Real.cos_le_one d
  have hs' : s ≤ c / 2 := by linarith
  have hh : s ^ 2 ≤ (c / 2)^2 := pow_le_pow_left₀ hs hs' 2
  have hh' : c ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hc hc' 2
  have hprod : (1 + c) * c^2 ≤ 2 := by
    simpa using mul_le_mul (show 1 + c ≤ (2:ℝ) by linarith) hh' (sq_nonneg c)
      (show 0 ≤ (2:ℝ) by norm_num)
  have htmp : c ≤ (1 + c) * (1 - c^2 / 2) := by nlinarith
  have hmul : (1 + c) * (1 - c^2 / 2) ≤ (1 + c) * (1 - 2 * s^2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hgood : 0 ≤ (1 - c) * ((1 + c) * (1 - 2 * s^2) - 2*s) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr (hcap.trans (htmp.trans hmul)))
  have ha : Real.sin α = s*c + Real.cos m * Real.sin d := by
    calc
      Real.sin α = Real.sin (m+d) := congrArg Real.sin (by dsimp [m,d]; ring)
      _ = _ := Real.sin_add m d
  have hb : Real.sin β = s*c - Real.cos m * Real.sin d := by
    calc
      Real.sin β = Real.sin (m-d) := congrArg Real.sin (by dsimp [m,d]; ring)
      _ = _ := Real.sin_sub m d
  have hm : Real.cos m ^ 2 = 1-s^2 := by nlinarith [Real.sin_sq_add_cos_sq m]
  have hd : Real.sin d ^ 2 = 1-c^2 := by nlinarith [Real.sin_sq_add_cos_sq d]
  have heq : ((1 + Real.sin α)^2 + (1 + Real.sin β)^2) / 2 - (1+s)^2 =
      (1 - c) * ((1 + c) * (1 - 2 * s^2) - 2*s) := by
    rw [ha,hb]
    calc
      _ = (1+s*c)^2 + Real.cos m ^ 2 * Real.sin d ^ 2 - (1+s)^2 := by ring
      _ = _ := by rw [hm,hd]; ring
  change (1+s)^2 ≤ _
  linarith

/-- The exact lower bound for a signed-height edge, expressed at midpoint latitude. -/
theorem signed_height_midpoint (α β t : ℝ) (ht : t ≤ 1) :
    (1-Real.sin ((α+β)/2)^2)*t - Real.sin ((α+β)/2)^2 ≤
      Real.cos α * Real.cos β * t - Real.sin α * Real.sin β := by
  let m := (α+β)/2
  let d := (α-β)/2
  have hα : α = m+d := by dsimp [m,d]; ring
  have hβ : β = m-d := by dsimp [m,d]; ring
  have hcm : Real.cos m ^ 2 = 1-Real.sin m ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq m]
  have hcd : Real.cos d ^ 2 = 1-Real.sin d ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq d]
  have cprod : Real.cos α * Real.cos β = 1-Real.sin m ^ 2-Real.sin d ^ 2 := by
    rw [hα,hβ,Real.cos_add,Real.cos_sub]
    calc
      _ = Real.cos m ^ 2*Real.cos d ^ 2-Real.sin m ^ 2*Real.sin d ^ 2 := by ring
      _ = _ := by rw [hcm,hcd]; ring
  have sprod : Real.sin α * Real.sin β = Real.sin m ^ 2-Real.sin d ^ 2 := by
    rw [hα,hβ,Real.sin_add,Real.sin_sub]
    calc
      _ = Real.sin m ^ 2*Real.cos d ^ 2-Real.cos m ^ 2*Real.sin d ^ 2 := by ring
      _ = _ := by rw [hcm,hcd]; ring
  change (1-Real.sin m ^ 2)*t - Real.sin m ^ 2 ≤ _
  have rr : Real.cos α * Real.cos β * t =
      (1-Real.sin m ^ 2-Real.sin d ^ 2) * t := by rw [cprod]
  rw [rr,sprod]
  have hp := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (Real.sin d))
  linarith only [show (1 - t) * Real.sin d ^ 2 =
    (1 - Real.sin m ^ 2 - Real.sin d ^ 2) * t -
      (Real.sin m ^ 2 - Real.sin d ^ 2) -
      ((1 - Real.sin m ^ 2) * t - Real.sin m ^ 2) by ring, hp]

/-- Once the squared midpoint is controlled, M427 lifts it to twentieth
powers without any differentiability or new analytic assumptions. -/
theorem pow20_of_mid_sq (hM427 : M427) {r u v : ℝ} (hr : 0 < r)
    (hm : r^2 ≤ (u^2 + v^2) / 2) :
    r^20 ≤ (u^20 + v^20) / 2 := by
  let z : Fin 2 → ℝ := ![u^2/r^2, v^2/r^2]
  have hr2 : 0 < r^2 := by positivity
  have hz (i : Fin 2) : 0 ≤ z i := by fin_cases i <;> dsimp [z] <;> positivity
  have hs : (2:ℝ) ≤ ∑ i : Fin 2, z i := by
    have h : 2 ≤ (u^2+v^2)/r^2 := (le_div_iff₀ hr2).2 (by linarith)
    simpa [z, Fin.sum_univ_two, add_div] using h
  have h := hM427.2.1 2 1 10 z (by decide) (by decide) hz
  norm_num [pow_one] at h
  have ht : (2:ℝ) ≤ ∑ i : Fin 2, z i^10 := by
    simp only [Fin.sum_univ_two] at hs h ⊢
    linarith
  have hu : (2:ℝ) ≤ (u^20+v^20)/r^20 := by
    simpa [z, Fin.sum_univ_two, div_pow, ← pow_mul, ← add_div] using ht
  have hh := (le_div_iff₀ (pow_pos hr 20)).1 hu
  linarith

/-- Summing M436 cancels the six oriented angle corrections. -/
theorem twenty_lower (hM436 : M436) (p : Equiv.Perm (Fin 6))
    (a x u v : Fin 6 → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 (1/2))
    (hx : ∀ i, 0 ≤ x i) (hxsum : (∑ i, x i) = 2)
    (hu : ∀ i, (3*(1+a i)/4)^20 ≤ (u i^20+u (p i)^20)/2)
    (hv : ∀ i, (3*(1-a i^2)*(1+Real.cos (Real.pi*x i))/4)^20 ≤ v i^20) :
    (12:ℝ) ≤ (∑ i, u i^20) + ∑ i, v i^20 := by
  let c := 20*Real.pi/Real.sqrt 3
  have hrow (i : Fin 6) : (2:ℝ) ≤ (u i^20+u (p i)^20)/2 + v i^20 + c*(x i-1/3) := by
    have h := hM436 (a i) (x i) (ha i) (hx i)
    change (2:ℝ) ≤ _ + _ + c*(x i-1/3) at h
    linarith [hu i,hv i]
  have h1 : (∑ i : Fin 6, (u i^20+u (p i)^20)/2) = ∑ i, u i^20 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp p (fun i => u i ^ 20)]
    ring
  have h2 : (∑ i : Fin 6, c*(x i-1/3)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hxsum]
    norm_num
  have hs : (∑ _i : Fin 6, (2:ℝ)) ≤
      (∑ i : Fin 6, ((u i^20+u (p i)^20)/2 + v i^20 + c*(x i-1/3))) :=
    Finset.sum_le_sum (fun i _ => hrow i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, add_zero] at hs
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, show (6:ℝ)*2 = 12 by norm_num] using hs

/-- Given twelve distinct actual edges with the proved normalized moment,
extend the strict order to every degree at least twenty. -/
theorem tail_of_twelve (hM427 : M427) (X : Points 8) (z : Fin 12 → ℝ)
    (hz : ∀ i, 0 ≤ z i) (h20 : (12:ℝ) ≤ ∑ i, z i^20)
    (hh : normalizedJ 20 < 12)
    (hsub : ∀ k : ℕ, (∑ i, z i^k) ≤ (3/4 : ℝ)^k * shiftSum X k)
    (k : ℕ) (hk : 20 ≤ k) : shiftSum qEight k < shiftSum X k := by
  have hb := hM427.2.1 12 20 k z (by decide) hk hz
  norm_num at hb
  have hkn : 0 ≤ (k : ℝ) / 20 := by positivity
  have hc : (12:ℝ) ≤ ∑ i, z i^k := by
    linarith [mul_nonneg hkn (sub_nonneg.mpr h20)]
  have H : normalizedJ k < (3/4:ℝ)^k * shiftSum X k :=
    ((hM427.1 hk).trans_lt hh).trans_le (hc.trans (hsub k))
  by_contra! h
  exact (not_le.mpr H) (mul_le_mul_of_nonneg_left h (by positivity))

end Sphere.Proofs.M437Tail
