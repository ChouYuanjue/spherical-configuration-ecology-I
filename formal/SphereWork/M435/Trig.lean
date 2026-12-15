import SphereWork.M435.Core
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

namespace Sphere.Work.M435

open Sphere.Tasks

def PI_L : ℕ := 110534941879297
def PI_H : ℕ := 110534977063670

lemma inNIV_PI : InNIV (PI_L, PI_H) Real.pi := by
  have h1 : (PI_L : ℝ) ≤ (S_nat : ℝ) * (3.141592 : ℝ) := by unfold PI_L S_nat; norm_num
  have h2 : (S_nat : ℝ) * (3.141593 : ℝ) ≤ (PI_H : ℝ) := by unfold PI_H S_nat; norm_num
  have hlt := Real.pi_gt_d6
  have hgt := Real.pi_lt_d6
  constructor
  · exact h1.trans (mul_le_mul_of_nonneg_left hlt.le S_posR.le)
  · exact (mul_le_mul_of_nonneg_left hgt.le S_posR.le).trans h2

noncomputable def polyCos (k : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * t ^ (2 * i) / (Nat.factorial (2 * i) : ℝ)

noncomputable def polySin (k : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * t ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ)

private lemma nonneg_of_deriv {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hnn : ∀ x ≥ 0, 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ f t := by
  have hcont : ContinuousOn f (Set.Ici 0) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ici 0) := fun x hx => (hf x hx).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv f x := fun x hx => by
    rw [(hf x (interior_subset hx)).deriv]; exact hnn x (interior_subset hx)
  exact h0.trans ((monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont (hdiff.mono interior_subset) hderiv) (by simp) ht ht)

private lemma hasDerivAt_polySin (k : ℕ) (t : ℝ) :
    HasDerivAt (polySin k) (polyCos k t) t := by
  unfold polySin polyCos
  have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.range k) =>
    (((hasDerivAt_pow (2 * i + 1) t).const_mul ((-1 : ℝ) ^ i)).div_const (Nat.factorial (2 * i + 1) : ℝ))
  refine h.congr_deriv ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.factorial_succ (2 * i)]
  have hf : (Nat.factorial (2 * i) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (2 * i)).ne'
  push_cast; field_simp [hf]

private lemma hasDerivAt_polyCos_succ (k : ℕ) (t : ℝ) :
    HasDerivAt (polyCos (k + 1)) (-polySin k t) t := by
  have heq : polyCos (k + 1) = fun x => 1 +
      ∑ i ∈ Finset.range k, (-1 : ℝ) ^ (i + 1) * x ^ (2 * (i + 1)) / (Nat.factorial (2 * (i + 1)) : ℝ) := by
    ext x; unfold polyCos; rw [Finset.sum_range_succ']; simp [add_comm]
  rw [heq]
  have h := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.range k) =>
    (((hasDerivAt_pow (2 * (i + 1)) t).const_mul ((-1 : ℝ) ^ (i + 1))).div_const
      (Nat.factorial (2 * (i + 1)) : ℝ))).const_add 1
  refine h.congr_deriv ?_
  unfold polySin
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfac : Nat.factorial (2 * (i + 1)) = (2 * i + 2) * Nat.factorial (2 * i + 1) := by
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, Nat.factorial_succ]
  rw [hfac]
  have hf : (Nat.factorial (2 * i + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (2 * i + 1)).ne'
  have hsub : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
  push_cast; field_simp [hf]; rw [hsub, pow_succ, pow_succ]; ring

private lemma alt_taylor : ∀ (k : ℕ), 1 ≤ k →
    if Even k then (∀ t ≥ 0, polyCos k t ≤ Real.cos t ∧ polySin k t ≤ Real.sin t)
    else (∀ t ≥ 0, Real.cos t ≤ polyCos k t ∧ Real.sin t ≤ polySin k t)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    have h1 : ¬Even 1 := by decide
    simp only [h1, ↓reduceIte]
    intro t ht
    exact ⟨by unfold polyCos; simp [Real.cos_le_one t], by
      unfold polySin; simp
      have hs := nonneg_of_deriv (by simp)
        (fun x _ => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x))
        (fun x _ => sub_nonneg.mpr (Real.cos_le_one x)) ht
      exact sub_nonneg.mp (by simpa only [Pi.sub_apply, id_eq] using hs)⟩
  | k + 2, _ => by
    have ih := alt_taylor (k + 1) (by omega)
    by_cases he : Even (k + 1)
    · simp only [he, ↓reduceIte] at ih
      simp only [Nat.even_add_one, he, not_true_eq_false, ↓reduceIte]
      have hcos_all : ∀ x ≥ 0, Real.cos x ≤ polyCos (k + 2) x := fun t ht => by
        have h0 : 0 ≤ polyCos (k + 2) 0 - Real.cos 0 := by
          unfold polyCos; rw [Finset.sum_range_succ']; simp
        have hsub := nonneg_of_deriv h0
          (fun x _ => (hasDerivAt_polyCos_succ (k + 1) x).sub (Real.hasDerivAt_cos x))
          (fun x hx => by have := (ih x hx).2; linarith) ht
        exact sub_nonneg.mp (by simpa only [Pi.sub_apply] using hsub)
      intro t ht
      refine ⟨hcos_all t ht, ?_⟩
      have h0 : 0 ≤ polySin (k + 2) 0 - Real.sin 0 := by unfold polySin; simp
      have hsub := nonneg_of_deriv h0
        (fun x _ => (hasDerivAt_polySin (k + 2) x).sub (Real.hasDerivAt_sin x))
        (fun x hx => sub_nonneg.mpr (hcos_all x hx)) ht
      exact sub_nonneg.mp (by simpa only [Pi.sub_apply] using hsub)
    · simp only [he, ↓reduceIte] at ih
      simp only [Nat.even_add_one, he, not_false_eq_true, ↓reduceIte]
      have hcos_all : ∀ x ≥ 0, polyCos (k + 2) x ≤ Real.cos x := fun t ht => by
        have h0 : 0 ≤ Real.cos 0 - polyCos (k + 2) 0 := by
          unfold polyCos; rw [Finset.sum_range_succ']; simp
        have hsub := nonneg_of_deriv h0
          (fun x _ => (Real.hasDerivAt_cos x).sub (hasDerivAt_polyCos_succ (k + 1) x))
          (fun x hx => by have := (ih x hx).2; linarith) ht
        exact sub_nonneg.mp (by simpa only [Pi.sub_apply] using hsub)
      intro t ht
      refine ⟨hcos_all t ht, ?_⟩
      have h0 : 0 ≤ Real.sin 0 - polySin (k + 2) 0 := by unfold polySin; simp
      have hsub := nonneg_of_deriv h0
        (fun x _ => (Real.hasDerivAt_sin x).sub (hasDerivAt_polySin (k + 2) x))
        (fun x hx => sub_nonneg.mpr (hcos_all x hx)) ht
      exact sub_nonneg.mp (by simpa only [Pi.sub_apply] using hsub)

lemma polyCos_10_le {t : ℝ} (ht : 0 ≤ t) : polyCos 10 t ≤ Real.cos t := by
  have h := alt_taylor 10 (by omega)
  have h10 : Even 10 := by decide
  simp only [h10, ↓reduceIte] at h
  exact (h t ht).1

lemma le_polyCos_11 {t : ℝ} (ht : 0 ≤ t) : Real.cos t ≤ polyCos 11 t := by
  have h := alt_taylor 11 (by omega)
  have h11 : ¬Even 11 := by decide
  simp only [h11, ↓reduceIte] at h
  exact (h t ht).1

def nextCosTerm (y t : NIV) (den : ℕ) : NIV := nDiv (nMul t y) den

private lemma inNIV_nextCosTerm {y t : NIV} {u v : ℝ} {den : ℕ} (hd : 0 < den)
    (hy : InNIV y u) (ht : InNIV t v) :
    InNIV (nextCosTerm y t den) (v * u / den) :=
  inNIV_nDiv hd (inNIV_nMul ht hy)

def cosPairs (y : NIV) : NIV :=
  let t2 := nextCosTerm y (S_nat, S_nat) 2
  let t4 := nextCosTerm y t2 12
  let t6 := nextCosTerm y t4 30
  let t8 := nextCosTerm y t6 56
  let t10 := nextCosTerm y t8 90
  let t12 := nextCosTerm y t10 132
  let t14 := nextCosTerm y t12 182
  let t16 := nextCosTerm y t14 240
  let t18 := nextCosTerm y t16 306
  let t20 := nextCosTerm y t18 380
  let pos9_1 := S_nat + t4.1 + t8.1 + t12.1 + t16.1
  let pos9_2 := S_nat + t4.2 + t8.2 + t12.2 + t16.2
  let neg9_1 := t2.1 + t6.1 + t10.1 + t14.1 + t18.1
  let neg9_2 := t2.2 + t6.2 + t10.2 + t14.2 + t18.2
  (pos9_1 - neg9_2, min S_nat (pos9_2 + t20.2 - neg9_1))

def cosPtIV (z : ℕ) : NIV :=
  let th : NIV := (ndn (z * PI_L) D_nat, nup (z * PI_H) D_nat)
  cosPairs (nMul th th)

def cosBox (xl xh : ℕ) : IV :=
  if xh ≤ D_nat / 2 then ((cosPtIV xh).1, (cosPtIV xl).2)
  else if D_nat / 2 ≤ xl then (-((cosPtIV (D_nat - xh)).2 : ℤ), -((cosPtIV (D_nat - xl)).1 : ℤ))
  else (-((cosPtIV (D_nat - xh)).2 : ℤ), ((cosPtIV xl).2 : ℤ))

private lemma inNIV_cosPairs {y : NIV} {θ : ℝ} (hθ0 : 0 ≤ θ) (hcos0 : 0 ≤ Real.cos θ)
    (hy : InNIV y (θ ^ 2)) : InNIV (cosPairs y) (Real.cos θ) := by
  have hy' : InNIV y (θ * θ) := by simpa [sq] using hy
  have ht0 : InNIV (S_nat, S_nat) (1 : ℝ) := ⟨by simp, by simp⟩
  have ht2 := inNIV_eq (inNIV_nextCosTerm (by decide : 0 < 2) hy' ht0) (by ring : 1 * (θ * θ) / 2 = θ ^ 2 / 2)
  have ht4 := inNIV_eq (inNIV_nextCosTerm (by decide : 0 < 12) hy' ht2) (by ring : (θ ^ 2 / 2) * (θ * θ) / 12 = θ ^ 4 / 24)
  have ht6 := inNIV_eq (inNIV_nextCosTerm (by decide : 0 < 30) hy' ht4) (by ring : (θ ^ 4 / 24) * (θ * θ) / 30 = θ ^ 6 / 720)
  have ht8 := inNIV_eq (inNIV_nextCosTerm (by decide : 0 < 56) hy' ht6) (by ring : (θ ^ 6 / 720) * (θ * θ) / 56 = θ ^ 8 / 40320)
  have ht10 := inNIV_eq (inNIV_nextCosTerm (by decide : 0 < 90) hy' ht8) (by ring : (θ ^ 8 / 40320) * (θ * θ) / 90 = θ ^ 10 / 3628800)
  have ht12 := inNIV_eq (inNIV_nextCosTerm (by decide : 0 < 132) hy' ht10) (by ring : (θ ^ 10 / 3628800) * (θ * θ) / 132 = θ ^ 12 / 479001600)
  have ht14 := inNIV_eq (inNIV_nextCosTerm (by decide : 0 < 182) hy' ht12) (by ring : (θ ^ 12 / 479001600) * (θ * θ) / 182 = θ ^ 14 / 87178291200)
  have ht16 := inNIV_eq (inNIV_nextCosTerm (by decide : 0 < 240) hy' ht14) (by ring : (θ ^ 14 / 87178291200) * (θ * θ) / 240 = θ ^ 16 / 20922789888000)
  have ht18 := inNIV_eq (inNIV_nextCosTerm (by decide : 0 < 306) hy' ht16) (by ring : (θ ^ 16 / 20922789888000) * (θ * θ) / 306 = θ ^ 18 / 6402373705728000)
  have ht20 := inNIV_eq (inNIV_nextCosTerm (by decide : 0 < 380) hy' ht18) (by ring : (θ ^ 18 / 6402373705728000) * (θ * θ) / 380 = θ ^ 20 / 2432902008176640000)
  have hp10 : polyCos 10 θ = 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 + θ ^ 8 / 40320 -
      θ ^ 10 / 3628800 + θ ^ 12 / 479001600 - θ ^ 14 / 87178291200 + θ ^ 16 / 20922789888000 -
      θ ^ 18 / 6402373705728000 := by
    unfold polyCos; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]; ring
  have hp11 : polyCos 11 θ = polyCos 10 θ + θ ^ 20 / 2432902008176640000 := by
    unfold polyCos; rw [Finset.sum_range_succ]
    norm_num [Nat.factorial]
  set t2 := nextCosTerm y (S_nat, S_nat) 2
  set t4 := nextCosTerm y t2 12
  set t6 := nextCosTerm y t4 30
  set t8 := nextCosTerm y t6 56
  set t10 := nextCosTerm y t8 90
  set t12 := nextCosTerm y t10 132
  set t14 := nextCosTerm y t12 182
  set t16 := nextCosTerm y t14 240
  set t18 := nextCosTerm y t16 306
  set t20 := nextCosTerm y t18 380
  set p1 := S_nat + t4.1 + t8.1 + t12.1 + t16.1
  set p2 := S_nat + t4.2 + t8.2 + t12.2 + t16.2
  set n1 := t2.1 + t6.1 + t10.1 + t14.1 + t18.1
  set n2 := t2.2 + t6.2 + t10.2 + t14.2 + t18.2
  have h_p10 : S_nat * polyCos 10 θ ≤ S_nat * Real.cos θ :=
    mul_le_mul_of_nonneg_left (polyCos_10_le hθ0) S_posR.le
  have h_p11 : S_nat * Real.cos θ ≤ S_nat * polyCos 11 θ :=
    mul_le_mul_of_nonneg_left (le_polyCos_11 hθ0) S_posR.le
  unfold InNIV cosPairs
  dsimp only
  constructor
  · by_cases hle : n2 ≤ p1
    · rw [Nat.cast_sub hle]
      have h10 : (p1 : ℝ) - n2 ≤ S_nat * polyCos 10 θ := by
        rw [hp10]; push_cast [p1, n2]
        linarith only [ht4.1, ht8.1, ht12.1, ht16.1, ht2.2, ht6.2, ht10.2, ht14.2, ht18.2]
      exact h10.trans h_p10
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
      exact mul_nonneg S_posR.le hcos0
  · rw [Nat.cast_min, le_min_iff]
    refine ⟨(mul_le_mul_of_nonneg_left (Real.cos_le_one θ) S_posR.le).trans_eq (mul_one _), ?_⟩
    have h11 : S_nat * polyCos 11 θ ≤ (p2 + t20.2 : ℝ) - n1 := by
      rw [hp11, hp10]; push_cast [p2, n1]
      linarith only [ht4.2, ht8.2, ht12.2, ht16.2, ht20.2, ht2.1, ht6.1, ht10.1, ht14.1, ht18.1]
    by_cases hle : n1 ≤ p2 + t20.2
    · rw [Nat.cast_sub hle, Nat.cast_add]; exact h_p11.trans h11
    · have hlt : (p2 + t20.2 : ℝ) < n1 := by exact_mod_cast lt_of_not_ge hle
      have : S_nat * Real.cos θ < 0 := by linarith only [h_p11, h11, hlt]
      linarith only [this, mul_nonneg S_posR.le hcos0]

lemma inNIV_cosPtIV {z : ℕ} (hz : z ≤ D_nat / 2) :
    InNIV (cosPtIV z) (Real.cos (Real.pi * ((z : ℝ) / D_nat))) := by
  have hzR : (z : ℝ) / D_nat ≤ 1 / 2 := by
    have : 2 * z ≤ D_nat := by unfold D_nat at *; omega
    have : (2 : ℝ) * z ≤ D_nat := by exact_mod_cast this
    rw [div_le_iff₀ D_posR]; linarith
  have hθ0 : 0 ≤ Real.pi * ((z : ℝ) / D_nat) := mul_nonneg Real.pi_pos.le (by positivity)
  have hθ_le : Real.pi * ((z : ℝ) / D_nat) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hzR]
  have hcos0 : 0 ≤ Real.cos (Real.pi * ((z : ℝ) / D_nat)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
  have hth : InNIV (ndn (z * PI_L) D_nat, nup (z * PI_H) D_nat) (Real.pi * ((z : ℝ) / D_nat)) := by
    have h1 : (ndn (z * PI_L) D_nat : ℝ) * D_nat ≤ (z : ℝ) * PI_L := by
      exact_mod_cast ndn_mul_le (z * PI_L) D_nat
    have h2 : (z : ℝ) * PI_H ≤ (nup (z * PI_H) D_nat : ℝ) * D_nat := by
      exact_mod_cast le_nup_mul (z * PI_H) D_nat D_posN
    have hpi := inNIV_PI
    have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
    constructor
    · exact le_of_mul_le_mul_right (by
        calc (ndn (z * PI_L) D_nat : ℝ) * D_nat ≤ z * PI_L := h1
        _ ≤ z * (S_nat * Real.pi) := mul_le_mul_of_nonneg_left hpi.1 hz0
        _ = S_nat * (Real.pi * (z / D_nat)) * D_nat := by field_simp [D_posR.ne']) D_posR
    · exact le_of_mul_le_mul_right (by
        calc S_nat * (Real.pi * ((z : ℝ) / D_nat)) * D_nat = z * (S_nat * Real.pi) := by field_simp [D_posR.ne']
        _ ≤ z * PI_H := mul_le_mul_of_nonneg_left hpi.2 hz0
        _ ≤ nup (z * PI_H) D_nat * D_nat := h2) D_posR
  exact inNIV_cosPairs hθ0 hcos0 (inNIV_eq (inNIV_nMul hth hth) (by ring))

lemma cosPtIV_hi_inIV {z : ℕ} (hz1 : D_nat / 2 ≤ z) (hz2 : z ≤ D_nat) :
    InIV (-((cosPtIV (D_nat - z)).2 : ℤ), -((cosPtIV (D_nat - z)).1 : ℤ))
      (Real.cos (Real.pi * ((z : ℝ) / D_nat))) := by
  have hDz : D_nat - z ≤ D_nat / 2 := by unfold D_nat at *; omega
  have hc := inNIV_cosPtIV hDz
  have hcos_eq : Real.cos (Real.pi * ((z : ℝ) / D_nat)) =
      -Real.cos (Real.pi * (((D_nat - z : ℕ) : ℝ) / D_nat)) := by
    have hsub : Real.pi * ((z : ℝ) / D_nat) = Real.pi - Real.pi * (((D_nat - z : ℕ) : ℝ) / D_nat) := by
      rw [Nat.cast_sub hz2]; field_simp [D_posR.ne']; ring
    rw [hsub, Real.cos_pi_sub]
  rw [hcos_eq]
  unfold InIV; push_cast; constructor <;> linarith only [hc.1, hc.2]

lemma cosBox_inIV {xl xh : ℕ} {x : ℝ}
    (hx : (xl : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ xh) (hxh : xh ≤ D_nat) :
    InIV (cosBox xl xh) (Real.cos (Real.pi * x)) := by
  have hx_lo : (xl : ℝ) / D_nat ≤ x := (div_le_iff₀ D_posR).mpr (by linarith only [hx.1])
  have hx_hi : x ≤ (xh : ℝ) / D_nat := (le_div_iff₀ D_posR).mpr (by linarith only [hx.2])
  have hxl_le_xh : xl ≤ xh := Nat.cast_le.mp (hx.1.trans hx.2)
  have h0xl : 0 ≤ Real.pi * ((xl : ℝ) / D_nat) := mul_nonneg Real.pi_pos.le (by positivity)
  have h0x : 0 ≤ Real.pi * x := h0xl.trans (mul_le_mul_of_nonneg_left hx_lo Real.pi_pos.le)
  have hxh_pi : Real.pi * ((xh : ℝ) / D_nat) ≤ Real.pi := by
    have : (xh : ℝ) / D_nat ≤ 1 := (div_le_one D_posR).mpr (by exact_mod_cast hxh)
    nlinarith [Real.pi_pos]
  have hx_pi : Real.pi * x ≤ Real.pi := (mul_le_mul_of_nonneg_left hx_hi Real.pi_pos.le).trans hxh_pi
  have hle1 : Real.cos (Real.pi * ((xh : ℝ) / D_nat)) ≤ Real.cos (Real.pi * x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0x hxh_pi (mul_le_mul_of_nonneg_left hx_hi Real.pi_pos.le)
  have hle2 : Real.cos (Real.pi * x) ≤ Real.cos (Real.pi * ((xl : ℝ) / D_nat)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0xl hx_pi (mul_le_mul_of_nonneg_left hx_lo Real.pi_pos.le)
  unfold cosBox
  split_ifs with h1 h2
  · have hc_lo := inNIV_cosPtIV h1
    have hc_hi := inNIV_cosPtIV (hxl_le_xh.trans h1)
    exact ⟨hc_lo.1.trans (mul_le_mul_of_nonneg_left hle1 S_posR.le),
           (mul_le_mul_of_nonneg_left hle2 S_posR.le).trans hc_hi.2⟩
  · have hc_lo := cosPtIV_hi_inIV (h2.trans hxl_le_xh) hxh
    have hc_hi := cosPtIV_hi_inIV h2 (hxl_le_xh.trans hxh)
    exact ⟨hc_lo.1.trans (mul_le_mul_of_nonneg_left hle1 S_posR.le),
           (mul_le_mul_of_nonneg_left hle2 S_posR.le).trans hc_hi.2⟩
  · have hxh_half : D_nat / 2 ≤ xh := by omega
    have hxl_half : xl ≤ D_nat / 2 := by omega
    have hc_lo := cosPtIV_hi_inIV hxh_half hxh
    have hc_hi := inNIV_cosPtIV hxl_half
    exact ⟨hc_lo.1.trans (mul_le_mul_of_nonneg_left hle1 S_posR.le),
           (mul_le_mul_of_nonneg_left hle2 S_posR.le).trans hc_hi.2⟩

lemma cos_concave_step {a b t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.cos (Real.pi * a) + t * Real.cos (Real.pi * b) ≤
      Real.cos (Real.pi * ((1 - t) * a + t * b)) := by
  by_cases hab : a = b
  · subst hab
    have harg : (1 - t) * a + t * a = a := by ring
    rw [harg]
    exact le_of_eq (by ring)
  · by_cases ht0e : t = 0
    · subst ht0e
      exact le_of_eq (by simp)
    · by_cases ht1e : t = 1
      · subst ht1e
        exact le_of_eq (by simp)
      · have haI : Real.pi * a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have hbI : Real.pi * b ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0e)
        have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht1e)
        have hpa : Real.pi * a ≠ Real.pi * b := by
          intro heq
          exact hab (mul_left_cancel₀ Real.pi_ne_zero heq)
        have hcc := (_root_.strictConcaveOn_cos_Icc.2 haI hbI hpa h1t_pos ht_pos (by ring)).le
        have harg : (1 - t) • (Real.pi * a) + t • (Real.pi * b) = Real.pi * ((1 - t) * a + t * b) := by
          simp only [smul_eq_mul]; ring
        rw [harg] at hcc
        simpa only [smul_eq_mul] using hcc

end Sphere.Work.M435
