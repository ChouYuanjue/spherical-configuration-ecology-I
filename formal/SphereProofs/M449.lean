import SphereTasks.Part4

noncomputable section

open scoped BigOperators
open Sphere.Tasks

namespace Sphere.Proofs
namespace M449Proof

private def S_val : ℤ := 281474976710656
private def D_val : ℤ := 204800

private lemma S_pos : (0 : ℤ) < S_val := by decide
private lemma D_pos : (0 : ℤ) < D_val := by decide

private abbrev IV := ℤ × ℤ

private def InIV (iv : IV) (x : ℝ) : Prop :=
  (iv.1 : ℝ) ≤ (S_val : ℝ) * x ∧ (S_val : ℝ) * x ≤ (iv.2 : ℝ)

private def idivDn (a b : ℤ) : ℤ :=
  if 0 ≤ a then (a.toNat / b.toNat : ℕ)
  else -((( (-a + b - 1).toNat / b.toNat : ℕ) : ℤ))

private def idivUp (a b : ℤ) : ℤ := -idivDn (-a) b

private lemma idivDn_mul_le (a b : ℤ) (hb : 0 < b) : idivDn a b * b ≤ a := by
  have hbn : 0 < b.toNat := by omega
  have hb_eq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.le
  by_cases ha : 0 ≤ a
  · simp only [idivDn, ha, ↓reduceIte]
    have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
    have hnat : a.toNat / b.toNat * b.toNat ≤ a.toNat := Nat.div_mul_le_self _ _
    have hZ : ((a.toNat / b.toNat : ℕ) : ℤ) * (b.toNat : ℤ) ≤ (a.toNat : ℤ) := by
      exact_mod_cast hnat
    rw [hb_eq, ha_eq] at hZ
    exact hZ
  · simp only [idivDn, ha, ↓reduceIte]
    have ha_neg : a < 0 := lt_of_not_ge ha
    set m : ℕ := (-a).toNat
    have hm_eq : (m : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    set N : ℤ := -a + b - 1
    have hN0 : 0 ≤ N := by omega
    have hN_eq : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN0
    have hdiv := Nat.div_add_mod N.toNat b.toNat
    have hmod := Nat.mod_lt N.toNat hbn
    have hnat : m ≤ b.toNat * (N.toNat / b.toNat) := by
      have hNnat : N.toNat = m + b.toNat - 1 := by omega
      omega
    have hZ : (m : ℤ) ≤ (b.toNat : ℤ) * ((N.toNat / b.toNat : ℕ) : ℤ) := by
      exact_mod_cast hnat
    nlinarith

private lemma le_idivUp_mul (a b : ℤ) (hb : 0 < b) : a ≤ idivUp a b * b := by
  unfold idivUp
  linarith [idivDn_mul_le (-a) b hb]

private lemma idivDn_nonneg (a b : ℤ) (ha : 0 ≤ a) : 0 ≤ idivDn a b := by
  simp only [idivDn, ha, ↓reduceIte]
  positivity

private def iRat (p q : ℤ) : IV := (idivDn (p * S_val) q, idivUp (p * S_val) q)
private def iAdd (x y : IV) : IV := (x.1 + y.1, x.2 + y.2)
private def iNeg (x : IV) : IV := (-x.2, -x.1)
private def iSub (x y : IV) : IV := (x.1 - y.2, x.2 - y.1)
private def iScale (k : ℤ) (x : IV) : IV := if 0 ≤ k then (k * x.1, k * x.2) else (k * x.2, k * x.1)

private def min4 (a b c d : ℤ) : ℤ := min (min a b) (min c d)
private def max4 (a b c d : ℤ) : ℤ := max (max a b) (max c d)

private def iMul (x y : IV) : IV :=
  (idivDn (min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2)) S_val,
   idivUp (max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2)) S_val)

private def iSq (x : IV) : IV :=
  let (lo, hi) :=
    if 0 ≤ x.1 then (x.1 * x.1, x.2 * x.2)
    else if x.2 ≤ 0 then (x.2 * x.2, x.1 * x.1)
    else (0, max (x.1 * x.1) (x.2 * x.2))
  (idivDn lo S_val, idivUp hi S_val)

private def iDivPos (x y : IV) : IV :=
  if 0 ≤ x.1 then (idivDn (x.1 * S_val) y.2, idivUp (x.2 * S_val) y.1)
  else if x.2 ≤ 0 then (idivDn (x.1 * S_val) y.1, idivUp (x.2 * S_val) y.2)
  else (idivDn (x.1 * S_val) y.1, idivUp (x.2 * S_val) y.1)

private lemma inIV_iRat (p q : ℤ) (hq : 0 < q) : InIV (iRat p q) ((p : ℝ) / q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((idivDn (p * S_val) q * q : ℤ) : ℝ) ≤ ((p * S_val : ℤ) : ℝ) := by
    exact_mod_cast idivDn_mul_le (p * S_val) q hq
  have h2 : ((p * S_val : ℤ) : ℝ) ≤ ((idivUp (p * S_val) q * q : ℤ) : ℝ) := by
    exact_mod_cast le_idivUp_mul (p * S_val) q hq
  push_cast at h1 h2
  constructor <;> simp only [iRat]
  · rw [mul_div_assoc', le_div_iff₀ hqR]; linarith
  · rw [mul_div_assoc', div_le_iff₀ hqR]; linarith

private lemma inIV_iAdd {x y : IV} {X Y : ℝ} (hx : InIV x X) (hy : InIV y Y) :
    InIV (iAdd x y) (X + Y) := by
  constructor <;> simp only [iAdd] <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma inIV_iNeg {x : IV} {X : ℝ} (hx : InIV x X) : InIV (iNeg x) (-X) := by
  constructor <;> simp only [iNeg] <;> push_cast <;> linarith [hx.1, hx.2]

private lemma inIV_iSub {x y : IV} {X Y : ℝ} (hx : InIV x X) (hy : InIV y Y) :
    InIV (iSub x y) (X - Y) := by
  constructor <;> simp only [iSub] <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma inIV_iScale {k : ℤ} {x : IV} {X : ℝ} (hx : InIV x X) :
    InIV (iScale k x) ((k : ℝ) * X) := by
  by_cases hk : 0 ≤ k
  · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [iScale, hk, ↓reduceIte]
    constructor <;> push_cast <;> nlinarith [hx.1, hx.2, hkR]
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
    simp only [iScale, hk, ↓reduceIte]
    constructor <;> push_cast <;> nlinarith [hx.1, hx.2, hkR]

private lemma inIV_iMul {x y : IV} {X Y : ℝ} (hx : InIV x X) (hy : InIV y Y) :
    InIV (iMul x y) (X * Y) := by
  have hSR : (0 : ℝ) < S_val := by exact_mod_cast S_pos
  have ha : (x.1 : ℝ) ≤ S_val * X ∧ (S_val : ℝ) * X ≤ x.2 := hx
  have hb : (y.1 : ℝ) ≤ S_val * Y ∧ (S_val : ℝ) * Y ≤ y.2 := hy
  have hmin1 : ((min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) ≤ (x.1 : ℝ) * y.1 := by
    exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
  have hmin2 : ((min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) ≤ (x.1 : ℝ) * y.2 := by
    exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
  have hmin3 : ((min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) ≤ (x.2 : ℝ) * y.1 := by
    exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
  have hmin4 : ((min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) ≤ (x.2 : ℝ) * y.2 := by
    exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
  have hmax1 : (x.1 : ℝ) * y.1 ≤ ((max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
  have hmax2 : (x.1 : ℝ) * y.2 ≤ ((max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
  have hmax3 : (x.2 : ℝ) * y.1 ≤ ((max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
  have hmax4 : (x.2 : ℝ) * y.2 ≤ ((max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
  have hc : ((min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) ≤ (S_val : ℝ) * X * ((S_val : ℝ) * Y) ∧
      (S_val : ℝ) * X * ((S_val : ℝ) * Y) ≤ ((max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) := by
    have hx1 : ((min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) ≤ (x.1 : ℝ) * ((S_val : ℝ) * Y) ∧
        (x.1 : ℝ) * ((S_val : ℝ) * Y) ≤ ((max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) := by
      rcases le_total (0 : ℝ) (x.1 : ℝ) with h | h
      · exact ⟨le_trans hmin1 (mul_le_mul_of_nonneg_left hb.1 h), le_trans (mul_le_mul_of_nonneg_left hb.2 h) hmax2⟩
      · exact ⟨le_trans hmin2 (mul_le_mul_of_nonpos_left hb.2 h), le_trans (mul_le_mul_of_nonpos_left hb.1 h) hmax1⟩
    have hx2 : ((min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) ≤ (x.2 : ℝ) * ((S_val : ℝ) * Y) ∧
        (x.2 : ℝ) * ((S_val : ℝ) * Y) ≤ ((max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) := by
      rcases le_total (0 : ℝ) (x.2 : ℝ) with h | h
      · exact ⟨le_trans hmin3 (mul_le_mul_of_nonneg_left hb.1 h), le_trans (mul_le_mul_of_nonneg_left hb.2 h) hmax4⟩
      · exact ⟨le_trans hmin4 (mul_le_mul_of_nonpos_left hb.2 h), le_trans (mul_le_mul_of_nonpos_left hb.1 h) hmax3⟩
    rcases le_total (0 : ℝ) ((S_val : ℝ) * Y) with hv | hv
    · exact ⟨le_trans hx1.1 (mul_le_mul_of_nonneg_right ha.1 hv), le_trans (mul_le_mul_of_nonneg_right ha.2 hv) hx2.2⟩
    · exact ⟨le_trans hx2.1 (mul_le_mul_of_nonpos_right ha.2 hv), le_trans (mul_le_mul_of_nonpos_right ha.1 hv) hx1.2⟩
  have hm_dn : ((idivDn (min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2)) S_val * S_val : ℤ) : ℝ) ≤
      ((min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) := by
    exact_mod_cast idivDn_mul_le _ S_val S_pos
  have hm_up : ((max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) ≤
      ((idivUp (max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2)) S_val * S_val : ℤ) : ℝ) := by
    exact_mod_cast le_idivUp_mul _ S_val S_pos
  push_cast at hm_dn hm_up
  have heq : (S_val : ℝ) * X * ((S_val : ℝ) * Y) = ((S_val : ℝ) * (X * Y)) * (S_val : ℝ) := by ring
  rw [heq] at hc
  constructor <;> simp only [iMul]
  · exact le_of_mul_le_mul_right (le_trans hm_dn hc.1) hSR
  · exact le_of_mul_le_mul_right (le_trans hc.2 hm_up) hSR

private lemma inIV_iSq {x : IV} {X : ℝ} (hx : InIV x X) : InIV (iSq x) (X ^ 2) := by
  have hSR : (0 : ℝ) < S_val := by exact_mod_cast S_pos
  have h12 : (x.1 : ℝ) ≤ x.2 := le_trans hx.1 hx.2
  have hsq : ((if 0 ≤ x.1 then x.1 * x.1 else if x.2 ≤ 0 then x.2 * x.2 else 0 : ℤ) : ℝ) ≤ (S_val * X) ^ 2 ∧
      (S_val * X) ^ 2 ≤ ((if 0 ≤ x.1 then x.2 * x.2 else if x.2 ≤ 0 then x.1 * x.1 else max (x.1 * x.1) (x.2 * x.2) : ℤ) : ℝ) := by
    by_cases h1 : 0 ≤ x.1
    · have h1R : (0 : ℝ) ≤ x.1 := by exact_mod_cast h1
      simp only [h1, ↓reduceIte]; push_cast
      exact ⟨by nlinarith [hx.1, h1R], by nlinarith [hx.1, hx.2, h1R]⟩
    · have h1R : (x.1 : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h1
      by_cases h2 : x.2 ≤ 0
      · have h2R : (x.2 : ℝ) ≤ 0 := by exact_mod_cast h2
        simp only [h1, h2, ↓reduceIte]; push_cast
        exact ⟨by nlinarith [hx.2, h2R], by nlinarith [hx.1, hx.2, h1R, h2R]⟩
      · have h2R : (0 : ℝ) ≤ x.2 := by exact_mod_cast le_of_not_ge h2
        simp only [h1, h2, ↓reduceIte]; push_cast
        refine ⟨sq_nonneg _, ?_⟩
        rw [le_max_iff]
        rcases le_total 0 ((S_val : ℝ) * X) with hs | hs
        · right; nlinarith [hx.2, h2R, hs]
        · left; nlinarith [hx.1, h1R, hs]
  have hd : ∀ z : ℤ, ((idivDn z S_val : ℤ) : ℝ) * S_val ≤ z := fun z => by
    exact_mod_cast idivDn_mul_le z S_val S_pos
  have hu : ∀ z : ℤ, (z : ℝ) ≤ ((idivUp z S_val : ℤ) : ℝ) * S_val := fun z => by
    exact_mod_cast le_idivUp_mul z S_val S_pos
  have hdnR := hd (if 0 ≤ x.1 then x.1 * x.1 else if x.2 ≤ 0 then x.2 * x.2 else 0)
  have hupR := hu (if 0 ≤ x.1 then x.2 * x.2 else if x.2 ≤ 0 then x.1 * x.1 else max (x.1 * x.1) (x.2 * x.2))
  have heq : (S_val * X) ^ 2 = ((S_val : ℝ) * X ^ 2) * S_val := by ring
  rw [heq] at hsq
  by_cases h1 : 0 ≤ x.1
  · simp only [iSq, h1, ↓reduceIte] at hdnR hupR hsq ⊢
    exact ⟨le_of_mul_le_mul_right (le_trans hdnR hsq.1) hSR,
      le_of_mul_le_mul_right (le_trans hsq.2 hupR) hSR⟩
  · by_cases h2 : x.2 ≤ 0
    · simp only [iSq, h1, h2, ↓reduceIte] at hdnR hupR hsq ⊢
      exact ⟨le_of_mul_le_mul_right (le_trans hdnR hsq.1) hSR,
        le_of_mul_le_mul_right (le_trans hsq.2 hupR) hSR⟩
    · simp only [iSq, h1, h2, ↓reduceIte] at hdnR hupR hsq ⊢
      exact ⟨le_of_mul_le_mul_right (le_trans hdnR hsq.1) hSR,
        le_of_mul_le_mul_right (le_trans hsq.2 hupR) hSR⟩

private lemma inIV_iDivPos {x y : IV} {X Y : ℝ} (hy0 : 0 < y.1)
    (hx : InIV x X) (hy : InIV y Y) : InIV (iDivPos x y) (X / Y) := by
  have hSR : (0 : ℝ) < S_val := by exact_mod_cast S_pos
  have hy1R : (0 : ℝ) < y.1 := by exact_mod_cast hy0
  have hy2R : (0 : ℝ) < y.2 := by linarith [hy.1, hy.2, hy1R]
  have hy2pos : 0 < y.2 := by exact_mod_cast hy2R
  have hYR : 0 < Y := by nlinarith [hy.1, hy1R, hSR]
  by_cases hx1 : 0 ≤ x.1
  · have hx1R : (0 : ℝ) ≤ x.1 := by exact_mod_cast hx1
    have hX0 : 0 ≤ X := by nlinarith [hx.1, hx1R, hSR]
    have hdn : ((idivDn (x.1 * S_val) y.2 * y.2 : ℤ) : ℝ) ≤ ((x.1 * S_val : ℤ) : ℝ) := by
      exact_mod_cast idivDn_mul_le (x.1 * S_val) y.2 hy2pos
    have hup : ((x.2 * S_val : ℤ) : ℝ) ≤ ((idivUp (x.2 * S_val) y.1 * y.1 : ℤ) : ℝ) := by
      exact_mod_cast le_idivUp_mul (x.2 * S_val) y.1 hy0
    push_cast at hdn hup
    have hdn0 : (0 : ℝ) ≤ idivDn (x.1 * S_val) y.2 := by
      exact_mod_cast idivDn_nonneg (x.1 * S_val) y.2 (mul_nonneg hx1 S_pos.le)
    have hx2R : (0 : ℝ) ≤ x.2 := by linarith [hx.1, hx.2, hx1R]
    have hup0 : (0 : ℝ) ≤ idivUp (x.2 * S_val) y.1 := by nlinarith [hup, hx2R, hSR, hy1R]
    simp only [iDivPos, hx1, ↓reduceIte]
    constructor
    · rw [mul_div_assoc', le_div_iff₀ hYR]
      have : (idivDn (x.1 * S_val) y.2 : ℝ) * (S_val * Y) ≤ (x.1 : ℝ) * S_val := by nlinarith [hy.2, hdn0, hdn]
      nlinarith [hx.1, this, hSR]
    · rw [mul_div_assoc', div_le_iff₀ hYR]
      have : (S_val : ℝ) * X * S_val ≤ (idivUp (x.2 * S_val) y.1 : ℝ) * y.1 := by nlinarith [hx.2, hup, hSR]
      nlinarith [hy.1, hup0, this, hSR]
  · have hx1R : (x.1 : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hx1
    by_cases hx2 : x.2 ≤ 0
    · have hx2R : (x.2 : ℝ) ≤ 0 := by exact_mod_cast hx2
      have hX0 : X ≤ 0 := by nlinarith [hx.2, hx2R, hSR]
      have hdn : ((idivDn (x.1 * S_val) y.1 * y.1 : ℤ) : ℝ) ≤ ((x.1 * S_val : ℤ) : ℝ) := by
        exact_mod_cast idivDn_mul_le (x.1 * S_val) y.1 hy0
      have hup : ((x.2 * S_val : ℤ) : ℝ) ≤ ((idivUp (x.2 * S_val) y.2 * y.2 : ℤ) : ℝ) := by
        exact_mod_cast le_idivUp_mul (x.2 * S_val) y.2 hy2pos
      push_cast at hdn hup
      simp only [iDivPos, hx1, hx2, ↓reduceIte]
      constructor
      · rw [mul_div_assoc', le_div_iff₀ hYR]
        nlinarith [hx.1, hy.1, hdn, mul_nonneg (sub_nonneg.mpr hy.1) (neg_nonneg.mpr hX0), hSR]
      · rw [mul_div_assoc', div_le_iff₀ hYR]
        nlinarith [hx.2, hy.2, hup, mul_nonneg (sub_nonneg.mpr hy.2) (neg_nonneg.mpr hX0), hSR]
    · have hx2R : (0 : ℝ) ≤ x.2 := by exact_mod_cast le_of_not_ge hx2
      have hdn : ((idivDn (x.1 * S_val) y.1 * y.1 : ℤ) : ℝ) ≤ ((x.1 * S_val : ℤ) : ℝ) := by
        exact_mod_cast idivDn_mul_le (x.1 * S_val) y.1 hy0
      have hup : ((x.2 * S_val : ℤ) : ℝ) ≤ ((idivUp (x.2 * S_val) y.1 * y.1 : ℤ) : ℝ) := by
        exact_mod_cast le_idivUp_mul (x.2 * S_val) y.1 hy0
      push_cast at hdn hup
      have hdn0 : (idivDn (x.1 * S_val) y.1 : ℝ) ≤ 0 := by nlinarith [hdn, hx1R, hSR, hy1R]
      have hup0 : (0 : ℝ) ≤ idivUp (x.2 * S_val) y.1 := by nlinarith [hup, hx2R, hSR, hy1R]
      simp only [iDivPos, hx1, hx2, ↓reduceIte]
      constructor
      · rw [mul_div_assoc', le_div_iff₀ hYR]
        have : (idivDn (x.1 * S_val) y.1 : ℝ) * (S_val * Y) ≤ (x.1 : ℝ) * S_val := by nlinarith [hy.1, hdn0, hdn]
        nlinarith [hx.1, this, hSR]
      · rw [mul_div_assoc', div_le_iff₀ hYR]
        have : (S_val : ℝ) * X * S_val ≤ (idivUp (x.2 * S_val) y.1 : ℝ) * y.1 := by nlinarith [hx.2, hup, hSR]
        nlinarith [hy.1, hup0, this, hSR]

private lemma w_box_inIV {al ah bl bh wl wh : ℤ} {a b : ℝ}
    (hal0 : 0 ≤ al) (hahD : ah ≤ D_val)
    (ha : (al : ℝ) ≤ (D_val : ℝ) * a ∧ (D_val : ℝ) * a ≤ ah)
    (hbl0 : 0 ≤ bl) (hbhD : bh ≤ D_val)
    (hb : (bl : ℝ) ≤ (D_val : ℝ) * b ∧ (D_val : ℝ) * b ≤ bh)
    (hwl0 : 0 < wl) (hwh0 : wl ≤ wh)
    (hlo : wl * wl * D_val * D_val * D_val * D_val ≤ (D_val * D_val - ah * ah) * (D_val * D_val - bh * bh) * S_val * S_val)
    (hhi : (D_val * D_val - al * al) * (D_val * D_val - bl * bl) * S_val * S_val ≤ wh * wh * D_val * D_val * D_val * D_val) :
    InIV (wl, wh) (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)) := by
  have hDR : (0 : ℝ) < D_val := by exact_mod_cast D_pos
  have hSR : (0 : ℝ) < S_val := by exact_mod_cast S_pos
  have halR : (0 : ℝ) ≤ al := by exact_mod_cast hal0
  have hahR : (ah : ℝ) ≤ D_val := by exact_mod_cast hahD
  have hblR : (0 : ℝ) ≤ bl := by exact_mod_cast hbl0
  have hbhR : (bh : ℝ) ≤ D_val := by exact_mod_cast hbhD
  have hDa0 : 0 ≤ (D_val : ℝ) * a := halR.trans ha.1
  have hDb0 : 0 ≤ (D_val : ℝ) * b := hblR.trans hb.1
  have ha_sq_ub : (D_val : ℝ) ^ 2 * a ^ 2 ≤ (ah : ℝ) ^ 2 := by
    have h : ((D_val : ℝ) * a) * ((D_val : ℝ) * a) ≤ (ah : ℝ) * (ah : ℝ) := mul_self_le_mul_self hDa0 ha.2
    linarith [show ((D_val : ℝ) * a) * ((D_val : ℝ) * a) = (D_val : ℝ) ^ 2 * a ^ 2 from by ring,
              show (ah : ℝ) * (ah : ℝ) = (ah : ℝ) ^ 2 from by ring]
  have ha_sq_lb : (al : ℝ) ^ 2 ≤ (D_val : ℝ) ^ 2 * a ^ 2 := by
    have h : (al : ℝ) * (al : ℝ) ≤ ((D_val : ℝ) * a) * ((D_val : ℝ) * a) := mul_self_le_mul_self halR ha.1
    linarith [show ((D_val : ℝ) * a) * ((D_val : ℝ) * a) = (D_val : ℝ) ^ 2 * a ^ 2 from by ring,
              show (al : ℝ) * (al : ℝ) = (al : ℝ) ^ 2 from by ring]
  have hb_sq_ub : (D_val : ℝ) ^ 2 * b ^ 2 ≤ (bh : ℝ) ^ 2 := by
    have h : ((D_val : ℝ) * b) * ((D_val : ℝ) * b) ≤ (bh : ℝ) * (bh : ℝ) := mul_self_le_mul_self hDb0 hb.2
    linarith [show ((D_val : ℝ) * b) * ((D_val : ℝ) * b) = (D_val : ℝ) ^ 2 * b ^ 2 from by ring,
              show (bh : ℝ) * (bh : ℝ) = (bh : ℝ) ^ 2 from by ring]
  have hb_sq_lb : (bl : ℝ) ^ 2 ≤ (D_val : ℝ) ^ 2 * b ^ 2 := by
    have h : (bl : ℝ) * (bl : ℝ) ≤ ((D_val : ℝ) * b) * ((D_val : ℝ) * b) := mul_self_le_mul_self hblR hb.1
    linarith [show ((D_val : ℝ) * b) * ((D_val : ℝ) * b) = (D_val : ℝ) ^ 2 * b ^ 2 from by ring,
              show (bl : ℝ) * (bl : ℝ) = (bl : ℝ) ^ 2 from by ring]
  have haD1 : (0 : ℝ) ≤ (D_val : ℝ) ^ 2 - (ah : ℝ) ^ 2 := by
    have h : (ah : ℝ) * (ah : ℝ) ≤ (D_val : ℝ) * (D_val : ℝ) := mul_self_le_mul_self (hDa0.trans ha.2) hahR
    linarith [show (ah : ℝ) * (ah : ℝ) = (ah : ℝ) ^ 2 from by ring,
              show (D_val : ℝ) * (D_val : ℝ) = (D_val : ℝ) ^ 2 from by ring]
  have hbD1 : (0 : ℝ) ≤ (D_val : ℝ) ^ 2 - (bh : ℝ) ^ 2 := by
    have h : (bh : ℝ) * (bh : ℝ) ≤ (D_val : ℝ) * (D_val : ℝ) := mul_self_le_mul_self (hDb0.trans hb.2) hbhR
    linarith [show (bh : ℝ) * (bh : ℝ) = (bh : ℝ) ^ 2 from by ring,
              show (D_val : ℝ) * (D_val : ℝ) = (D_val : ℝ) ^ 2 from by ring]
  have h1aD : (0 : ℝ) ≤ (D_val : ℝ) ^ 2 - (D_val : ℝ) ^ 2 * a ^ 2 := by linarith
  have h1bD : (0 : ℝ) ≤ (D_val : ℝ) ^ 2 - (D_val : ℝ) ^ 2 * b ^ 2 := by linarith
  have h1a : 0 ≤ 1 - a ^ 2 := by
    have : (0 : ℝ) ≤ (D_val : ℝ) ^ 2 * (1 - a ^ 2) := by linarith
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp this
  have h1b : 0 ≤ 1 - b ^ 2 := by
    have : (0 : ℝ) ≤ (D_val : ℝ) ^ 2 * (1 - b ^ 2) := by linarith
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp this
  set w := Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)
  have hw0 : 0 ≤ w := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hw2 : w ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) := by
    rw [mul_pow, Real.sq_sqrt h1a, Real.sq_sqrt h1b]
  have hprod_lo : ((D_val : ℝ) ^ 2 - (ah : ℝ) ^ 2) * ((D_val : ℝ) ^ 2 - (bh : ℝ) ^ 2) ≤
      ((D_val : ℝ) ^ 2 - (D_val : ℝ) ^ 2 * a ^ 2) * ((D_val : ℝ) ^ 2 - (D_val : ℝ) ^ 2 * b ^ 2) :=
    mul_le_mul (by linarith) (by linarith) hbD1 h1aD
  have hprod_hi : ((D_val : ℝ) ^ 2 - (D_val : ℝ) ^ 2 * a ^ 2) * ((D_val : ℝ) ^ 2 - (D_val : ℝ) ^ 2 * b ^ 2) ≤
      ((D_val : ℝ) ^ 2 - (al : ℝ) ^ 2) * ((D_val : ℝ) ^ 2 - (bl : ℝ) ^ 2) :=
    mul_le_mul (by linarith) (by linarith) h1bD (by linarith)
  have heq_w : ((D_val : ℝ) ^ 2 - (D_val : ℝ) ^ 2 * a ^ 2) * ((D_val : ℝ) ^ 2 - (D_val : ℝ) ^ 2 * b ^ 2) * (S_val : ℝ) ^ 2 =
      ((S_val : ℝ) * w * (D_val : ℝ) ^ 2) ^ 2 := by
    calc _ = (D_val : ℝ) ^ 4 * ((1 - a ^ 2) * (1 - b ^ 2)) * (S_val : ℝ) ^ 2 := by ring
      _ = ((S_val : ℝ) * w * (D_val : ℝ) ^ 2) ^ 2 := by rw [← hw2]; ring
  have hloR : ((wl : ℝ) * (D_val : ℝ) ^ 2) ^ 2 ≤ ((S_val : ℝ) * w * (D_val : ℝ) ^ 2) ^ 2 := by
    have hZ : (wl : ℝ) ^ 2 * (D_val : ℝ) ^ 4 ≤ ((D_val : ℝ) ^ 2 - (ah : ℝ) ^ 2) * ((D_val : ℝ) ^ 2 - (bh : ℝ) ^ 2) * (S_val : ℝ) ^ 2 := by
      have h1 : ((wl * wl * D_val * D_val * D_val * D_val : ℤ) : ℝ) ≤
          (((D_val * D_val - ah * ah) * (D_val * D_val - bh * bh) * S_val * S_val : ℤ) : ℝ) := by exact_mod_cast hlo
      push_cast at h1; linarith
    have hm := mul_le_mul_of_nonneg_right hprod_lo (sq_nonneg (S_val : ℝ))
    rw [heq_w] at hm
    linarith [show ((wl : ℝ) * (D_val : ℝ) ^ 2) ^ 2 = (wl : ℝ) ^ 2 * (D_val : ℝ) ^ 4 from by ring]
  have hhiR : ((S_val : ℝ) * w * (D_val : ℝ) ^ 2) ^ 2 ≤ ((wh : ℝ) * (D_val : ℝ) ^ 2) ^ 2 := by
    have hZ : ((D_val : ℝ) ^ 2 - (al : ℝ) ^ 2) * ((D_val : ℝ) ^ 2 - (bl : ℝ) ^ 2) * (S_val : ℝ) ^ 2 ≤
        (wh : ℝ) ^ 2 * (D_val : ℝ) ^ 4 := by
      have h1 : (((D_val * D_val - al * al) * (D_val * D_val - bl * bl) * S_val * S_val : ℤ) : ℝ) ≤
          ((wh * wh * D_val * D_val * D_val * D_val : ℤ) : ℝ) := by exact_mod_cast hhi
      push_cast at h1; linarith
    have hm := mul_le_mul_of_nonneg_right hprod_hi (sq_nonneg (S_val : ℝ))
    rw [heq_w] at hm
    linarith [show ((wh : ℝ) * (D_val : ℝ) ^ 2) ^ 2 = (wh : ℝ) ^ 2 * (D_val : ℝ) ^ 4 from by ring]
  have hwlR : (0 : ℝ) ≤ wl := by exact_mod_cast hwl0.le
  have hwhR : (0 : ℝ) ≤ wh := by exact_mod_cast (le_trans hwl0.le hwh0)
  have hD2 : (0 : ℝ) < (D_val : ℝ) ^ 2 := by positivity
  have hwD_le : (wl : ℝ) * (D_val : ℝ) ^ 2 ≤ (S_val : ℝ) * w * (D_val : ℝ) ^ 2 := by
    have hsq := sq_le_sq.mp hloR
    rwa [abs_of_nonneg (mul_nonneg hwlR hD2.le), abs_of_nonneg (mul_nonneg (mul_nonneg hSR.le hw0) hD2.le)] at hsq
  have hwD_ge : (S_val : ℝ) * w * (D_val : ℝ) ^ 2 ≤ (wh : ℝ) * (D_val : ℝ) ^ 2 := by
    have hsq := sq_le_sq.mp hhiR
    rwa [abs_of_nonneg (mul_nonneg (mul_nonneg hSR.le hw0) hD2.le), abs_of_nonneg (mul_nonneg hwhR hD2.le)] at hsq
  exact ⟨le_of_mul_le_mul_right hwD_le hD2, le_of_mul_le_mul_right hwD_ge hD2⟩

private lemma foldl6_all {P : Fin 6 → Bool} (h : Fin.foldl 6 (fun acc i => acc && P i) true = true) :
    ∀ i : Fin 6, P i = true := by
  intro i; fin_cases i <;> simp [Fin.foldl_succ] at h <;> tauto

private structure V6 (α : Type) where
  x0 : α
  x1 : α
  x2 : α
  x3 : α
  x4 : α
  x5 : α

private def V6.get {α : Type} (v : V6 α) : Fin 6 → α
  | 0 => v.x0
  | 1 => v.x1
  | 2 => v.x2
  | 3 => v.x3
  | 4 => v.x4
  | 5 => v.x5

private def negSum6 (cl p : V6 ℤ) : ℤ :=
  (if cl.x0 < 0 then (-cl.x0) * p.x0 else 0) +
  (if cl.x1 < 0 then (-cl.x1) * p.x1 else 0) +
  (if cl.x2 < 0 then (-cl.x2) * p.x2 else 0) +
  (if cl.x3 < 0 then (-cl.x3) * p.x3 else 0) +
  (if cl.x4 < 0 then (-cl.x4) * p.x4 else 0) +
  (if cl.x5 < 0 then (-cl.x5) * p.x5 else 0)

private def sum6V (cl p : V6 ℤ) : ℤ :=
  cl.x0 * p.x0 + cl.x1 * p.x1 + cl.x2 * p.x2 + cl.x3 * p.x3 + cl.x4 * p.x4 + cl.x5 * p.x5

private def V6.zipWith {α β γ : Type} (f : α → β → γ) (u : V6 α) (v : V6 β) : V6 γ :=
  ⟨f u.x0 v.x0, f u.x1 v.x1, f u.x2 v.x2, f u.x3 v.x3, f u.x4 v.x4, f u.x5 v.x5⟩

private def V6.all (f : α → Bool) (v : V6 α) : Bool :=
  f v.x0 && f v.x1 && f v.x2 && f v.x3 && f v.x4 && f v.x5

private lemma V6.all_eq {α : Type} {f : α → Bool} {v : V6 α} (h : v.all f = true) :
    ∀ i : Fin 6, f (v.get i) = true := by
  simp only [V6.all, Bool.and_eq_true] at h
  intro i; fin_cases i <;> [exact h.1.1.1.1.1; exact h.1.1.1.1.2; exact h.1.1.1.2; exact h.1.1.2; exact h.1.2; exact h.2]

private lemma V6.get_zip {α β γ : Type} (f : α → β → γ) (u : V6 α) (v : V6 β) (i : Fin 6) :
    (V6.zipWith f u v).get i = f (u.get i) (v.get i) := by
  fin_cases i <;> rfl

private def sum6 (f : Fin 6 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

private def checkPows (cl eb : V6 ℤ) (top : Fin 6) : ℕ → V6 ℤ → Bool
  | 0, _ => false
  | k + 1, p =>
    let tot := sum6V cl p
    let neg := negSum6 cl p
    if 0 < tot then
      if neg < cl.get top * p.get top then true
      else checkPows cl eb top k (V6.zipWith (fun c pv => if 0 ≤ c then idivDn (pv.1 * pv.2) S_val else idivUp (pv.1 * pv.2) S_val) cl (V6.zipWith Prod.mk p eb))
    else false

private def mkBs (al ah bl bh wl wh : ℤ) : V6 IV :=
  let aIV : IV := ((iRat al D_val).1, (iRat ah D_val).2)
  let bIV : IV := ((iRat bl D_val).1, (iRat bh D_val).2)
  let wIV : IV := (wl, wh)
  let one := iRat 1 1
  let twoS := iRat 2 1
  let ab := iMul aIV bIV
  ⟨iAdd one aIV, iSub one bIV,
    iDivPos (iAdd one (iScale 3 (iSq aIV))) twoS,
    iDivPos (iAdd one (iScale 3 (iSq bIV))) twoS,
    iSub (iAdd one (idivDn wl 2, idivUp wh 2)) ab,
    iSub (iSub one wIV) ab⟩

private def mkDx (al ah bl bh wl wh : ℤ) : V6 IV :=
  let aIV : IV := ((iRat al D_val).1, (iRat ah D_val).2)
  let bIV : IV := ((iRat bl D_val).1, (iRat bh D_val).2)
  let wIV : IV := (wl, wh)
  let one := iRat 1 1
  let omb := iSub one (iSq bIV)
  let A := iDivPos (iMul aIV omb) wIV
  ⟨one, (0, 0), iScale 3 aIV, (0, 0), iSub (iNeg (iScale 2 bIV)) A, iAdd (iNeg bIV) A⟩

private def mkDy (al ah bl bh wl wh : ℤ) : V6 IV :=
  let aIV : IV := ((iRat al D_val).1, (iRat ah D_val).2)
  let bIV : IV := ((iRat bl D_val).1, (iRat bh D_val).2)
  let wIV : IV := (wl, wh)
  let one := iRat 1 1
  let oma := iSub one (iSq aIV)
  let B := iDivPos (iMul bIV oma) wIV
  ⟨(0, 0), iNeg one, (0, 0), iScale 3 bIV, iSub (iNeg (iScale 2 aIV)) B, iAdd (iNeg aIV) B⟩

private def mkCl (al ah bl bh wl wh u v : ℤ) : V6 ℤ :=
  V6.zipWith (fun x y => (iAdd (iScale u x) (iScale v y)).1) (mkDx al ah bl bh wl wh) (mkDy al ah bl bh wl wh)

private def mkEb (cl : V6 ℤ) (bs : V6 IV) : V6 ℤ :=
  V6.zipWith (fun c b => if 0 ≤ c then b.1 else b.2) cl bs

private def leafOK (al ah bl bh wl wh u v : ℤ) (top : Fin 6) (ncut : ℕ) : Bool :=
  let bs := mkBs al ah bl bh wl wh
  let cl := mkCl al ah bl bh wl wh u v
  let eb := mkEb cl bs
  let bOk := bs.all (fun b => decide (0 < b.1) && decide (b.2 < 2 * S_val))
  let zOk := decide (if u > v then 0 ≤ D_val + 3 * al - 3 * bh else if u < v then D_val + 3 * ah - 3 * bl ≤ 0 else True)
  let ceb := V6.zipWith Prod.mk cl eb
  let topOk := decide (0 < cl.get top) && ceb.all (fun p => decide (if p.1 < 0 then p.2 ≤ eb.get top else True))
  let wOk := decide (0 ≤ al) && decide (ah < D_val) && decide (0 ≤ bl) && decide (bh < D_val) &&
    decide (0 < wl) && decide (wl ≤ wh) &&
    decide (wl * wl * D_val * D_val * D_val * D_val ≤ (D_val * D_val - ah * ah) * (D_val * D_val - bh * bh) * S_val * S_val) &&
    decide ((D_val * D_val - al * al) * (D_val * D_val - bl * bl) * S_val * S_val ≤ wh * wh * D_val * D_val * D_val * D_val)
  wOk && bOk && zOk && topOk && checkPows cl eb top ncut eb

private inductive BoxTree where
  | leaf (al ah bl bh wl wh u v : ℤ) (top : Fin 6) (ncut : ℕ) : BoxTree
  | splitA (m : ℤ) (lo hi : BoxTree) : BoxTree
  | splitB (m : ℤ) (lo hi : BoxTree) : BoxTree

private def treeCheck (al ah bl bh : ℤ) : BoxTree → Bool
  | .leaf al' ah' bl' bh' wl wh u v top ncut =>
      al' == al && ah' == ah && bl' == bl && bh' == bh && leafOK al ah bl bh wl wh u v top ncut
  | .splitA m lo hi =>
      decide (al < m) && decide (m < ah) && treeCheck al m bl bh lo && treeCheck m ah bl bh hi
  | .splitB m lo hi =>
      decide (bl < m) && decide (m < bh) && treeCheck al ah bl m lo && treeCheck al ah m bh hi

private lemma tree_covers (t : BoxTree) (al ah bl bh : ℤ) (a b : ℝ)
    (ha : (al : ℝ) ≤ (D_val : ℝ) * a ∧ (D_val : ℝ) * a ≤ ah)
    (hb : (bl : ℝ) ≤ (D_val : ℝ) * b ∧ (D_val : ℝ) * b ≤ bh)
    (ht : treeCheck al ah bl bh t = true) :
    ∃ (al' ah' bl' bh' wl wh u v : ℤ) (top : Fin 6) (ncut : ℕ),
      ((al' : ℝ) ≤ (D_val : ℝ) * a ∧ (D_val : ℝ) * a ≤ ah') ∧
      ((bl' : ℝ) ≤ (D_val : ℝ) * b ∧ (D_val : ℝ) * b ≤ bh') ∧
      leafOK al' ah' bl' bh' wl wh u v top ncut = true := by
  induction t generalizing al ah bl bh with
  | leaf _ _ _ _ wl wh u v top ncut =>
    simp only [treeCheck, Bool.and_eq_true, beq_iff_eq] at ht
    rcases ht with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hok⟩
    exact ⟨al, ah, bl, bh, wl, wh, u, v, top, ncut, ha, hb, hok⟩
  | splitA m lo hi ihLo ihHi =>
    simp only [treeCheck, Bool.and_eq_true] at ht
    by_cases hm : (D_val : ℝ) * a ≤ m
    · exact ihLo al m bl bh ⟨ha.1, hm⟩ hb ht.1.2
    · exact ihHi m ah bl bh ⟨le_of_not_ge hm, ha.2⟩ hb ht.2
  | splitB m lo hi ihLo ihHi =>
    simp only [treeCheck, Bool.and_eq_true] at ht
    by_cases hm : (D_val : ℝ) * b ≤ m
    · exact ihLo al ah bl m ha ⟨hb.1, hm⟩ ht.1.2
    · exact ihHi al ah m bh ha ⟨le_of_not_ge hm, hb.2⟩ ht.2

private lemma sum6_fin (f : Fin 6 → ℝ) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_six, add_assoc]

private lemma pow_le_step {clV ebV : V6 ℤ} {C b : Fin 6 → ℝ}
    (hC : ∀ i, (clV.get i : ℝ) ≤ (S_val : ℝ) * C i)
    (heb0 : ∀ i, 0 ≤ ebV.get i)
    (heb : ∀ i, if 0 ≤ clV.get i then (ebV.get i : ℝ) ≤ (S_val : ℝ) * b i else (S_val : ℝ) * b i ≤ (ebV.get i : ℝ))
    {top : Fin 6} {ncut : ℕ}
    (hb_pos : ∀ i, 0 < b i) (hCtop : 0 < clV.get top)
    (htop_dom : ∀ i, clV.get i < 0 → (ebV.get i : ℝ) ≤ (ebV.get top : ℝ))
    (n : ℕ) (pV : V6 ℤ) (hp0 : ∀ i, 0 ≤ pV.get i)
    (hp : ∀ i, if 0 ≤ clV.get i then (pV.get i : ℝ) ≤ (S_val : ℝ) * b i ^ n else (S_val : ℝ) * b i ^ n ≤ (pV.get i : ℝ))
    (hchk : checkPows clV ebV top ncut pV = true) (hn1 : 1 ≤ n) :
    ∀ k : ℕ, n ≤ k → 0 < ∑ i : Fin 6, C i * b i ^ k := by
  have hSR : (0 : ℝ) < S_val := by exact_mod_cast S_pos
  induction ncut generalizing n pV with
  | zero => simp [checkPows] at hchk
  | succ fuel ih =>
    have hsum_of_tot : 0 < sum6V clV pV → 0 < ∑ i : Fin 6, C i * b i ^ n := by
      intro htot
      have h1 : 0 < ∑ i : Fin 6, (clV.get i : ℝ) * (pV.get i : ℝ) := by
        have : (0 : ℝ) < sum6V clV pV := by exact_mod_cast htot
        unfold sum6V at this; push_cast at this; rw [sum6_fin]
        simp only [V6.get]; linarith
      have h2 : ∑ i : Fin 6, (clV.get i : ℝ) * (pV.get i : ℝ) ≤ (S_val : ℝ) ^ 2 * ∑ i : Fin 6, C i * b i ^ n := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        by_cases hci : 0 ≤ clV.get i
        · have hciR : (0 : ℝ) ≤ clV.get i := by exact_mod_cast hci
          have hpR : (0 : ℝ) ≤ pV.get i := by exact_mod_cast hp0 i
          have hpi := hp i; simp only [hci, ↓reduceIte] at hpi
          have hbi : 0 ≤ b i ^ n := (pow_pos (hb_pos i) n).le
          have hCi : 0 ≤ C i := by nlinarith [hC i, hciR, hSR]
          calc (clV.get i : ℝ) * (pV.get i : ℝ) ≤ (clV.get i : ℝ) * ((S_val : ℝ) * b i ^ n) := mul_le_mul_of_nonneg_left hpi hciR
            _ ≤ ((S_val : ℝ) * C i) * ((S_val : ℝ) * b i ^ n) := mul_le_mul_of_nonneg_right (hC i) (mul_nonneg hSR.le hbi)
            _ = (S_val : ℝ) ^ 2 * (C i * b i ^ n) := by ring
        · have hpi := hp i; simp only [hci, ↓reduceIte] at hpi
          have hciR : (clV.get i : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hci)
          have hbi : 0 ≤ (S_val : ℝ) * b i ^ n := mul_nonneg hSR.le (pow_pos (hb_pos i) n).le
          calc (clV.get i : ℝ) * (pV.get i : ℝ) ≤ (clV.get i : ℝ) * ((S_val : ℝ) * b i ^ n) := mul_le_mul_of_nonpos_left hpi hciR
            _ ≤ ((S_val : ℝ) * C i) * ((S_val : ℝ) * b i ^ n) := mul_le_mul_of_nonneg_right (hC i) hbi
            _ = (S_val : ℝ) ^ 2 * (C i * b i ^ n) := by ring
      have : 0 < (S_val : ℝ) ^ 2 * ∑ i : Fin 6, C i * b i ^ n := lt_of_lt_of_le h1 h2
      exact (mul_pos_iff_of_pos_left (by positivity)).mp this
    dsimp only [checkPows] at hchk
    split_ifs at hchk with htot hcut
    · have hsum_n := hsum_of_tot htot
      have hCtop_pos : 0 < C top := by
        have : (0 : ℝ) < clV.get top := by exact_mod_cast hCtop
        nlinarith [hC top, hSR]
      have htop_ge_neg : ∀ i, clV.get i < 0 → b i ≤ b top := by
        intro i hci
        have hneg : ¬ (0 ≤ clV.get i) := not_le.mpr hci
        have hbi := heb i; simp only [hneg, ↓reduceIte] at hbi
        have hbt := heb top; simp only [hCtop.le, ↓reduceIte] at hbt
        have hdom : (ebV.get i : ℝ) ≤ (ebV.get top : ℝ) := htop_dom i hci
        nlinarith [hSR]
      have hneg_dom : ∑ i : Fin 6, (if clV.get i < 0 then max 0 (-C i) else 0) * b i ^ n < C top * b top ^ n := by
        have hnegZ : ((negSum6 clV pV : ℤ) : ℝ) < (clV.get top : ℝ) * (pV.get top : ℝ) := by exact_mod_cast hcut
        have hneg_le : (S_val : ℝ) ^ 2 * ∑ i : Fin 6, (if clV.get i < 0 then max 0 (-C i) else 0) * b i ^ n ≤ (negSum6 clV pV : ℝ) := by
          have hns_eq : (negSum6 clV pV : ℝ) = ∑ i : Fin 6, (if clV.get i < 0 then (-clV.get i : ℝ) * (pV.get i : ℝ) else 0) := by
            unfold negSum6
            simp only [sum6_fin, V6.get, Int.cast_add, Int.cast_ite, Int.cast_mul, Int.cast_neg, Int.cast_zero, neg_mul, add_assoc]
          rw [hns_eq, Finset.mul_sum, sum6_fin, sum6_fin]
          have hterm : ∀ i : Fin 6, (S_val : ℝ) ^ 2 * ((if clV.get i < 0 then max 0 (-C i) else 0) * b i ^ n) ≤
              if clV.get i < 0 then (-clV.get i : ℝ) * (pV.get i : ℝ) else 0 := by
            intro i
            by_cases hci : clV.get i < 0
            · have hneg : ¬ (0 ≤ clV.get i) := not_le.mpr hci
              have hpi := hp i; simp only [hneg, ↓reduceIte] at hpi
              have hm1 : max 0 (-C i) * (S_val : ℝ) ≤ (-clV.get i : ℝ) := by
                have hciR : (clV.get i : ℝ) < 0 := by exact_mod_cast hci
                rcases max_choice (0 : ℝ) (-C i) with hm | hm
                · rw [hm, zero_mul]; linarith
                · rw [hm]; linarith [hC i]
              have hcl0 : (0 : ℝ) ≤ (-clV.get i : ℝ) := by
                have : (clV.get i : ℝ) < 0 := by exact_mod_cast hci
                linarith
              calc (S_val : ℝ) ^ 2 * ((if clV.get i < 0 then max 0 (-C i) else 0) * b i ^ n)
                  = (max 0 (-C i) * (S_val : ℝ)) * ((S_val : ℝ) * b i ^ n) := by simp only [hci, ↓reduceIte]; ring
                _ ≤ (-clV.get i : ℝ) * ((S_val : ℝ) * b i ^ n) :=
                    mul_le_mul_of_nonneg_right hm1 (mul_nonneg hSR.le (pow_pos (hb_pos i) n).le)
                _ ≤ (-clV.get i : ℝ) * (pV.get i : ℝ) := mul_le_mul_of_nonneg_left hpi hcl0
                _ = if clV.get i < 0 then (-clV.get i : ℝ) * (pV.get i : ℝ) else 0 := by simp only [hci, ↓reduceIte]
            · simp only [hci, ↓reduceIte, zero_mul, mul_zero, le_refl]
          have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2
          have t3 := hterm 3; have t4 := hterm 4; have t5 := hterm 5
          linarith only [t0, t1, t2, t3, t4, t5]
        have htop_le : (clV.get top : ℝ) * (pV.get top : ℝ) ≤ (S_val : ℝ) ^ 2 * (C top * b top ^ n) := by
          have hpt := hp top; simp only [hCtop.le, ↓reduceIte] at hpt
          have hclt : (0 : ℝ) ≤ clV.get top := by exact_mod_cast hCtop.le
          have hbi : 0 ≤ (S_val : ℝ) * b top ^ n := mul_nonneg hSR.le (pow_pos (hb_pos top) n).le
          calc (clV.get top : ℝ) * (pV.get top : ℝ) ≤ (clV.get top : ℝ) * ((S_val : ℝ) * b top ^ n) := mul_le_mul_of_nonneg_left hpt hclt
            _ ≤ ((S_val : ℝ) * C top) * ((S_val : ℝ) * b top ^ n) := mul_le_mul_of_nonneg_right (hC top) hbi
            _ = (S_val : ℝ) ^ 2 * (C top * b top ^ n) := by ring
        have hS2 : (0 : ℝ) < (S_val : ℝ) ^ 2 := by positivity
        exact (mul_lt_mul_iff_right₀ hS2).mp (lt_of_le_of_lt hneg_le (lt_of_lt_of_le hnegZ htop_le))
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hgt
      · exact hsum_n
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        have hb_top_nn : 0 ≤ b top := (hb_pos top).le
        have hneg_d : ∑ i : Fin 6, (if clV.get i < 0 then max 0 (-C i) else 0) * b i ^ (n + d) ≤
            (∑ i : Fin 6, (if clV.get i < 0 then max 0 (-C i) else 0) * b i ^ n) * b top ^ d := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hci : clV.get i < 0
          · simp only [hci, ↓reduceIte]
            rw [pow_add, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb_pos i).le (htop_ge_neg i hci) d) (pow_pos (hb_pos i) n).le
          · simp [hci]
        have hlt_top : ∑ i : Fin 6, (if clV.get i < 0 then max 0 (-C i) else 0) * b i ^ (n + d) < C top * b top ^ (n + d) := by
          have := mul_lt_mul_of_pos_right hneg_dom (pow_pos (hb_pos top) d)
          rw [mul_assoc, ← pow_add] at this
          exact lt_of_le_of_lt hneg_d this
        have h_erase : ∑ i ∈ Finset.univ.erase top, -(if clV.get i < 0 then max 0 (-C i) else 0) * b i ^ (n + d) ≤
            ∑ i ∈ Finset.univ.erase top, C i * b i ^ (n + d) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hci : clV.get i < 0
          · simp only [hci, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right (by linarith [le_max_right (0 : ℝ) (-C i)]) (pow_pos (hb_pos i) (n + d)).le
          · simp only [hci, ↓reduceIte, neg_zero, zero_mul]
            have h0c : (0 : ℝ) ≤ clV.get i := by exact_mod_cast (not_lt.mp hci)
            have hCi : 0 ≤ C i := by nlinarith [hC i, h0c, hSR]
            exact mul_nonneg hCi (pow_pos (hb_pos i) (n + d)).le
        have htop_zero : (if clV.get top < 0 then max 0 (-C top) else 0) * b top ^ (n + d) = 0 := by
          have hnt : ¬ (clV.get top < 0) := by omega
          simp [hnt]
        have hsum_split : ∑ i : Fin 6, C i * b i ^ (n + d) =
            C top * b top ^ (n + d) + ∑ i ∈ Finset.univ.erase top, C i * b i ^ (n + d) :=
          (Finset.add_sum_erase Finset.univ (fun i => C i * b i ^ (n + d)) (Finset.mem_univ top)).symm
        have hneg_split : ∑ i : Fin 6, (if clV.get i < 0 then max 0 (-C i) else 0) * b i ^ (n + d) =
            ∑ i ∈ Finset.univ.erase top, (if clV.get i < 0 then max 0 (-C i) else 0) * b i ^ (n + d) := by
          have hs := (Finset.add_sum_erase Finset.univ (fun i => (if clV.get i < 0 then max 0 (-C i) else 0) * b i ^ (n + d)) (Finset.mem_univ top)).symm
          rw [htop_zero, zero_add] at hs; exact hs
        rw [hsum_split]
        have h_neg' : - ∑ i ∈ Finset.univ.erase top, (if clV.get i < 0 then max 0 (-C i) else 0) * b i ^ (n + d) =
            ∑ i ∈ Finset.univ.erase top, -(if clV.get i < 0 then max 0 (-C i) else 0) * b i ^ (n + d) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hneg_split] at hlt_top
        linarith
    · let p' : V6 ℤ := V6.zipWith (fun c pv => if 0 ≤ c then idivDn (pv.1 * pv.2) S_val else idivUp (pv.1 * pv.2) S_val) clV (V6.zipWith Prod.mk pV ebV)
      have hp'get : ∀ i, p'.get i = if 0 ≤ clV.get i then idivDn (pV.get i * ebV.get i) S_val else idivUp (pV.get i * ebV.get i) S_val := fun i => by
        simp [p', V6.get_zip]
      have hp'0 : ∀ i, 0 ≤ p'.get i := by
        intro i; rw [hp'get i]
        by_cases hci : 0 ≤ clV.get i
        · simp only [hci, ↓reduceIte]; exact idivDn_nonneg _ _ (mul_nonneg (hp0 i) (heb0 i))
        · simp only [hci, ↓reduceIte]
          have hup := le_idivUp_mul (pV.get i * ebV.get i) S_val S_pos
          have hmul : 0 ≤ pV.get i * ebV.get i := mul_nonneg (hp0 i) (heb0 i)
          nlinarith [S_pos]
      have hp' : ∀ i, if 0 ≤ clV.get i then (p'.get i : ℝ) ≤ (S_val : ℝ) * b i ^ (n + 1) else (S_val : ℝ) * b i ^ (n + 1) ≤ (p'.get i : ℝ) := by
        intro i; rw [hp'get i]
        by_cases hci : 0 ≤ clV.get i
        · simp only [hci, ↓reduceIte]
          have hpi := hp i; simp only [hci, ↓reduceIte] at hpi
          have hbi := heb i; simp only [hci, ↓reduceIte] at hbi
          have hdn : ((idivDn (pV.get i * ebV.get i) S_val : ℤ) : ℝ) * S_val ≤ (pV.get i : ℝ) * (ebV.get i : ℝ) := by
            exact_mod_cast idivDn_mul_le (pV.get i * ebV.get i) S_val S_pos
          have hmul : (pV.get i : ℝ) * (ebV.get i : ℝ) ≤ ((S_val : ℝ) * b i ^ n) * ((S_val : ℝ) * b i) :=
            mul_le_mul hpi hbi (by exact_mod_cast heb0 i) (mul_nonneg hSR.le (pow_pos (hb_pos i) n).le)
          have hrw : ((S_val : ℝ) * b i ^ n) * ((S_val : ℝ) * b i) = ((S_val : ℝ) * b i ^ (n + 1)) * S_val := by
            rw [pow_succ]; ring
          rw [hrw] at hmul
          exact le_of_mul_le_mul_right (le_trans hdn hmul) hSR
        · simp only [hci, ↓reduceIte]
          have hpi := hp i; simp only [hci, ↓reduceIte] at hpi
          have hbi := heb i; simp only [hci, ↓reduceIte] at hbi
          have hup : (pV.get i : ℝ) * (ebV.get i : ℝ) ≤ ((idivUp (pV.get i * ebV.get i) S_val : ℤ) : ℝ) * S_val := by
            exact_mod_cast le_idivUp_mul (pV.get i * ebV.get i) S_val S_pos
          have hmul : ((S_val : ℝ) * b i ^ n) * ((S_val : ℝ) * b i) ≤ (pV.get i : ℝ) * (ebV.get i : ℝ) :=
            mul_le_mul hpi hbi (mul_nonneg hSR.le (hb_pos i).le) (by exact_mod_cast hp0 i)
          have hrw : ((S_val : ℝ) * b i ^ n) * ((S_val : ℝ) * b i) = ((S_val : ℝ) * b i ^ (n + 1)) * S_val := by
            rw [pow_succ]; ring
          rw [hrw] at hmul
          exact le_of_mul_le_mul_right (le_trans hmul hup) hSR
      change checkPows clV ebV top fuel p' = true at hchk
      have htail := ih (n + 1) p' hp'0 hp' hchk (by omega)
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hgt
      · exact hsum_of_tot htot
      · exact htail k (by omega)

private lemma inIV_eq {iv : IV} {x y : ℝ} (h : InIV iv x) (hxy : x = y) : InIV iv y := by
  simpa only [hxy] using h

private lemma leaf_sound {al ah bl bh wl wh u v : ℤ} {top : Fin 6} {ncut : ℕ} {a b : ℝ}
    (ha : (al : ℝ) ≤ (D_val : ℝ) * a ∧ (D_val : ℝ) * a ≤ ah)
    (hb : (bl : ℝ) ≤ (D_val : ℝ) * b ∧ (D_val : ℝ) * b ≤ bh)
    (hok : leafOK al ah bl bh wl wh u v top ncut = true) :
    let w := Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)
    let A := a * (1 - b ^ 2) / w
    let B := b * (1 - a ^ 2) / w
    let bVec : Fin 6 → ℝ := ![1 + a, 1 - b, (1 + 3 * a ^ 2) / 2, (1 + 3 * b ^ 2) / 2, 1 - a * b + w / 2, 1 - a * b - w]
    let C : Fin 6 → ℝ := ![(u : ℝ), -(v : ℝ), (u : ℝ) * (3 * a), (v : ℝ) * (3 * b),
      (u : ℝ) * (-2 * b - A) + (v : ℝ) * (-2 * a - B), (u : ℝ) * (-b + A) + (v : ℝ) * (-a + B)]
    (∀ i : Fin 6, 0 < bVec i ∧ bVec i < 2) ∧
    0 ≤ ((u : ℝ) - v) * (1 + 3 * a - 3 * b) ∧
    ∀ k : ℕ, 1 ≤ k → 0 < ∑ i : Fin 6, C i * bVec i ^ k := by
  intro w A B bVec C
  unfold leafOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨hw_ok, hb_ok⟩, hz_ok⟩, htop_ok⟩, hchk⟩
  rcases hw_ok with ⟨⟨⟨⟨⟨⟨⟨hal0, hahD⟩, hbl0⟩, hbhD⟩, hwl0⟩, hwlh⟩, hwlo⟩, hwhi⟩
  have hDR : (0 : ℝ) < D_val := by exact_mod_cast D_pos
  have hSR : (0 : ℝ) < S_val := by exact_mod_cast S_pos
  have ha_rat : InIV ((iRat al D_val).1, (iRat ah D_val).2) a := by
    have hl := inIV_iRat al D_val D_pos; have hr := inIV_iRat ah D_val D_pos
    exact ⟨le_trans hl.1 (mul_le_mul_of_nonneg_left ((div_le_iff₀ hDR).mpr (by linarith [ha.1])) hSR.le),
      le_trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hDR).mpr (by linarith [ha.2])) hSR.le) hr.2⟩
  have hb_rat : InIV ((iRat bl D_val).1, (iRat bh D_val).2) b := by
    have hl := inIV_iRat bl D_val D_pos; have hr := inIV_iRat bh D_val D_pos
    exact ⟨le_trans hl.1 (mul_le_mul_of_nonneg_left ((div_le_iff₀ hDR).mpr (by linarith [hb.1])) hSR.le),
      le_trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hDR).mpr (by linarith [hb.2])) hSR.le) hr.2⟩
  have hw_iv := w_box_inIV hal0 (by omega) ha hbl0 (by omega) hb hwl0 hwlh hwlo hwhi
  have hone : InIV (iRat 1 1) (1 : ℝ) := by simpa using inIV_iRat 1 1 (by decide)
  have htwo : InIV (iRat 2 1) (2 : ℝ) := by simpa using inIV_iRat 2 1 (by decide)
  have h0iv : InIV ((0 : ℤ), (0 : ℤ)) (0 : ℝ) := by constructor <;> simp
  have hab_iv := inIV_iMul ha_rat hb_rat
  have homa_iv := inIV_iSub hone (inIV_iSq ha_rat)
  have homb_iv := inIV_iSub hone (inIV_iSq hb_rat)
  have hA_iv : InIV (iDivPos (iMul ((iRat al D_val).1, (iRat ah D_val).2) (iSub (iRat 1 1) (iSq ((iRat bl D_val).1, (iRat bh D_val).2)))) (wl, wh)) A :=
    inIV_iDivPos hwl0 (inIV_iMul ha_rat homb_iv) hw_iv
  have hB_iv : InIV (iDivPos (iMul ((iRat bl D_val).1, (iRat bh D_val).2) (iSub (iRat 1 1) (iSq ((iRat al D_val).1, (iRat ah D_val).2)))) (wl, wh)) B :=
    inIV_iDivPos hwl0 (inIV_iMul hb_rat homa_iv) hw_iv
  have hhw_iv : InIV (idivDn wl 2, idivUp wh 2) (w / 2) := by
    have h2Z : (0 : ℤ) < 2 := by decide
    have hdn : ((idivDn wl 2 * 2 : ℤ) : ℝ) ≤ (wl : ℝ) := by exact_mod_cast idivDn_mul_le wl 2 h2Z
    have hup : (wh : ℝ) ≤ ((idivUp wh 2 * 2 : ℤ) : ℝ) := by exact_mod_cast le_idivUp_mul wh 2 h2Z
    push_cast at hdn hup
    constructor <;> [linarith [hw_iv.1]; linarith [hw_iv.2]]
  have htwo1 : (0 : ℤ) < (iRat 2 1).1 := by
    unfold iRat idivDn S_val; decide
  let bsV := mkBs al ah bl bh wl wh
  let dxV := mkDx al ah bl bh wl wh
  let dyV := mkDy al ah bl bh wl wh
  let clV := mkCl al ah bl bh wl wh u v
  let ebV := mkEb clV bsV
  have hbs_iv : ∀ i : Fin 6, InIV (bsV.get i) (bVec i) := by
    intro i; fin_cases i <;> simp [bsV, mkBs, V6.get, bVec]
    · exact inIV_iAdd hone ha_rat
    · exact inIV_iSub hone hb_rat
    · refine inIV_iDivPos htwo1 (inIV_iAdd hone ?_) htwo
      refine inIV_eq (inIV_iScale (k := 3) (inIV_iSq ha_rat)) ?_; push_cast; ring
    · refine inIV_iDivPos htwo1 (inIV_iAdd hone ?_) htwo
      refine inIV_eq (inIV_iScale (k := 3) (inIV_iSq hb_rat)) ?_; push_cast; ring
    · refine inIV_eq (inIV_iSub (inIV_iAdd hone hhw_iv) hab_iv) ?_; dsimp only [w]; ring
    · refine inIV_eq (inIV_iSub (inIV_iSub hone hw_iv) hab_iv) ?_; dsimp only [w]; ring
  let dxR : Fin 6 → ℝ := ![1, 0, 3 * a, 0, -2 * b - A, -b + A]
  let dyR : Fin 6 → ℝ := ![0, -1, 0, 3 * b, -2 * a - B, -a + B]
  have hdx_iv : ∀ i : Fin 6, InIV (dxV.get i) (dxR i) := by
    intro i; fin_cases i <;> simp [dxV, mkDx, V6.get, dxR]
    · exact hone
    · exact h0iv
    · refine inIV_eq (inIV_iScale (k := 3) ha_rat) ?_; push_cast; ring
    · exact h0iv
    · have h2b : InIV (iScale 2 ((iRat bl D_val).1, (iRat bh D_val).2)) (2 * b) := by
        refine inIV_eq (inIV_iScale (k := 2) hb_rat) ?_; push_cast; ring
      refine inIV_eq (inIV_iSub (inIV_iNeg h2b) hA_iv) ?_; ring
    · exact inIV_iAdd (inIV_iNeg hb_rat) hA_iv
  have hdy_iv : ∀ i : Fin 6, InIV (dyV.get i) (dyR i) := by
    intro i; fin_cases i <;> simp [dyV, mkDy, V6.get, dyR]
    · exact h0iv
    · exact inIV_iNeg hone
    · exact h0iv
    · refine inIV_eq (inIV_iScale (k := 3) hb_rat) ?_; push_cast; ring
    · have h2a : InIV (iScale 2 ((iRat al D_val).1, (iRat ah D_val).2)) (2 * a) := by
        refine inIV_eq (inIV_iScale (k := 2) ha_rat) ?_; push_cast; ring
      refine inIV_eq (inIV_iSub (inIV_iNeg h2a) hB_iv) ?_; ring
    · exact inIV_iAdd (inIV_iNeg ha_rat) hB_iv
  have hcl_def : ∀ i : Fin 6, clV.get i = (iAdd (iScale u (dxV.get i)) (iScale v (dyV.get i))).1 := fun i => by
    simp only [clV, mkCl, dxV, dyV, V6.get_zip]
  have hC : ∀ i : Fin 6, (clV.get i : ℝ) ≤ (S_val : ℝ) * C i := by
    intro i
    have hiv := inIV_iAdd (inIV_iScale (k := u) (hdx_iv i)) (inIV_iScale (k := v) (hdy_iv i))
    have hCi : C i = (u : ℝ) * dxR i + (v : ℝ) * dyR i := by
      fin_cases i <;> simp [C, dxR, dyR]
    rw [hcl_def i]; simpa [hCi] using hiv.1
  have hb_all := V6.all_eq hb_ok
  have hb_pos : ∀ i : Fin 6, 0 < bVec i ∧ bVec i < 2 := by
    intro i
    have hbi := hb_all i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbi
    have hi := hbs_iv i
    have h1 : (0 : ℝ) < S_val * bVec i := by
      have : (0 : ℝ) < ((bsV.get i).1 : ℝ) := by exact_mod_cast (hbi.1 : 0 < (bsV.get i).1)
      linarith [hi.1]
    have h2 : S_val * bVec i < 2 * (S_val : ℝ) := by
      have : ((bsV.get i).2 : ℝ) < 2 * (S_val : ℝ) := by exact_mod_cast (hbi.2 : (bsV.get i).2 < 2 * S_val)
      linarith [hi.2]
    exact ⟨(mul_pos_iff_of_pos_left hSR).mp h1, by nlinarith [hSR]⟩
  have hz : 0 ≤ ((u : ℝ) - v) * (1 + 3 * a - 3 * b) := by
    rcases lt_trichotomy u v with huv | rfl | huv
    · have hnot : ¬ (u > v) := by omega
      simp only [hnot, ↓reduceIte, huv] at hz_ok
      have hZ : (D_val : ℝ) + 3 * ah - 3 * bl ≤ 0 := by exact_mod_cast hz_ok
      have hDlin : (D_val : ℝ) * (1 + 3 * a - 3 * b) ≤ 0 := by linarith [ha.2, hb.1]
      have hlin : 1 + 3 * a - 3 * b ≤ 0 := nonpos_of_mul_nonpos_right hDlin hDR
      have huvR : (u : ℝ) - v ≤ 0 := by exact_mod_cast (show u - v ≤ 0 by omega)
      exact mul_nonneg_of_nonpos_of_nonpos huvR hlin
    · simp
    · simp only [huv, ↓reduceIte] at hz_ok
      have hZ : (0 : ℝ) ≤ D_val + 3 * al - 3 * bh := by exact_mod_cast hz_ok
      have hDlin : 0 ≤ (D_val : ℝ) * (1 + 3 * a - 3 * b) := by linarith [ha.1, hb.2]
      have hlin : 0 ≤ 1 + 3 * a - 3 * b := nonneg_of_mul_nonneg_right hDlin hDR
      have huvR : (0 : ℝ) ≤ (u : ℝ) - v := by exact_mod_cast (show 0 ≤ u - v by omega)
      exact mul_nonneg huvR hlin
  have heb_def : ∀ i : Fin 6, ebV.get i = if 0 ≤ clV.get i then (bsV.get i).1 else (bsV.get i).2 := fun i => by
    simp only [ebV, mkEb, V6.get_zip]
  have heb0 : ∀ i, 0 ≤ ebV.get i := by
    intro i
    have hbi := hb_all i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbi
    have hbi' := hbs_iv i
    have h12 : (bsV.get i).1 ≤ (bsV.get i).2 := by
      exact_mod_cast le_trans hbi'.1 hbi'.2
    rw [heb_def i]
    by_cases hci : 0 ≤ clV.get i
    · simp only [hci, ↓reduceIte]; exact le_of_lt hbi.1
    · simp only [hci, ↓reduceIte]; exact le_trans (le_of_lt hbi.1) h12
  have heb : ∀ i, if 0 ≤ clV.get i then (ebV.get i : ℝ) ≤ (S_val : ℝ) * bVec i else (S_val : ℝ) * bVec i ≤ (ebV.get i : ℝ) := by
    intro i
    have hi := hbs_iv i
    rw [heb_def i]
    by_cases hci : 0 ≤ clV.get i
    · simp only [hci, ↓reduceIte]; exact hi.1
    · simp only [hci, ↓reduceIte]; exact hi.2
  rcases htop_ok with ⟨hctop, hdom⟩
  change checkPows clV ebV top ncut ebV = true at hchk
  have hdom_all := V6.all_eq hdom
  refine ⟨hb_pos, hz, ?_⟩
  exact pow_le_step hC heb0 heb (fun i => (hb_pos i).1) hctop
    (fun i hci => by
      have hd := hdom_all i
      simp only [V6.get_zip, decide_eq_true_eq] at hd
      dsimp only [clV, ebV] at hci ⊢
      simp only [hci, ↓reduceIte] at hd
      exact_mod_cast hd)
    1 ebV heb0 (fun i => by simpa [pow_one] using heb i) hchk le_rfl

private lemma differentiableAt_of_spectrum {f : ℝ → ℝ} (hf : Spectrum f) {t : ℝ} (ht : t < 1) :
    DifferentiableAt ℝ f t := by
  rcases hf with ⟨V, hV, c, hfc⟩
  have hd : 0 < 2 - 2 * t := by linarith
  have hVd : HasDerivAt V (deriv V (2 - 2 * t)) (2 - 2 * t) := (hV.2 0 _ hd).1.hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ => 2 - 2 * s) (-2) t := by
    simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul 2)
  have hc : HasDerivAt (fun s : ℝ => V (2 - 2 * s) + c) (deriv V (2 - 2 * t) * (-2)) t :=
    (hVd.comp t hlin).add_const c
  have hev : (fun s => V (2 - 2 * s) + c) =ᶠ[nhds t] f :=
    (eventually_lt_nhds ht).mono fun s hs => (hfc s hs).symm
  exact (hc.congr_of_eventuallyEq hev.symm).differentiableAt

private lemma hd_eq {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt f f' x)
    (hf : ∀ y, g y = f y) (hd : f' = g') : HasDerivAt g g' x :=
  (h.congr_deriv hd).congr_of_eventuallyEq (Filter.Eventually.of_forall hf)

private lemma hd_pt {f : ℝ → ℝ} {f' x y : ℝ} (h : HasDerivAt f f' x) (hxy : x = y) :
    HasDerivAt f f' y := by
  subst hxy; exact h

private lemma my_hasDerivAt_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hx0 : Real.sqrt x + Real.sqrt x ≠ 0 := (add_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hx)).ne'
  have hlim : Filter.Tendsto (fun y : ℝ => (Real.sqrt y + Real.sqrt x)⁻¹) (nhdsWithin x {x}ᶜ) (nhds (1 / (2 * Real.sqrt x))) := by
    have hcont : Filter.Tendsto (fun y : ℝ => (Real.sqrt y + Real.sqrt x)⁻¹) (nhds x) (nhds (Real.sqrt x + Real.sqrt x)⁻¹) :=
      ((Real.continuous_sqrt.continuousAt.add continuousAt_const).inv₀ hx0).tendsto
    rw [show Real.sqrt x + Real.sqrt x = 2 * Real.sqrt x by ring] at hcont
    rw [one_div]
    exact hcont.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hx), self_mem_nhdsWithin] with y hy hne
  have hxy : y - x ≠ 0 := sub_ne_zero.mpr hne
  have hpos : (Real.sqrt y + Real.sqrt x) ≠ 0 := (add_pos (Real.sqrt_pos.mpr hy) (Real.sqrt_pos.mpr hx)).ne'
  rw [slope_def_field]
  field_simp [hxy, hpos]
  nlinarith [Real.sq_sqrt hy.le, Real.sq_sqrt hx.le]

private lemma ringEnergy_deriv_sums {f : ℝ → ℝ} (hf : Spectrum f) {a b : ℝ}
    (ha_pos : 0 ≤ a ∧ a < 1) (hb_pos : 0 ≤ b ∧ b < 1)
    (hb_range : ∀ i : Fin 6, 0 < ![1 + a, 1 - b, (1 + 3 * a ^ 2) / 2, (1 + 3 * b ^ 2) / 2,
      1 - a * b + Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) / 2,
      1 - a * b - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)] i ∧
      ![1 + a, 1 - b, (1 + 3 * a ^ 2) / 2, (1 + 3 * b ^ 2) / 2,
      1 - a * b + Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) / 2,
      1 - a * b - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)] i < 2)
    (hstat : ringStationary f a b) :
    let w := Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)
    let A := a * (1 - b ^ 2) / w
    let B := b * (1 - a ^ 2) / w
    let bVec : Fin 6 → ℝ := ![1 + a, 1 - b, (1 + 3 * a ^ 2) / 2, (1 + 3 * b ^ 2) / 2, 1 - a * b + w / 2, 1 - a * b - w]
    (deriv f (bVec 0 - 1) + 3 * a * deriv f (bVec 2 - 1) + (-2 * b - A) * deriv f (bVec 4 - 1) + (-b + A) * deriv f (bVec 5 - 1) = 0) ∧
    ((-1) * deriv f (bVec 1 - 1) + 3 * b * deriv f (bVec 3 - 1) + (-2 * a - B) * deriv f (bVec 4 - 1) + (-a + B) * deriv f (bVec 5 - 1) = 0) := by
  intro w A B bVec
  have h1a : 0 < 1 - a ^ 2 := by nlinarith [ha_pos.1, ha_pos.2]
  have h1b : 0 < 1 - b ^ 2 := by nlinarith [hb_pos.1, hb_pos.2]
  have hwa : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.mpr h1a
  have hwb : 0 < Real.sqrt (1 - b ^ 2) := Real.sqrt_pos.mpr h1b
  have hw_pos : 0 < w := mul_pos hwa hwb
  have hd : ∀ i : Fin 6, HasDerivAt f (deriv f (bVec i - 1)) (bVec i - 1) := fun i =>
    (differentiableAt_of_spectrum hf (by linarith [(hb_range i).2])).hasDerivAt
  have hwx : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - b ^ 2)) (-A) a := by
    have hsq0 := (hasDerivAt_const a (1 : ℝ)).fun_sub ((hasDerivAt_id a).fun_mul (hasDerivAt_id a))
    have hsq : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * a) a := by
      refine hd_eq hsq0 ?_ ?_
      · intro x; simp only [id_eq]; ring
      · simp only [id_eq]; ring
    have hrt := ((my_hasDerivAt_sqrt h1a).comp a hsq).mul_const (Real.sqrt (1 - b ^ 2))
    refine hd_eq hrt (fun _ => rfl) ?_
    simp only [A, w]; field_simp [hwa.ne', hwb.ne']; rw [Real.sq_sqrt h1b.le]
  have hwy : HasDerivAt (fun y : ℝ => Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - (-y) ^ 2)) (-B) b := by
    have hneg : HasDerivAt (fun y : ℝ => -y) (-1) b := (hasDerivAt_id b).fun_neg
    have hsq0 := (hasDerivAt_const b (1 : ℝ)).fun_sub (hneg.fun_mul hneg)
    have hsq : HasDerivAt (fun y : ℝ => 1 - (-y) ^ 2) (-2 * b) b := by
      refine hd_eq hsq0 ?_ ?_
      · intro y; ring
      · ring
    have hrt := ((my_hasDerivAt_sqrt (by simpa using h1b)).comp b hsq).const_mul (Real.sqrt (1 - a ^ 2))
    refine hd_eq hrt (fun _ => rfl) ?_
    simp only [B, w, neg_sq]; field_simp [hwa.ne', hwb.ne']; rw [Real.sq_sqrt h1a.le]
  have hrx : HasDerivAt (fun x : ℝ => ringEnergy f x (-b))
      (3 * (deriv f (bVec 0 - 1) + 3 * a * deriv f (bVec 2 - 1) +
        (-2 * b - A) * deriv f (bVec 4 - 1) + (-b + A) * deriv f (bVec 5 - 1))) a := by
    have h0 : HasDerivAt f (deriv f (bVec 0 - 1)) a :=
      hd_pt (hd 0) (by simp [bVec])
    have hf0 := h0.comp a (hasDerivAt_id a)
    have h2 : HasDerivAt (fun x : ℝ => f ((3 * x ^ 2 - 1) / 2)) (deriv f (bVec 2 - 1) * (3 * a)) a := by
      have harg0 := (((hasDerivAt_id a).fun_mul (hasDerivAt_id a)).const_mul 3).sub_const 1 |>.div_const 2
      have harg : HasDerivAt (fun x : ℝ => (3 * x ^ 2 - 1) / 2) (3 * a) a := by
        refine hd_eq harg0 ?_ ?_
        · intro x; simp only [id_eq]; ring
        · simp only [id_eq]; ring
      exact HasDerivAt.comp a (hd_pt (hd 2) (by simp [bVec]; ring)) harg
    have h4 : HasDerivAt (fun x : ℝ => 2 * f (x * (-b) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (-b) ^ 2) / 2))
        (2 * (deriv f (bVec 4 - 1) * (-b + (-A) / 2))) a := by
      have harg0 := ((hasDerivAt_id a).mul_const (-b)).fun_add (hwx.div_const 2)
      have harg : HasDerivAt (fun x : ℝ => x * (-b) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (-b) ^ 2) / 2)
          (-b + (-A) / 2) a := by
        refine hd_eq harg0 ?_ ?_
        · intro x; simp [sq]
        · ring
      exact (HasDerivAt.comp a (hd_pt (hd 4) (by simp [bVec, w]; ring)) harg).const_mul 2
    have h5 : HasDerivAt (fun x : ℝ => f (x * (-b) - Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (-b) ^ 2)))
        (deriv f (bVec 5 - 1) * (-b - (-A))) a := by
      have harg0 := ((hasDerivAt_id a).mul_const (-b)).fun_sub hwx
      have harg : HasDerivAt (fun x : ℝ => x * (-b) - Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (-b) ^ 2))
          (-b - (-A)) a := by
        refine hd_eq harg0 ?_ ?_
        · intro x; simp [sq]
        · ring
      exact HasDerivAt.comp a (hd_pt (hd 5) (by simp [bVec, w]; ring)) harg
    have hsum := (((((hf0.fun_add (hasDerivAt_const a (f (-b)))).fun_add h2).fun_add (hasDerivAt_const a (f ((3 * (-b) ^ 2 - 1) / 2)))).fun_add h4).fun_add h5).const_mul 3
    refine hd_eq hsum ?_ ?_
    · intro x; simp [ringEnergy]
    · ring
  have hry : HasDerivAt (fun y : ℝ => ringEnergy f a (-y))
      (3 * ((-1) * deriv f (bVec 1 - 1) + 3 * b * deriv f (bVec 3 - 1) +
        (-2 * a - B) * deriv f (bVec 4 - 1) + (-a + B) * deriv f (bVec 5 - 1))) b := by
    have hf1 : HasDerivAt (fun y : ℝ => f (-y)) (deriv f (bVec 1 - 1) * (-1)) b :=
      HasDerivAt.comp b (hd_pt (hd 1) (by simp [bVec])) (hasDerivAt_id b).fun_neg
    have hf3 : HasDerivAt (fun y : ℝ => f ((3 * (-y) ^ 2 - 1) / 2)) (deriv f (bVec 3 - 1) * (3 * b)) b := by
      have hny := (hasDerivAt_id b).fun_neg
      have harg0 := (((hny.fun_mul hny).const_mul 3).sub_const 1).div_const 2
      have harg : HasDerivAt (fun y : ℝ => (3 * (-y) ^ 2 - 1) / 2) (3 * b) b := by
        refine hd_eq harg0 ?_ ?_
        · intro y; simp only [id_eq]; ring
        · simp only [id_eq]; ring
      exact HasDerivAt.comp b (hd_pt (hd 3) (by simp [bVec]; ring)) harg
    have h4 : HasDerivAt (fun y : ℝ => 2 * f (a * (-y) + Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - (-y) ^ 2) / 2))
        (2 * (deriv f (bVec 4 - 1) * (-a + (-B) / 2))) b := by
      have harg0 := ((hasDerivAt_id b).fun_neg.const_mul a).fun_add (hwy.div_const 2)
      have harg : HasDerivAt (fun y : ℝ => a * (-y) + Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - (-y) ^ 2) / 2)
          (-a + (-B) / 2) b := by
        refine hd_eq harg0 ?_ ?_
        · intro _; rfl
        · ring
      exact (HasDerivAt.comp b (hd_pt (hd 4) (by simp [bVec, w]; ring)) harg).const_mul 2
    have h5 : HasDerivAt (fun y : ℝ => f (a * (-y) - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - (-y) ^ 2)))
        (deriv f (bVec 5 - 1) * (-a - (-B))) b := by
      have harg0 := ((hasDerivAt_id b).fun_neg.const_mul a).fun_sub hwy
      have harg : HasDerivAt (fun y : ℝ => a * (-y) - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - (-y) ^ 2))
          (-a - (-B)) b := by
        refine hd_eq harg0 ?_ ?_
        · intro _; rfl
        · ring
      exact HasDerivAt.comp b (hd_pt (hd 5) (by simp [bVec, w]; ring)) harg
    have hsum := (((((hasDerivAt_const b (f a)).fun_add hf1).fun_add (hasDerivAt_const b (f ((3 * a ^ 2 - 1) / 2)))).fun_add hf3).fun_add h4).fun_add h5 |>.const_mul 3
    refine hd_eq hsum ?_ ?_
    · intro y; simp [ringEnergy]
    · ring
  have heqa : 3 * (deriv f (bVec 0 - 1) + 3 * a * deriv f (bVec 2 - 1) +
      (-2 * b - A) * deriv f (bVec 4 - 1) + (-b + A) * deriv f (bVec 5 - 1)) = 0 :=
    hrx.unique hstat.1
  have heqb : 3 * ((-1) * deriv f (bVec 1 - 1) + 3 * b * deriv f (bVec 3 - 1) +
      (-2 * a - B) * deriv f (bVec 4 - 1) + (-a + B) * deriv f (bVec 5 - 1)) = 0 :=
    hry.unique hstat.2
  exact ⟨by linarith, by linarith⟩

private lemma band_absurd {t : BoxTree} {al ah bl bh : ℤ}
    (ht : treeCheck al ah bl bh t = true)
    (hal : 0 ≤ al) (hah : ah < D_val) (hbl : 0 ≤ bl) (hbh : bh < D_val)
    (hM401 : M401) {f : ℝ → ℝ} (hf : Spectrum f) {a b : ℝ}
    (ha : (al : ℝ) ≤ (D_val : ℝ) * a ∧ (D_val : ℝ) * a ≤ ah)
    (hb : (bl : ℝ) ≤ (D_val : ℝ) * b ∧ (D_val : ℝ) * b ≤ bh)
    (hstat : ringStationary f a b) : False := by
  obtain ⟨al', ah', bl', bh', wl, wh, u, v, top, ncut, ha', hb', hok⟩ :=
    tree_covers t al ah bl bh a b ha hb ht
  have hleaf := leaf_sound ha' hb' hok
  dsimp only at hleaf
  rcases hleaf with ⟨hb_pos, hz, hpow_pos⟩
  have hDR : (0 : ℝ) < D_val := by exact_mod_cast D_pos
  have ha_pos : 0 ≤ a ∧ a < 1 :=
    ⟨by nlinarith [show (0 : ℝ) ≤ al from by exact_mod_cast hal, ha.1, hDR],
     by nlinarith [show (ah : ℝ) < D_val from by exact_mod_cast hah, ha.2, hDR]⟩
  have hb_pos' : 0 ≤ b ∧ b < 1 :=
    ⟨by nlinarith [show (0 : ℝ) ≤ bl from by exact_mod_cast hbl, hb.1, hDR],
     by nlinarith [show (bh : ℝ) < D_val from by exact_mod_cast hbh, hb.2, hDR]⟩
  obtain ⟨hsa, hsb⟩ := ringEnergy_deriv_sums hf ha_pos hb_pos' hb_pos hstat
  set w := Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)
  set A := a * (1 - b ^ 2) / w
  set B := b * (1 - a ^ 2) / w
  let bVec : Fin 6 → ℝ := ![1 + a, 1 - b, (1 + 3 * a ^ 2) / 2, (1 + 3 * b ^ 2) / 2, 1 - a * b + w / 2, 1 - a * b - w]
  let C : Fin 6 → ℝ := ![(u : ℝ), -(v : ℝ), (u : ℝ) * (3 * a), (v : ℝ) * (3 * b),
    (u : ℝ) * (-2 * b - A) + (v : ℝ) * (-2 * a - B), (u : ℝ) * (-b + A) + (v : ℝ) * (-a + B)]
  have hC_zero : ∑ i : Fin 6, C i * deriv f (bVec i - 1) = 0 := by
    rw [sum6_fin]
    have hlin : (u : ℝ) * (deriv f (bVec 0 - 1) + 3 * a * deriv f (bVec 2 - 1) +
        (-2 * b - A) * deriv f (bVec 4 - 1) + (-b + A) * deriv f (bVec 5 - 1)) +
      (v : ℝ) * ((-1) * deriv f (bVec 1 - 1) + 3 * b * deriv f (bVec 3 - 1) +
        (-2 * a - B) * deriv f (bVec 4 - 1) + (-a + B) * deriv f (bVec 5 - 1)) = 0 := by
      rw [hsa, hsb]; ring
    linarith [show C 0 * deriv f (bVec 0 - 1) + C 1 * deriv f (bVec 1 - 1) + C 2 * deriv f (bVec 2 - 1) +
      C 3 * deriv f (bVec 3 - 1) + C 4 * deriv f (bVec 4 - 1) + C 5 * deriv f (bVec 5 - 1) =
      (u : ℝ) * (deriv f (bVec 0 - 1) + 3 * a * deriv f (bVec 2 - 1) +
        (-2 * b - A) * deriv f (bVec 4 - 1) + (-b + A) * deriv f (bVec 5 - 1)) +
      (v : ℝ) * ((-1) * deriv f (bVec 1 - 1) + 3 * b * deriv f (bVec 3 - 1) +
        (-2 * a - B) * deriv f (bVec 4 - 1) + (-a + B) * deriv f (bVec 5 - 1)) from by
      simp only [C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring]
  obtain ⟨c, hc_pos, hsum⟩ := hM401 f hf
  have h_each : ∀ i : Fin 6,
      HasSum (fun j : ℕ => C i * (((j : ℝ) + 1) * c (j + 1) * bVec i ^ j)) (C i * deriv f (bVec i - 1)) := by
    intro i
    have ht : bVec i - 1 ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith [(hb_pos i).1], by linarith [(hb_pos i).2]⟩
    have hsi := (hsum (bVec i - 1) ht).2
    simpa [add_sub_cancel] using hsi.mul_left (C i)
  have h_tot : HasSum (fun j : ℕ => ((j : ℝ) + 1) * c (j + 1) * ∑ i : Fin 6, C i * bVec i ^ j) 0 := by
    have hs := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 6))) => h_each i
    rw [hC_zero] at hs
    refine hs.congr_fun fun j => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h0_sum : ∑ i : Fin 6, C i * bVec i ^ 0 = ((u : ℝ) - v) * (1 + 3 * a - 3 * b) := by
    rw [sum6_fin]
    simp only [pow_zero, mul_one, C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hAB : (u : ℝ) * (-2 * b - A + (-b + A)) + (v : ℝ) * (-2 * a - B + (-a + B)) =
        -3 * (u : ℝ) * b - 3 * (v : ℝ) * a := by ring
    ring
  have h_nn : ∀ j : ℕ, 0 ≤ ((j : ℝ) + 1) * c (j + 1) * ∑ i : Fin 6, C i * bVec i ^ j := by
    intro j
    have hc1 : 0 < c (j + 1) := hc_pos (j + 1) (Nat.succ_pos j)
    have hjn : 0 < (j : ℝ) + 1 := by positivity
    cases j with
    | zero =>
      rw [h0_sum]
      exact mul_nonneg (mul_nonneg hjn.le hc1.le) hz
    | succ j =>
      exact mul_nonneg (mul_nonneg hjn.le hc1.le) (hpow_pos (j + 1) (by omega)).le
  have h_one_pos : 0 < ((1 : ℕ) + 1 : ℝ) * c 2 * ∑ i : Fin 6, C i * bVec i ^ 1 :=
    mul_pos (mul_pos (by positivity) (hc_pos 2 (by decide))) (hpow_pos 1 le_rfl)
  have h_le : (((1 : ℕ) + 1 : ℝ) * c 2 * ∑ i : Fin 6, C i * bVec i ^ 1) ≤ 0 := by
    have h_le' := sum_le_hasSum {1} (fun j _ => h_nn j) h_tot
    simpa using h_le'
  linarith

private def tree1 : BoxTree :=
  .splitB (124928)
    (.splitA (29696)
      (.leaf (16384) (29696) (102400) (124928) (220683993371809) (242983181939882) (-1) (0) 4 1)
      (.splitB (113664)
        (.splitA (36352)
          (.splitB (108032)
            (.leaf (29696) (36352) (102400) (108032) (235331313573486) (241188293244203) (-1) (-1) 4 2)
            (.leaf (29696) (36352) (108032) (113664) (230427021011157) (236601290157905) (-999992) (4026) 4 1))
          (.splitB (108032)
            (.leaf (36352) (43008) (102400) (108032) (233796248700277) (239893695549273) (-1) (-1) 4 2)
            (.leaf (36352) (43008) (108032) (113664) (228923946811549) (235331313573487) (-1) (-1) 4 2)))
        (.splitA (36352)
          (.leaf (29696) (36352) (113664) (124928) (219499454166840) (231670531348384) (-999698) (24576) 4 1)
          (.leaf (36352) (43008) (113664) (124928) (218067660426077) (230427021011158) (-999710) (-24095) 4 2))))
    (.splitA (29696)
      (.leaf (16384) (29696) (124928) (147456) (193271951445078) (222326292007836) (-997286) (73626) 4 1)
      (.splitB (136192)
        (.leaf (29696) (43008) (124928) (136192) (205530152800794) (220683993371810) (-999486) (32071) 4 2)
        (.splitA (36352)
          (.leaf (29696) (36352) (136192) (147456) (192234548594923) (207996063193300) (-991684) (128699) 4 2)
          (.splitB (141824)
            (.splitA (39680)
              (.leaf (36352) (39680) (136192) (141824) (199213261943005) (206879627481007) (-991560) (129652) 4 1)
              (.splitB (139008)
                (.leaf (39680) (43008) (136192) (139008) (202097342932846) (206234287409710) (-993177) (116618) 4 2)
                (.splitA (41344)
                  (.leaf (39680) (41344) (139008) (141824) (198880314788224) (202789716930480) (-988282) (152640) 4 2)
                  (.splitB (140416)
                    (.leaf (41344) (43008) (139008) (140416) (200332082559553) (202450792410032) (-988971) (148111) 4 2)
                    (.splitA (42176)
                      (.leaf (41344) (42176) (140416) (141824) (198708495017200) (200682444760346) (-986366) (164569) 4 2)
                      (.splitB (141120)
                        (.splitA (42592)
                          (.leaf (42176) (42592) (140416) (141120) (199525409737685) (200509068065201) (-986065) (166362) 4 2)
                          (.splitB (140768)
                            (.leaf (42592) (43008) (140416) (140768) (199885533469982) (200421027006652) (-987041) (160470) 4 2)
                            (.splitA (42800)
                              (.leaf (42592) (42800) (140768) (141120) (199481248739751) (199974279655967) (-985530) (169503) 4 2)
                              (.splitB (140944)
                                (.leaf (42800) (43008) (140768) (140944) (199661464207932) (199930019309566) (-985383) (170355) 4 2)
                                (.splitA (42904)
                                  (.leaf (42800) (42904) (140944) (141120) (199459083880017) (199705900179429) (-1) (0) 4 1)
                                  (.splitB (141032)
                                    (.splitA (42956)
                                      (.leaf (42904) (42956) (140944) (141032) (199560353978349) (199683710358112) (-1) (0) 4 1)
                                      (.leaf (42956) (43008) (140944) (141032) (199549230117459) (199672594325306) (-382683) (923880) 3 1))
                                    (.leaf (42904) (43008) (141032) (141120) (199436862754785) (199571463762590) (-382683) (923880) 3 1)))))))
                        (.splitA (42592)
                          (.leaf (42176) (42592) (141120) (141824) (198621244568066) (199613057368991) (-1) (0) 4 1)
                          (.leaf (42592) (43008) (141120) (141824) (198533098842820) (199525409737686) (-382683) (923880) 3 1))))))))
            (.splitA (39680)
              (.leaf (36352) (39680) (141824) (147456) (191634892365807) (199836632102645) (-1) (0) 4 1)
              (.splitB (144640)
                (.splitA (41344)
                  (.leaf (39680) (41344) (141824) (144640) (195170947182251) (199213261943006) (-1) (0) 4 1)
                  (.leaf (41344) (43008) (141824) (144640) (194830207250231) (198880314788225) (-382683) (923880) 3 1))
                (.leaf (39680) (43008) (144640) (147456) (190980603684302) (195497684454513) (-382683) (923880) 3 1)))))))

private def tree2 : BoxTree :=
  .splitB (124928)
    (.splitB (113664)
      (.splitB (108032)
        (.splitA (68608)
          (.splitB (105216)
            (.leaf (63488) (68608) (102400) (105216) (227534959252555) (231755802672733) (723811) (-689999) 0 2)
            (.leaf (63488) (68608) (105216) (108032) (225311190992288) (229592062941504) (726443) (-687226) 0 2))
          (.splitB (105216)
            (.splitA (71168)
              (.leaf (68608) (71168) (102400) (105216) (226439048887440) (229679312264026) (766694) (-642012) 0 2)
              (.leaf (71168) (73728) (102400) (105216) (225297368058123) (228573073733519) (794040) (-607865) 0 2))
            (.leaf (68608) (73728) (105216) (108032) (223095468456167) (227534959252556) (789110) (-614252) 0 2)))
        (.splitA (68608)
          (.leaf (63488) (68608) (108032) (113664) (220615717273073) (227348189982133) (733351) (-679851) 0 3)
          (.splitB (110848)
            (.leaf (68608) (73728) (108032) (110848) (220812582215301) (225311190992289) (800636) (-599152) 0 3)
            (.leaf (68608) (73728) (110848) (113664) (218446170281502) (223005631756197) (816398) (-577490) 0 3))))
      (.splitB (119296)
        (.splitA (68608)
          (.leaf (63488) (68608) (113664) (119296) (215571501471605) (222610265307948) (753860) (-657035) 0 4)
          (.leaf (68608) (73728) (113664) (119296) (213451559573236) (220615717273074) (852891) (-522089) 0 3))
        (.splitA (68608)
          (.splitB (122112)
            (.leaf (63488) (68608) (119296) (122112) (212910936479553) (217520445635467) (794067) (-607830) 0 4)
            (.splitA (66048)
              (.splitB (123520)
                (.leaf (63488) (66048) (122112) (123520) (212521487357879) (214835826941610) (782407) (-622767) 0 4)
                (.splitA (64768)
                  (.splitB (124224)
                    (.leaf (63488) (64768) (123520) (124224) (212297237169507) (213457072927413) (772022) (-635596) 0 4)
                    (.splitA (64128)
                      (.leaf (63488) (64128) (124224) (124928) (211824857617574) (212758379466002) (769804) (-638281) 0 4)
                      (.leaf (64128) (64768) (124224) (124928) (211593779081853) (212529083941731) (821357) (-570414) 0 4)))
                  (.leaf (64768) (66048) (123520) (124928) (211123960138220) (212994416250577) (863695) (-504014) 0 4)))
              (.leaf (66048) (68608) (122112) (124928) (210153433002636) (213894198272443) (908523) (-417834) 0 4)))
          (.leaf (68608) (73728) (119296) (124928) (208086772684983) (215571501471606) (923880) (-382683) 0 4))))
    (.splitB (136192)
      (.splitB (130560)
        (.splitA (68608)
          (.splitB (127744)
            (.splitA (66048)
              (.splitB (126336)
                (.splitA (64768)
                  (.splitB (125632)
                    (.splitA (64128)
                      (.leaf (63488) (64128) (124928) (125632) (211114282525252) (212053393359037) (1) (0) 0 5)
                      (.leaf (64128) (64768) (124928) (125632) (210883979151870) (211824857617575) (914504) (-404576) 0 4))
                    (.splitA (64128)
                      (.leaf (63488) (64128) (125632) (126336) (210397294339664) (211342051634285) (999458) (32930) 0 5)
                      (.leaf (64128) (64768) (125632) (126336) (210167773124626) (211114282525253) (999886) (-15128) 0 4)))
                  (.leaf (64768) (66048) (124928) (126336) (209701120458448) (211593779081854) (977434) (-211239) 0 4))
                (.splitA (64768)
                  (.splitB (127040)
                    (.splitA (64128)
                      (.leaf (63488) (64128) (126336) (127040) (209673827271318) (210624289897242) (1) (0) 0 4)
                      (.leaf (64128) (64768) (126336) (127040) (209445095282402) (210397294339665) (988780) (149379) 0 6))
                    (.leaf (63488) (64768) (127040) (127744) (208715878399311) (209900042287440) (967638) (252342) 0 7))
                  (.leaf (64768) (66048) (126336) (127744) (208252449493535) (210167773124627) (996748) (80578) 0 5)))
              (.leaf (66048) (68608) (124928) (127744) (207295122560330) (211123960138221) (986254) (-165234) 0 4))
            (.splitA (66048)
              (.splitB (129152)
                (.splitA (64768)
                  (.leaf (63488) (64768) (127744) (129152) (207237550780827) (209169241432968) (956003) (293358) 0 7)
                  (.leaf (64768) (66048) (127744) (129152) (206777404326562) (208715878399312) (980758) (195227) 0 6))
                (.leaf (63488) (66048) (129152) (130560) (205275416407928) (207687702659208) (958859) (283882) 0 7))
              (.leaf (66048) (68608) (127744) (130560) (204331774758910) (208252449493536) (993241) (116068) 0 5)))
          (.leaf (68608) (73728) (124928) (130560) (202322364945820) (210153433002637) (990473) (-137710) 0 4))
        (.splitA (68608)
          (.leaf (63488) (68608) (130560) (136192) (198070943267102) (206179102523430) (1) (1) 0 11)
          (.leaf (68608) (73728) (130560) (136192) (196123102812241) (204331774758911) (990958) (134170) 0 5)))
      (.splitB (141824)
        (.leaf (63488) (73728) (136192) (141824) (189446301797489) (199861667951375) (1) (1) 0 10)
        (.leaf (63488) (73728) (141824) (147456) (182239481949997) (193057591489943) (1) (1) 0 9)))

private def tree3 : BoxTree :=
  .splitA (45056)
    (.splitA (30720)
      (.leaf (16384) (30720) (102400) (118784) (226699918283984) (242983181939882) (-1) (0) 4 1)
      (.splitB (110592)
        (.splitA (37888)
          (.leaf (30720) (37888) (102400) (110592) (232818264569659) (241006528217122) (-1) (-1) 4 2)
          (.leaf (37888) (45056) (102400) (110592) (231103373357832) (239556744820847) (-1) (-1) 4 2))
        (.splitA (37888)
          (.leaf (30720) (37888) (110592) (118784) (225336196811806) (234227267077918) (-999983) (5764) 4 1)
          (.splitB (114688)
            (.leaf (37888) (45056) (110592) (114688) (227486508939543) (232818264569660) (-1) (-1) 4 2)
            (.leaf (37888) (45056) (114688) (118784) (223676416964492) (229174561386904) (-998885) (-47220) 4 2)))))
    (.splitA (59392)
      (.splitB (110592)
        (.splitA (52224)
          (.leaf (45056) (52224) (102400) (110592) (229075723775381) (237792219356376) (-39317) (-999227) 4 2)
          (.leaf (52224) (59392) (102400) (110592) (226726924856232) (235705883327254) (595226) (-803558) 0 3))
        (.splitA (52224)
          (.splitB (114688)
            (.leaf (45056) (52224) (110592) (114688) (225490592920826) (231103373357833) (-1) (-1) 4 2)
            (.splitA (48640)
              (.leaf (45056) (48640) (114688) (118784) (222733482974863) (227486508939544) (-1) (-1) 4 2)
              (.splitB (116736)
                (.leaf (48640) (52224) (114688) (116736) (223626797872476) (226527513063393) (0) (-1) 4 2)
                (.splitA (50432)
                  (.leaf (48640) (50432) (116736) (118784) (222233347853300) (224655147339867) (-1) (-1) 4 2)
                  (.splitB (117760)
                    (.leaf (50432) (52224) (116736) (117760) (222676576262097) (224150697232393) (0) (-1) 4 2)
                    (.splitA (51328)
                      (.splitB (118272)
                        (.leaf (50432) (51328) (117760) (118272) (222459514812345) (223198249500198) (0) (-1) 4 2)
                        (.splitA (50880)
                          (.leaf (50432) (50880) (118272) (118784) (222105306320633) (222717365483758) (-1) (-1) 4 2)
                          (.leaf (50880) (51328) (118272) (118784) (221976057552520) (222589045080436) (0) (-1) 4 2)))
                      (.leaf (51328) (52224) (117760) (118784) (221713929845103) (222939842086090) (384660) (-923058) 0 7)))))))
          (.leaf (52224) (59392) (110592) (118784) (219440614147578) (229075723775382) (0) (-1) 4 3)))
      (.splitB (110592)
        (.splitA (66560)
          (.splitB (106496)
            (.leaf (59392) (66560) (102400) (106496) (227374642945091) (233289102906911) (686604) (-727032) 0 2)
            (.leaf (59392) (66560) (106496) (110592) (224046876505823) (230094498031909) (686489) (-727140) 0 3))
          (.splitB (106496)
            (.splitA (70144)
              (.leaf (66560) (70144) (102400) (106496) (225884915714700) (230531485672829) (750836) (-660488) 0 2)
              (.splitB (104448)
                (.leaf (70144) (73728) (102400) (104448) (225884144072846) (229021075245258) (787595) (-616193) 0 2)
                (.leaf (70144) (73728) (104448) (106496) (224306389920578) (227473773097809) (793866) (-608093) 0 2)))
            (.splitA (70144)
              (.leaf (66560) (70144) (106496) (110592) (222578952341142) (227374642945092) (760241) (-649642) 0 3)
              (.leaf (70144) (73728) (106496) (110592) (221023529233815) (225884915714701) (806031) (-591874) 0 2))))
        (.splitA (66560)
          (.leaf (59392) (66560) (110592) (118784) (216846694363539) (226726924856233) (684623) (-728897) 0 4)
          (.splitB (114688)
            (.leaf (66560) (73728) (110592) (114688) (217564418590490) (224046876505824) (803914) (-594746) 0 3)
            (.leaf (66560) (73728) (114688) (118784) (213920508236454) (220540449213618) (838368) (-545105) 0 3)))))

private def tree4 : BoxTree :=
  .splitA (45056)
    (.splitA (30720)
      (.leaf (16384) (30720) (141312) (147456) (193126297271669) (203081228776663) (-992707) (120549) 3 26)
      (.splitA (37888)
        (.leaf (30720) (37888) (141312) (147456) (191964539118312) (201429175067927) (-1) (0) 4 1)
        (.splitA (41472)
          (.splitB (144384)
            (.leaf (37888) (41472) (141312) (144384) (195488349506538) (200217470656022) (-1) (0) 4 1)
            (.leaf (37888) (41472) (144384) (147456) (191289406356857) (196178301928621) (-382683) (923880) 3 1))
          (.splitB (144384)
            (.splitA (43264)
              (.splitB (142848)
                (.splitA (42368)
                  (.splitB (142080)
                    (.leaf (41472) (42368) (141312) (142080) (198337328833528) (199513312614769) (-1) (0) 4 1)
                    (.leaf (41472) (42368) (142080) (142848) (197337371021100) (198522795941272) (-382683) (923880) 3 1))
                  (.leaf (42368) (43264) (141312) (142848) (197148716487293) (199326920130866) (-382212) (924075) 3 1))
                (.leaf (41472) (43264) (142848) (144384) (195119005014595) (197521903058857) (-382559) (923931) 3 1))
              (.leaf (43264) (45056) (141312) (144384) (194733293107897) (199136363588039) (0) (1) 3 1))
            (.leaf (41472) (45056) (144384) (147456) (190550568003438) (195488349506539) (-374389) (927272) 3 1)))))
    (.splitA (59392)
      (.leaf (45056) (59392) (141312) (147456) (186942075683742) (198742710153374) (382683) (923880) 3 10)
      (.leaf (59392) (73728) (141312) (147456) (182239481949997) (194979081680898) (1) (1) 0 11))

private theorem t1_ok : treeCheck 16384 43008 102400 147456 tree1 = true := by decide
private theorem t2_ok : treeCheck 63488 73728 102400 147456 tree2 = true := by decide
private theorem t3_ok : treeCheck 16384 73728 102400 118784 tree3 = true := by decide
private theorem t4_ok : treeCheck 16384 73728 141312 147456 tree4 = true := by decide

end M449Proof

theorem verifiedM449 (hM401 : M401) : M449 := by
  intro f a b hf hbox hstat
  have ha_lo : (16384 : ℝ) ≤ (M449Proof.D_val : ℝ) * a := by
    have : 8e-2 < a := hbox.1.1
    norm_num [M449Proof.D_val]; linarith
  have ha_hi : (M449Proof.D_val : ℝ) * a ≤ 73728 := by
    have : a < 0.36 := hbox.1.2
    norm_num [M449Proof.D_val]; linarith
  have hb_lo : (102400 : ℝ) ≤ (M449Proof.D_val : ℝ) * b := by
    have : 0.50 < b := hbox.2.1
    norm_num [M449Proof.D_val]; linarith
  have hb_hi : (M449Proof.D_val : ℝ) * b ≤ 147456 := by
    have : b < 0.72 := hbox.2.2
    norm_num [M449Proof.D_val]; linarith
  by_contra hnot
  have hdisj : a ≤ 0.21 ∨ 0.31 ≤ a ∨ b ≤ 0.58 ∨ 0.69 ≤ b := by
    by_contra h
    push Not at h
    exact hnot ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  rcases hdisj with ha1 | ha2 | hb1 | hb2
  · exact M449Proof.band_absurd M449Proof.t1_ok (by decide) (by decide) (by decide) (by decide)
      hM401 hf ⟨ha_lo, by norm_num [M449Proof.D_val]; linarith⟩ ⟨hb_lo, hb_hi⟩ hstat
  · exact M449Proof.band_absurd M449Proof.t2_ok (by decide) (by decide) (by decide) (by decide)
      hM401 hf ⟨by norm_num [M449Proof.D_val]; linarith, ha_hi⟩ ⟨hb_lo, hb_hi⟩ hstat
  · exact M449Proof.band_absurd M449Proof.t3_ok (by decide) (by decide) (by decide) (by decide)
      hM401 hf ⟨ha_lo, ha_hi⟩ ⟨hb_lo, by norm_num [M449Proof.D_val]; linarith⟩ hstat
  · exact M449Proof.band_absurd M449Proof.t4_ok (by decide) (by decide) (by decide) (by decide)
      hM401 hf ⟨ha_lo, ha_hi⟩ ⟨by norm_num [M449Proof.D_val]; linarith, hb_hi⟩ hstat

end Sphere.Proofs
