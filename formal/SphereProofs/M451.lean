import SphereTasks.Part4
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open scoped BigOperators
open Sphere.Tasks

namespace Sphere.Proofs
namespace M451Proof

private def S_val : ℤ := 4294967296
private def D_val : ℤ := 6400

private lemma S_pos : (0 : ℤ) < S_val := by decide
private lemma D_pos : (0 : ℤ) < D_val := by decide

private abbrev IV := ℤ × ℤ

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

private lemma idivDn_nonneg (a b : ℤ) (ha : 0 ≤ a) : 0 ≤ idivDn a b := by
  simp only [idivDn, ha, ↓reduceIte]
  positivity

private lemma le_idivUp_mul (a b : ℤ) (hb : 0 < b) : a ≤ idivUp a b * b := by
  have h := idivDn_mul_le (-a) b hb
  unfold idivUp
  linarith

private def InIV (iv : IV) (x : ℝ) : Prop :=
  (iv.1 : ℝ) ≤ (S_val : ℝ) * x ∧ (S_val : ℝ) * x ≤ (iv.2 : ℝ)

private def iRat (n d : ℤ) : IV :=
  (idivDn (n * S_val) d, idivUp (n * S_val) d)

private def iAdd (x y : IV) : IV := (x.1 + y.1, x.2 + y.2)
private def iNeg (x : IV) : IV := (-x.2, -x.1)
private def iSub (x y : IV) : IV := (x.1 - y.2, x.2 - y.1)

private def iScale (k : ℤ) (x : IV) : IV :=
  if 0 ≤ k then (k * x.1, k * x.2) else (k * x.2, k * x.1)

private def iDivInt (x : IV) (d : ℤ) : IV :=
  (idivDn x.1 d, idivUp x.2 d)

private def min4 (a b c d : ℤ) : ℤ := min (min a b) (min c d)
private def max4 (a b c d : ℤ) : ℤ := max (max a b) (max c d)

private def iMul (x y : IV) : IV :=
  let p1 := x.1 * y.1
  let p2 := x.1 * y.2
  let p3 := x.2 * y.1
  let p4 := x.2 * y.2
  (idivDn (min4 p1 p2 p3 p4) S_val, idivUp (max4 p1 p2 p3 p4) S_val)

private def iSq (x : IV) : IV :=
  let lo := if x.1 ≤ 0 ∧ 0 ≤ x.2 then 0 else min (x.1 * x.1) (x.2 * x.2)
  let hi := max (x.1 * x.1) (x.2 * x.2)
  (idivDn lo S_val, idivUp hi S_val)

private def iPow (x : IV) : ℕ → IV
  | 0 => iRat 1 1
  | n + 1 => iMul x (iPow x n)

private def iDivPos (x y : IV) : IV :=
  (idivDn (x.1 * S_val) y.2, idivUp (x.2 * S_val) y.1)

private lemma inIV_iRat (n d : ℤ) (hd : 0 < d) : InIV (iRat n d) ((n : ℝ) / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((idivDn (n * S_val) d * d : ℤ) : ℝ) ≤ ((n * S_val : ℤ) : ℝ) := by
    exact_mod_cast idivDn_mul_le (n * S_val) d hd
  have h2 : ((n * S_val : ℤ) : ℝ) ≤ ((idivUp (n * S_val) d * d : ℤ) : ℝ) := by
    exact_mod_cast le_idivUp_mul (n * S_val) d hd
  push_cast at h1 h2
  constructor <;> simp only [iRat]
  · rw [mul_div_assoc', le_div_iff₀ hdR]; linarith
  · rw [mul_div_assoc', div_le_iff₀ hdR]; linarith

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

private lemma inIV_iDivInt {x : IV} {d : ℤ} {X : ℝ} (hd : 0 < d) (hx : InIV x X) :
    InIV (iDivInt x d) (X / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((idivDn x.1 d * d : ℤ) : ℝ) ≤ (x.1 : ℝ) := by
    exact_mod_cast idivDn_mul_le x.1 d hd
  have h2 : (x.2 : ℝ) ≤ ((idivUp x.2 d * d : ℤ) : ℝ) := by
    exact_mod_cast le_idivUp_mul x.2 d hd
  push_cast at h1 h2
  constructor <;> simp only [iDivInt]
  · rw [mul_div_assoc', le_div_iff₀ hdR]; linarith [hx.1]
  · rw [mul_div_assoc', div_le_iff₀ hdR]; linarith [hx.2]

private lemma prod_between_corners {xl xh X yl yh Y : ℝ}
    (hx : xl ≤ X ∧ X ≤ xh) (hy : yl ≤ Y ∧ Y ≤ yh) :
    min (min (xl * yl) (xl * yh)) (min (xh * yl) (xh * yh)) ≤ X * Y ∧
    X * Y ≤ max (max (xl * yl) (xl * yh)) (max (xh * yl) (xh * yh)) := by
  have hb : ∀ z : ℝ, min (z * yl) (z * yh) ≤ z * Y ∧ z * Y ≤ max (z * yl) (z * yh) := by
    intro z
    by_cases hz : 0 ≤ z
    · exact ⟨le_trans (min_le_left _ _) (by nlinarith [hy.1]),
             le_trans (by nlinarith [hy.2]) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (by nlinarith [hy.2]),
             le_trans (by nlinarith [hy.1]) (le_max_left _ _)⟩
  have hxl := hb xl
  have hxh := hb xh
  by_cases hY : 0 ≤ Y
  · constructor
    · exact le_trans (min_le_left _ _) (le_trans hxl.1 (by nlinarith [hx.1]))
    · exact le_trans (by nlinarith [hx.2]) (le_trans hxh.2 (le_max_right _ _))
  · constructor
    · exact le_trans (min_le_right _ _) (le_trans hxh.1 (by nlinarith [hx.2]))
    · exact le_trans (by nlinarith [hx.1]) (le_trans hxl.2 (le_max_left _ _))

private lemma inIV_iMul {x y : IV} {X Y : ℝ} (hx : InIV x X) (hy : InIV y Y) :
    InIV (iMul x y) (X * Y) := by
  have hSR : (0 : ℝ) < S_val := by exact_mod_cast S_pos
  have hc := prod_between_corners hx hy
  have hm_dn : ((idivDn (min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2)) S_val * S_val : ℤ) : ℝ) ≤
      (min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) := by
    exact_mod_cast idivDn_mul_le _ S_val S_pos
  have hm_up : ((max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) ≤
      ((idivUp (max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2)) S_val * S_val : ℤ) : ℝ) := by
    exact_mod_cast le_idivUp_mul _ S_val S_pos
  unfold min4 at hm_dn; unfold max4 at hm_up
  push_cast at hm_dn hm_up
  constructor <;> simp only [iMul, min4, max4]
  · nlinarith [hc.1, hm_dn, hSR]
  · nlinarith [hc.2, hm_up, hSR]

private lemma inIV_iSq {x : IV} {X : ℝ} (hx : InIV x X) : InIV (iSq x) (X ^ 2) := by
  have hSR : (0 : ℝ) < S_val := by exact_mod_cast S_pos
  have hsq : ((if x.1 ≤ 0 ∧ 0 ≤ x.2 then (0 : ℤ) else min (x.1 * x.1) (x.2 * x.2) : ℤ) : ℝ) ≤
      (S_val * X) ^ 2 ∧
      (S_val * X) ^ 2 ≤ ((max (x.1 * x.1) (x.2 * x.2) : ℤ) : ℝ) := by
    have hml : ((min (x.1 * x.1) (x.2 * x.2) : ℤ) : ℝ) ≤ (x.1 : ℝ) * x.1 := by
      exact_mod_cast min_le_left (x.1 * x.1) (x.2 * x.2)
    have hmr : ((min (x.1 * x.1) (x.2 * x.2) : ℤ) : ℝ) ≤ (x.2 : ℝ) * x.2 := by
      exact_mod_cast min_le_right (x.1 * x.1) (x.2 * x.2)
    have hMl : (x.1 : ℝ) * x.1 ≤ ((max (x.1 * x.1) (x.2 * x.2) : ℤ) : ℝ) := by
      exact_mod_cast le_max_left (x.1 * x.1) (x.2 * x.2)
    have hMr : (x.2 : ℝ) * x.2 ≤ ((max (x.1 * x.1) (x.2 * x.2) : ℤ) : ℝ) := by
      exact_mod_cast le_max_right (x.1 * x.1) (x.2 * x.2)
    by_cases h0 : x.1 ≤ 0 ∧ 0 ≤ x.2
    · simp only [h0, and_self, ↓reduceIte]
      constructor
      · positivity
      · by_cases hX : 0 ≤ (S_val : ℝ) * X
        · nlinarith [hx.2, hMr]
        · nlinarith [hx.1, hMl]
    · simp only [h0, ↓reduceIte]
      have h12 : (x.1 : ℝ) ≤ S_val * X ∧ (S_val : ℝ) * X ≤ x.2 := hx
      push Not at h0
      have hmin : ((min (x.1 * x.1) (x.2 * x.2) : ℤ) : ℝ) ≤ (S_val * X) ^ 2 := by
        by_cases h1 : 0 < x.1
        · have h1R : (0 : ℝ) < x.1 := by exact_mod_cast h1
          nlinarith [h12.1, h1R, hml]
        · have h2 : x.2 < 0 := h0 (le_of_not_gt h1)
          have h2R : (x.2 : ℝ) < 0 := by exact_mod_cast h2
          nlinarith [h12.2, h2R, hmr]
      have hmax : (S_val * X) ^ 2 ≤ ((max (x.1 * x.1) (x.2 * x.2) : ℤ) : ℝ) := by
        by_cases hX : 0 ≤ (S_val : ℝ) * X
        · nlinarith [h12.2, hMr]
        · nlinarith [h12.1, hMl]
      exact ⟨hmin, hmax⟩
  let loZ : ℤ := if x.1 ≤ 0 ∧ 0 ≤ x.2 then 0 else min (x.1 * x.1) (x.2 * x.2)
  let hiZ : ℤ := max (x.1 * x.1) (x.2 * x.2)
  have hd := idivDn_mul_le loZ S_val S_pos
  have hu := le_idivUp_mul hiZ S_val S_pos
  have hdR : ((idivDn loZ S_val * S_val : ℤ) : ℝ) ≤ (loZ : ℝ) := by exact_mod_cast hd
  have huR : (hiZ : ℝ) ≤ ((idivUp hiZ S_val * S_val : ℤ) : ℝ) := by exact_mod_cast hu
  push_cast at hdR huR
  change (loZ : ℝ) ≤ (S_val * X) ^ 2 ∧ (S_val * X) ^ 2 ≤ (hiZ : ℝ) at hsq
  constructor <;> simp only [iSq]
  · change ((idivDn loZ S_val : ℤ) : ℝ) ≤ _; nlinarith [hsq.1, hdR, hSR]
  · change _ ≤ ((idivUp hiZ S_val : ℤ) : ℝ); nlinarith [hsq.2, huR, hSR]

private lemma inIV_iPow {x : IV} {X : ℝ} (hx : InIV x X) (n : ℕ) :
    InIV (iPow x n) (X ^ n) := by
  induction n with
  | zero => simpa [iPow] using inIV_iRat 1 1 (by decide)
  | succ n ih =>
    rw [pow_succ']
    exact inIV_iMul hx ih

private lemma inIV_iDivPos {x y : IV} {X Y : ℝ} (hx0 : 0 ≤ x.1) (hy0 : 0 < y.1)
    (hx : InIV x X) (hy : InIV y Y) : InIV (iDivPos x y) (X / Y) := by
  have hSR : (0 : ℝ) < S_val := by exact_mod_cast S_pos
  have hy1R : (0 : ℝ) < y.1 := by exact_mod_cast hy0
  have hy2R : (0 : ℝ) < y.2 := by
    have : (y.1 : ℝ) ≤ y.2 := by linarith [hy.1, hy.2]
    linarith
  have hy2pos : 0 < y.2 := by exact_mod_cast hy2R
  have hYR : 0 < Y := by nlinarith [hy.1, hy1R, hSR]
  have h1 : ((idivDn (x.1 * S_val) y.2 * y.2 : ℤ) : ℝ) ≤ ((x.1 * S_val : ℤ) : ℝ) := by
    exact_mod_cast idivDn_mul_le (x.1 * S_val) y.2 hy2pos
  have h2 : ((x.2 * S_val : ℤ) : ℝ) ≤ ((idivUp (x.2 * S_val) y.1 * y.1 : ℤ) : ℝ) := by
    exact_mod_cast le_idivUp_mul (x.2 * S_val) y.1 hy0
  have hdn0 : 0 ≤ idivDn (x.1 * S_val) y.2 :=
    idivDn_nonneg (x.1 * S_val) y.2 (mul_nonneg hx0 S_pos.le)
  have hdn0R : (0 : ℝ) ≤ idivDn (x.1 * S_val) y.2 := by exact_mod_cast hdn0
  have hx2R : (0 : ℝ) ≤ x.2 := by
    have : (0 : ℝ) ≤ x.1 := by exact_mod_cast hx0
    linarith [hx.1, hx.2]
  have hup0 : (0 : ℝ) ≤ idivUp (x.2 * S_val) y.1 := by
    push_cast at h2
    nlinarith [hx2R, hSR, hy1R]
  push_cast at h1 h2
  constructor <;> simp only [iDivPos]
  · rw [mul_div_assoc', le_div_iff₀ hYR]
    have hs : (idivDn (x.1 * S_val) y.2 : ℝ) * (S_val * Y) ≤ (x.1 : ℝ) * S_val := by
      nlinarith [hy.2, hdn0R, h1]
    nlinarith [hx.1, hs, hSR]
  · rw [mul_div_assoc', div_le_iff₀ hYR]
    have hs : (S_val : ℝ) * X * S_val ≤ (idivUp (x.2 * S_val) y.1 : ℝ) * y.1 := by
      nlinarith [hx.2, h2, hSR]
    nlinarith [hy.1, hup0, hs, hSR]

private structure LeafIVs where
  aIV : IV
  bIV : IV
  rIV : IV
  RIV : IV
  wIV : IV
  A : IV
  B : IV
  u : IV
  v : IV
  c : IV
  d : IV
  p : IV
  q : IV
  hA : IV
  hB : IV
  hC : IV
  x : IV
  y : IV
  P : IV
  Py : IV
  wP : IV
  detH : IV
  slope0 : IV
  slope5 : IV
  d1 : IV
  d2 : IV
  d12 : IV
  preOK : Bool

private def mkLeafIVs (al ah bl bh rl rh Rl Rh : ℤ) : LeafIVs :=
  let aIV : IV := ((iRat al D_val).1, (iRat ah D_val).2)
  let bIV : IV := ((iRat bl D_val).1, (iRat bh D_val).2)
  let rIV : IV := (rl, rh)
  let RIV : IV := (Rl, Rh)
  let wIV := iMul rIV RIV
  let aR := iMul aIV RIV
  let br := iMul bIV rIV
  let ab := iMul aIV bIV
  let r3 := iScale 2 (iPow rIV 3)
  let R3 := iScale 2 (iPow RIV 3)
  let w2 := iScale 2 wIV
  let preOK := decide (0 ≤ aIV.1) && decide (0 ≤ bIV.1) && decide (0 < rIV.1) &&
    decide (0 < RIV.1) && decide (0 < wIV.1) && decide (0 ≤ aR.1) && decide (0 ≤ br.1) &&
    decide (0 ≤ ab.1) && decide (0 < r3.1) && decide (0 < R3.1) && decide (0 < w2.1)
  let x := iDivPos aIV rIV
  let y := iDivPos bIV RIV
  let A := iDivPos aR rIV
  let B := iDivPos br RIV
  let u := iDivInt (iSub (iScale 3 (iSq aIV)) (iRat 1 1)) 2
  let v := iDivInt (iSub (iScale 3 (iSq bIV)) (iRat 1 1)) 2
  let c := iSub (iDivInt wIV 2) ab
  let d := iSub (iNeg wIV) ab
  let p := iAdd bIV (iDivInt A 2)
  let q := iAdd aIV (iDivInt B 2)
  let hA := iDivPos RIV r3
  let hB := iDivPos rIV R3
  let hC := iSub (iRat 1 1) (iDivPos ab w2)
  let x2 := iSq x; let x3 := iMul x x2; let x4 := iSq x2
  let y2 := iSq y; let y3 := iMul y y2; let y4 := iSq y2
  let Pnum := iAdd (iAdd (iScale 4 x4) (iScale 8 (iMul x3 y)))
    (iAdd (iSub (iScale 12 (iMul x2 y2)) (iScale 3 x2))
      (iAdd (iSub (iScale 8 (iMul x y3)) (iScale 12 (iMul x y)))
        (iSub (iScale 4 y4) (iScale 3 y2))))
  let P := iNeg (iDivInt Pnum 8)
  let Py := iAdd (iSub (iNeg x3) (iAdd (iScale 3 (iMul x2 y)) (iScale 3 (iMul x y2))))
    (iAdd (iDivInt (iScale 3 x) 2) (iSub (iDivInt (iScale 3 y) 4) (iScale 2 y3)))
  let wP := iMul wIV P
  let detH := iSub (iMul hA hB) (iSq hC)
  let baseSlope := iAdd (iNeg (iMul y P)) (iMul (iAdd (iRat 1 1) y2) Py)
  let xyHalf := iAdd x (iDivInt y 2)
  let slope0 := iAdd baseSlope (iDivInt (iScale 4 xyHalf) 5)
  let slope5 := iAdd baseSlope (iScale 5 xyHalf)
  let d1 := iSub A bIV
  let d2 := iSub B aIV
  let d12 := iSub (iRat (-1) 1) (iDivPos ab wIV)
  { aIV, bIV, rIV, RIV, wIV, A, B, u, v, c, d, p, q, hA, hB, hC,
    x, y, P, Py, wP, detH, slope0, slope5, d1, d2, d12, preOK }

private def matStep (m : ℕ) (acc : IV × IV × IV) (mult : ℤ) (t x1 x2 t11 t12 t22 : IV) : IV × IV × IV :=
  let op := iAdd (iRat 1 1) t
  let wt := iScale mult (iPow op m)
  let e11 := iAdd (iMul op t11) (iScale (m + 1 : ℤ) (iSq x1))
  let e12 := iAdd (iMul op t12) (iScale (m + 1 : ℤ) (iMul x1 x2))
  let e22 := iAdd (iMul op t22) (iScale (m + 1 : ℤ) (iSq x2))
  (iAdd acc.1 (iMul wt e11), iAdd acc.2.1 (iMul wt e12), iAdd acc.2.2 (iMul wt e22))

private def evalMatAt (L : LeafIVs) (m : ℕ) : IV × IV × IV :=
  let z := iRat 0 1
  let s1 := matStep m (z, z, z) 1 L.aIV (iRat 1 1) z z z z
  let s2 := matStep m s1 1 (iNeg L.bIV) z (iRat (-1) 1) z z z
  let s3 := matStep m s2 1 L.u (iScale 3 L.aIV) z (iRat 3 1) z z
  let s4 := matStep m s3 1 L.v z (iScale 3 L.bIV) z z (iRat 3 1)
  let s5 := matStep m s4 2 L.c (iNeg L.p) (iNeg L.q) (iNeg L.hA) (iNeg L.hC) (iNeg L.hB)
  matStep m s5 1 L.d L.d1 L.d2 (iScale 2 L.hA) L.d12 (iScale 2 L.hB)

private def leafOK (al ah bl bh rl rh Rl Rh : ℤ) : Bool :=
  let rOK := decide (0 ≤ al) && decide (0 ≤ rl) && decide (rl ≤ rh) &&
    decide (rl * rl * D_val * D_val ≤ (D_val * D_val - ah * ah) * S_val * S_val) &&
    decide ((D_val * D_val - al * al) * S_val * S_val ≤ rh * rh * D_val * D_val)
  let ROK := decide (0 ≤ bl) && decide (0 ≤ Rl) && decide (Rl ≤ Rh) &&
    decide (Rl * Rl * D_val * D_val ≤ (D_val * D_val - bh * bh) * S_val * S_val) &&
    decide ((D_val * D_val - bl * bl) * S_val * S_val ≤ Rh * Rh * D_val * D_val)
  let L := mkLeafIVs al ah bl bh rl rh Rl Rh
  let opsOK := decide (0 < (iAdd (iRat 1 1) L.aIV).1) &&
    decide (0 < (iAdd (iRat 1 1) (iNeg L.bIV)).1) &&
    decide (0 < (iAdd (iRat 1 1) L.u).1) &&
    decide (0 < (iAdd (iRat 1 1) L.v).1) &&
    decide (0 < (iAdd (iRat 1 1) L.c).1) &&
    decide (0 < (iAdd (iRat 1 1) L.d).1)
  let matsOK := (List.range 13).all fun m =>
    let res := evalMatAt L m
    let det := iSub (iMul res.1 res.2.2) (iSq res.2.1)
    decide (0 < res.1.1) && decide (0 < det.1)
  let tailOK := decide ((iRat (-1) 10).2 < L.wP.1) &&
    decide ((iRat 1 2).2 < L.q.1) &&
    decide (L.hB.2 < (iRat 3 2).1) &&
    decide ((iRat (-1) 2).2 < L.detH.1) &&
    decide (L.c.2 < (iRat 31 100).1) &&
    decide (L.slope0.2 < 0) &&
    decide (0 < L.slope5.1) &&
    decide (3712 ≤ bl) &&
    (if bl == 3712 then decide (0 < L.wP.1) else true)
  rOK && ROK && L.preOK && opsOK && tailOK && matsOK

private inductive BoxTree where
  | leaf (al ah bl bh : ℤ) (rl rh Rl Rh : ℤ) : BoxTree
  | splitA (m : ℤ) (lo hi : BoxTree) : BoxTree
  | splitB (m : ℤ) (lo hi : BoxTree) : BoxTree

private def treeCheck (al ah bl bh : ℤ) : BoxTree → Bool
  | .leaf al' ah' bl' bh' rl rh Rl Rh =>
      al' == al && ah' == ah && bl' == bl && bh' == bh && leafOK al ah bl bh rl rh Rl Rh
  | .splitA m lo hi =>
      decide (al < m) && decide (m < ah) && treeCheck al m bl bh lo && treeCheck m ah bl bh hi
  | .splitB m lo hi =>
      decide (bl < m) && decide (m < bh) && treeCheck al ah bl m lo && treeCheck al ah m bh hi

private def mainTree : BoxTree :=
  .splitB 4064
    (.splitA 1664
      (.splitB 3888
        (.splitA 1504
          (.splitB 3800
            (.splitA 1424
              (.leaf 1344 1424 3712 3800 4187304019 4199195479 3455943606 3498751117)
              (.leaf 1424 1504 3712 3800 4174688327 4187304020 3455943606 3498751117))
            (.leaf 1344 1504 3800 3888 4174688327 4199195479 3411577036 3455943607))
          (.splitB 3800
            (.splitA 1584
              (.leaf 1504 1584 3712 3800 4161341815 4174688329 3455943606 3498751117)
              (.leaf 1584 1664 3712 3800 4147257427 4161341816 3455943606 3498751117))
            (.leaf 1504 1664 3800 3888 4147257427 4174688329 3411577036 3455943607)))
        (.leaf 1344 1664 3888 4064 4147257427 4199195479 3317914359 3411577038))
      (.splitB 3888
        (.splitA 1824
          (.splitB 3800
            (.leaf 1664 1824 3712 3800 4116844335 4147257429 3455943606 3498751117)
            (.leaf 1664 1824 3800 3888 4116844335 4147257429 3411577036 3455943607))
          (.splitB 3800
            (.leaf 1824 1984 3712 3800 4083382417 4116844337 3455943606 3498751117)
            (.leaf 1824 1984 3800 3888 4083382417 4116844337 3411577036 3455943607)))
        (.leaf 1664 1984 3888 4064 4083382417 4147257429 3317914359 3411577038)))
    (.splitA 1664
      (.splitB 4240
        (.leaf 1344 1664 4064 4240 4147257427 4199195479 3217196419 3317914361)
        (.splitA 1504
          (.leaf 1344 1504 4240 4416 4174688327 4199195479 3108737559 3217196422)
          (.leaf 1504 1664 4240 4416 4147257427 4174688329 3108737559 3217196422)))
      (.splitB 4240
        (.leaf 1664 1984 4064 4240 4083382417 4147257429 3217196419 3317914361)
        (.splitA 1824
          (.splitB 4328
            (.leaf 1664 1824 4240 4328 4116844335 4147257429 3163983027 3217196422)
            (.leaf 1664 1824 4328 4416 4116844335 4147257429 3108737559 3163983029))
          (.splitB 4328
            (.leaf 1824 1984 4240 4328 4083382417 4116844337 3163983027 3217196422)
            (.leaf 1824 1984 4328 4416 4083382417 4116844337 3108737559 3163983029)))))

private lemma leaf_ok_0 : leafOK 1344 1424 3712 3800 4187304019 4199195479 3455943606 3498751117 = true := by decide
private lemma leaf_ok_1 : leafOK 1424 1504 3712 3800 4174688327 4187304020 3455943606 3498751117 = true := by decide
private lemma leaf_ok_2 : leafOK 1344 1504 3800 3888 4174688327 4199195479 3411577036 3455943607 = true := by decide
private lemma leaf_ok_3 : leafOK 1504 1584 3712 3800 4161341815 4174688329 3455943606 3498751117 = true := by decide
private lemma leaf_ok_4 : leafOK 1584 1664 3712 3800 4147257427 4161341816 3455943606 3498751117 = true := by decide
private lemma leaf_ok_5 : leafOK 1504 1664 3800 3888 4147257427 4174688329 3411577036 3455943607 = true := by decide
private lemma leaf_ok_6 : leafOK 1344 1664 3888 4064 4147257427 4199195479 3317914359 3411577038 = true := by decide
private lemma leaf_ok_7 : leafOK 1664 1824 3712 3800 4116844335 4147257429 3455943606 3498751117 = true := by decide
private lemma leaf_ok_8 : leafOK 1664 1824 3800 3888 4116844335 4147257429 3411577036 3455943607 = true := by decide
private lemma leaf_ok_9 : leafOK 1824 1984 3712 3800 4083382417 4116844337 3455943606 3498751117 = true := by decide
private lemma leaf_ok_10 : leafOK 1824 1984 3800 3888 4083382417 4116844337 3411577036 3455943607 = true := by decide
private lemma leaf_ok_11 : leafOK 1664 1984 3888 4064 4083382417 4147257429 3317914359 3411577038 = true := by decide
private lemma leaf_ok_12 : leafOK 1344 1664 4064 4240 4147257427 4199195479 3217196419 3317914361 = true := by decide
private lemma leaf_ok_13 : leafOK 1344 1504 4240 4416 4174688327 4199195479 3108737559 3217196422 = true := by decide
private lemma leaf_ok_14 : leafOK 1504 1664 4240 4416 4147257427 4174688329 3108737559 3217196422 = true := by decide
private lemma leaf_ok_15 : leafOK 1664 1984 4064 4240 4083382417 4147257429 3217196419 3317914361 = true := by decide
private lemma leaf_ok_16 : leafOK 1664 1824 4240 4328 4116844335 4147257429 3163983027 3217196422 = true := by decide
private lemma leaf_ok_17 : leafOK 1664 1824 4328 4416 4116844335 4147257429 3108737559 3163983029 = true := by decide
private lemma leaf_ok_18 : leafOK 1824 1984 4240 4328 4083382417 4116844337 3163983027 3217196422 = true := by decide
private lemma leaf_ok_19 : leafOK 1824 1984 4328 4416 4083382417 4116844337 3108737559 3163983029 = true := by decide

private lemma mainTree_ok : treeCheck 1344 1984 3712 4416 mainTree = true := by
  simp only [mainTree, treeCheck, leaf_ok_0, leaf_ok_1, leaf_ok_2, leaf_ok_3, leaf_ok_4,
    leaf_ok_5, leaf_ok_6, leaf_ok_7, leaf_ok_8, leaf_ok_9, leaf_ok_10, leaf_ok_11, leaf_ok_12,
    leaf_ok_13, leaf_ok_14, leaf_ok_15, leaf_ok_16, leaf_ok_17, leaf_ok_18, leaf_ok_19]
  decide

private lemma tree_covers (t : BoxTree) (al ah bl bh : ℤ) (a b : ℝ)
    (ha : (al : ℝ) ≤ (D_val : ℝ) * a ∧ (D_val : ℝ) * a ≤ ah)
    (hb : (bl : ℝ) ≤ (D_val : ℝ) * b ∧ (D_val : ℝ) * b ≤ bh)
    (ht : treeCheck al ah bl bh t = true) :
    ∃ (al' ah' bl' bh' rl rh Rl Rh : ℤ),
      (al' : ℝ) ≤ (D_val : ℝ) * a ∧ (D_val : ℝ) * a ≤ ah' ∧
      (bl' : ℝ) ≤ (D_val : ℝ) * b ∧ (D_val : ℝ) * b ≤ bh' ∧
      leafOK al' ah' bl' bh' rl rh Rl Rh = true := by
  induction t generalizing al ah bl bh with
  | leaf al' ah' bl' bh' rl rh Rl Rh =>
    simp only [treeCheck, Bool.and_eq_true, beq_iff_eq] at ht
    rcases ht with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hok⟩
    exact ⟨al', ah', bl', bh', rl, rh, Rl, Rh, ha.1, ha.2, hb.1, hb.2, hok⟩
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

private lemma sqrt_box_inIV {al ah rl rh : ℤ} {a : ℝ}
    (hal0 : 0 ≤ al) (ha : (al : ℝ) ≤ (D_val : ℝ) * a ∧ (D_val : ℝ) * a ≤ ah)
    (hrl0 : 0 ≤ rl)
    (hlo : rl * rl * D_val * D_val ≤ (D_val * D_val - ah * ah) * S_val * S_val)
    (hhi : (D_val * D_val - al * al) * S_val * S_val ≤ rh * rh * D_val * D_val)
    (hrh0 : 0 ≤ rh) :
    InIV (rl, rh) (Real.sqrt (1 - a ^ 2)) := by
  have hDR : (0 : ℝ) < D_val := by exact_mod_cast D_pos
  have hal0R : (0 : ℝ) ≤ al := by exact_mod_cast hal0
  have hS2 : 0 < (S_val : ℝ) ^ 2 := by
    have : (0 : ℝ) < S_val := by exact_mod_cast S_pos
    positivity
  have hD2 : 0 < (D_val : ℝ) ^ 2 := by positivity
  have ha_sq_ub : (D_val : ℝ) ^ 2 * a ^ 2 ≤ (ah : ℝ) ^ 2 := by nlinarith [ha.1, ha.2, hal0R]
  have ha_sq_lb : (al : ℝ) ^ 2 ≤ (D_val : ℝ) ^ 2 * a ^ 2 := by nlinarith [ha.1, hal0R]
  have hloR : (rl : ℝ) ^ 2 * (D_val : ℝ) ^ 2 ≤ ((D_val : ℝ) ^ 2 - (ah : ℝ) ^ 2) * (S_val : ℝ) ^ 2 := by
    have hloZ : (rl : ℝ) * rl * D_val * D_val ≤ ((D_val : ℝ) * D_val - (ah : ℝ) * ah) * S_val * S_val := by
      exact_mod_cast hlo
    linarith
  have hhiR : ((D_val : ℝ) ^ 2 - (al : ℝ) ^ 2) * (S_val : ℝ) ^ 2 ≤ (rh : ℝ) ^ 2 * (D_val : ℝ) ^ 2 := by
    have hhiZ : ((D_val : ℝ) * D_val - (al : ℝ) * al) * S_val * S_val ≤ (rh : ℝ) * rh * D_val * D_val := by
      exact_mod_cast hhi
    linarith
  have hmid1 : ((D_val : ℝ) ^ 2 - (ah : ℝ) ^ 2) * (S_val : ℝ) ^ 2 ≤
      (D_val : ℝ) ^ 2 * (S_val : ℝ) ^ 2 * (1 - a ^ 2) := by
    have : (D_val : ℝ) ^ 2 - (ah : ℝ) ^ 2 ≤ (D_val : ℝ) ^ 2 * (1 - a ^ 2) := by linarith
    nlinarith [hS2]
  have hmid2 : (D_val : ℝ) ^ 2 * (S_val : ℝ) ^ 2 * (1 - a ^ 2) ≤
      ((D_val : ℝ) ^ 2 - (al : ℝ) ^ 2) * (S_val : ℝ) ^ 2 := by
    have : (D_val : ℝ) ^ 2 * (1 - a ^ 2) ≤ (D_val : ℝ) ^ 2 - (al : ℝ) ^ 2 := by linarith
    nlinarith [hS2]
  have h1a : ((rl : ℝ) ^ 2) ≤ (S_val : ℝ) ^ 2 * (1 - a ^ 2) := by
    have hprod : (rl : ℝ) ^ 2 * (D_val : ℝ) ^ 2 ≤ ((S_val : ℝ) ^ 2 * (1 - a ^ 2)) * (D_val : ℝ) ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right hprod hD2
  have h2a : (S_val : ℝ) ^ 2 * (1 - a ^ 2) ≤ (rh : ℝ) ^ 2 := by
    have hprod : ((S_val : ℝ) ^ 2 * (1 - a ^ 2)) * (D_val : ℝ) ^ 2 ≤ (rh : ℝ) ^ 2 * (D_val : ℝ) ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right hprod hD2
  have hS0 : (0 : ℝ) ≤ S_val := by exact_mod_cast S_pos.le
  have hrlR : (0 : ℝ) ≤ rl := by exact_mod_cast hrl0
  have hrhR : (0 : ℝ) ≤ rh := by exact_mod_cast hrh0
  have h1s : 0 ≤ 1 - a ^ 2 := by
    nlinarith [h1a, hS2, sq_nonneg (rl : ℝ)]
  rw [InIV, ← Real.sqrt_sq hS0, ← Real.sqrt_mul (sq_nonneg (S_val : ℝ))]
  constructor
  · exact (Real.le_sqrt hrlR (mul_nonneg (sq_nonneg _) h1s)).2 h1a
  · exact (Real.sqrt_le_iff).2 ⟨hrhR, h2a⟩

private lemma gt_of_inIV_rat {iv : IV} {x : ℝ} {n d : ℤ} (hd : 0 < d)
    (hx : InIV iv x) (hlt : (iRat n d).2 < iv.1) : (n : ℝ) / d < x := by
  have hr := inIV_iRat n d hd
  have hSR : (0 : ℝ) < S_val := by exact_mod_cast S_pos
  have hltR : ((iRat n d).2 : ℝ) < iv.1 := by exact_mod_cast hlt
  nlinarith [hr.2, hx.1, hSR]

private lemma lt_of_inIV_rat {iv : IV} {x : ℝ} {n d : ℤ} (hd : 0 < d)
    (hx : InIV iv x) (hlt : iv.2 < (iRat n d).1) : x < (n : ℝ) / d := by
  have hr := inIV_iRat n d hd
  have hSR : (0 : ℝ) < S_val := by exact_mod_cast S_pos
  have hltR : (iv.2 : ℝ) < (iRat n d).1 := by exact_mod_cast hlt
  nlinarith [hr.1, hx.2, hSR]

private lemma pos_of_inIV {iv : IV} {x : ℝ} (hx : InIV iv x) (h : 0 < iv.1) : 0 < x := by
  have hSR : (0 : ℝ) < S_val := by exact_mod_cast S_pos
  have hR : (0 : ℝ) < iv.1 := by exact_mod_cast h
  nlinarith [hx.1, hSR]

private lemma neg_of_inIV {iv : IV} {x : ℝ} (hx : InIV iv x) (h : iv.2 < 0) : x < 0 := by
  have hSR : (0 : ℝ) < S_val := by exact_mod_cast S_pos
  have hR : (iv.2 : ℝ) < 0 := by exact_mod_cast h
  nlinarith [hx.2, hSR]

private lemma inIV_matStep {A11 A12 A22 : ℝ} {acc : IV × IV × IV}
    (m : ℕ) {mult : ℤ} {t x1 x2 t11 t12 t22 : IV} {T X1 X2 T11 T12 T22 : ℝ}
    (hacc : InIV acc.1 A11 ∧ InIV acc.2.1 A12 ∧ InIV acc.2.2 A22)
    (ht : InIV t T) (hx1 : InIV x1 X1) (hx2 : InIV x2 X2)
    (ht11 : InIV t11 T11) (ht12 : InIV t12 T12) (ht22 : InIV t22 T22) :
    let op := 1 + T
    let wt := (mult : ℝ) * op ^ m
    InIV (matStep m acc mult t x1 x2 t11 t12 t22).1
      (A11 + wt * (op * T11 + ((m : ℝ) + 1) * X1 ^ 2)) ∧
    InIV (matStep m acc mult t x1 x2 t11 t12 t22).2.1
      (A12 + wt * (op * T12 + ((m : ℝ) + 1) * (X1 * X2))) ∧
    InIV (matStep m acc mult t x1 x2 t11 t12 t22).2.2
      (A22 + wt * (op * T22 + ((m : ℝ) + 1) * X2 ^ 2)) := by
  have hone : InIV (iRat 1 1) (1 : ℝ) := by
    have h := inIV_iRat 1 1 (by decide)
    norm_num at h
    exact h
  have hop := inIV_iAdd hone ht
  have hwt := inIV_iScale (k := mult) (inIV_iPow hop m)
  have hm1 : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have he11 := inIV_iAdd (inIV_iMul hop ht11) (hm1 ▸ inIV_iScale (k := (m + 1 : ℤ)) (inIV_iSq hx1))
  have he12 := inIV_iAdd (inIV_iMul hop ht12) (hm1 ▸ inIV_iScale (k := (m + 1 : ℤ)) (inIV_iMul hx1 hx2))
  have he22 := inIV_iAdd (inIV_iMul hop ht22) (hm1 ▸ inIV_iScale (k := (m + 1 : ℤ)) (inIV_iSq hx2))
  exact ⟨inIV_iAdd hacc.1 (inIV_iMul hwt he11),
         inIV_iAdd hacc.2.1 (inIV_iMul hwt he12),
         inIV_iAdd hacc.2.2 (inIV_iMul hwt he22)⟩

private def rTerm (u v : ℝ) (m : ℕ) (mult t x1 x2 t11 t12 t22 : ℝ) : ℝ :=
  mult * (1 + t) ^ m * ((1 + t) * (u ^ 2 * t11 + 2 * u * v * t12 + v ^ 2 * t22) +
    ((m : ℝ) + 1) * (u * x1 + v * x2) ^ 2)

private def mStep11 (m : ℕ) (a11 : IV) (mult : ℤ) (t x1 t11 : IV) : IV :=
  let op := iAdd (iRat 1 1) t
  iAdd a11 (iMul (iScale mult (iPow op m)) (iAdd (iMul op t11) (iScale (m + 1 : ℤ) (iSq x1))))

private def mStep12 (m : ℕ) (a12 : IV) (mult : ℤ) (t x1 x2 t12 : IV) : IV :=
  let op := iAdd (iRat 1 1) t
  iAdd a12 (iMul (iScale mult (iPow op m)) (iAdd (iMul op t12) (iScale (m + 1 : ℤ) (iMul x1 x2))))

private lemma matStep_11 (m : ℕ) (acc : IV × IV × IV) (mult : ℤ) (t x1 x2 t11 t12 t22 : IV) :
    (matStep m acc mult t x1 x2 t11 t12 t22).1 = mStep11 m acc.1 mult t x1 t11 := rfl

private lemma matStep_12 (m : ℕ) (acc : IV × IV × IV) (mult : ℤ) (t x1 x2 t11 t12 t22 : IV) :
    (matStep m acc mult t x1 x2 t11 t12 t22).2.1 = mStep12 m acc.2.1 mult t x1 x2 t12 := rfl

private lemma matStep_22 (m : ℕ) (acc : IV × IV × IV) (mult : ℤ) (t x1 x2 t11 t12 t22 : IV) :
    (matStep m acc mult t x1 x2 t11 t12 t22).2.2 = mStep11 m acc.2.2 mult t x2 t22 := rfl

private lemma inIV_mStep11 {A11 : ℝ} {a11 : IV} (m : ℕ) {mult : ℤ} {t x1 t11 : IV} {T X1 T11 : ℝ}
    (ha : InIV a11 A11) (ht : InIV t T) (hx1 : InIV x1 X1) (ht11 : InIV t11 T11)
    (hone : InIV (iRat 1 1) (1 : ℝ)) :
    InIV (mStep11 m a11 mult t x1 t11)
      (A11 + (mult : ℝ) * (1 + T) ^ m * ((1 + T) * T11 + ((m : ℝ) + 1) * X1 ^ 2)) := by
  have hop := inIV_iAdd hone ht
  have hwt := inIV_iScale (k := mult) (inIV_iPow hop m)
  have hm1 : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have he11 := inIV_iAdd (inIV_iMul hop ht11) (hm1 ▸ inIV_iScale (k := (m + 1 : ℤ)) (inIV_iSq hx1))
  exact inIV_iAdd ha (inIV_iMul hwt he11)

private lemma inIV_mStep12 {A12 : ℝ} {a12 : IV} (m : ℕ) {mult : ℤ} {t x1 x2 t12 : IV} {T X1 X2 T12 : ℝ}
    (ha : InIV a12 A12) (ht : InIV t T) (hx1 : InIV x1 X1) (hx2 : InIV x2 X2) (ht12 : InIV t12 T12)
    (hone : InIV (iRat 1 1) (1 : ℝ)) :
    InIV (mStep12 m a12 mult t x1 x2 t12)
      (A12 + (mult : ℝ) * (1 + T) ^ m * ((1 + T) * T12 + ((m : ℝ) + 1) * (X1 * X2))) := by
  have hop := inIV_iAdd hone ht
  have hwt := inIV_iScale (k := mult) (inIV_iPow hop m)
  have hm1 : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have he12 := inIV_iAdd (inIV_iMul hop ht12) (hm1 ▸ inIV_iScale (k := (m + 1 : ℤ)) (inIV_iMul hx1 hx2))
  exact inIV_iAdd ha (inIV_iMul hwt he12)

private lemma quadR_stepR (u v : ℝ) (m : ℕ) (A11 A12 A22 mult T X1 X2 T11 T12 T22 : ℝ) :
    let q := (A11 + mult * (1 + T) ^ m * ((1 + T) * T11 + ((m : ℝ) + 1) * X1 ^ 2),
              A12 + mult * (1 + T) ^ m * ((1 + T) * T12 + ((m : ℝ) + 1) * (X1 * X2)),
              A22 + mult * (1 + T) ^ m * ((1 + T) * T22 + ((m : ℝ) + 1) * X2 ^ 2))
    u ^ 2 * q.1 + 2 * u * v * q.2.1 + v ^ 2 * q.2.2 =
      (u ^ 2 * A11 + 2 * u * v * A12 + v ^ 2 * A22) + rTerm u v m mult T X1 X2 T11 T12 T22 := by
  simp only [rTerm]
  ring

private lemma m451_small_m_pos (L : LeafIVs) (m : ℕ)
    (u v a b ua vb c d p q hA hB hC d1 d2 d12 : ℝ)
    (ha_rat : InIV L.aIV a) (hb_rat : InIV L.bIV b)
    (hua_iv : InIV L.u ua) (hvb_iv : InIV L.v vb)
    (hc_iv : InIV L.c c) (hd_iv : InIV L.d d)
    (hp_iv : InIV L.p p) (hq_iv : InIV L.q q)
    (hhA_iv : InIV L.hA hA) (hhC_iv : InIV L.hC hC) (hhB_iv : InIV L.hB hB)
    (hd1_iv : InIV L.d1 d1) (hd2_iv : InIV L.d2 d2) (hd12_iv : InIV L.d12 d12)
    (hm1 : 0 < (evalMatAt L m).1.1)
    (hm2 : 0 < (iSub (iMul (evalMatAt L m).1 (evalMatAt L m).2.2) (iSq (evalMatAt L m).2.1)).1)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < rTerm u v m 1 a 1 0 0 0 0 + rTerm u v m 1 (-b) 0 (-1) 0 0 0 +
        rTerm u v m 1 ua (3 * a) 0 3 0 0 + rTerm u v m 1 vb 0 (3 * b) 0 0 3 +
        rTerm u v m 2 c (-p) (-q) (-hA) (-hC) (-hB) +
        rTerm u v m 1 d d1 d2 (2 * hA) d12 (2 * hB) := by
  have h0 : InIV (iRat 0 1) (0 : ℝ) := by convert inIV_iRat 0 1 (by decide) using 1; norm_num
  have h1 : InIV (iRat 1 1) (1 : ℝ) := by convert inIV_iRat 1 1 (by decide) using 1; norm_num
  have hn1 : InIV (iRat (-1) 1) (-1 : ℝ) := by convert inIV_iRat (-1) 1 (by decide) using 1; norm_num
  have h3 : InIV (iRat 3 1) (3 : ℝ) := by convert inIV_iRat 3 1 (by decide) using 1; norm_num
  let stepR (A11 A12 A22 : ℝ) (mult : ℝ) (T X1 X2 T11 T12 T22 : ℝ) :=
    (A11 + mult * (1 + T) ^ m * ((1 + T) * T11 + ((m : ℝ) + 1) * X1 ^ 2),
     A12 + mult * (1 + T) ^ m * ((1 + T) * T12 + ((m : ℝ) + 1) * (X1 * X2)),
     A22 + mult * (1 + T) ^ m * ((1 + T) * T22 + ((m : ℝ) + 1) * X2 ^ 2))
  let q1 := stepR 0 0 0 1 a 1 0 0 0 0
  let q2 := stepR q1.1 q1.2.1 q1.2.2 1 (-b) 0 (-1) 0 0 0
  let q3 := stepR q2.1 q2.2.1 q2.2.2 1 ua (3 * a) 0 3 0 0
  let q4 := stepR q3.1 q3.2.1 q3.2.2 1 vb 0 (3 * b) 0 0 3
  let q5 := stepR q4.1 q4.2.1 q4.2.2 2 c (-p) (-q) (-hA) (-hC) (-hB)
  let q6 := stepR q5.1 q5.2.1 q5.2.2 1 d d1 d2 (2 * hA) d12 (2 * hB)
  have hR11 : InIV (evalMatAt L m).1 q6.1 := by
    unfold evalMatAt
    rw [matStep_11, matStep_11, matStep_11, matStep_11, matStep_11, matStep_11]
    exact inIV_mStep11 m (inIV_mStep11 m (inIV_mStep11 m (inIV_mStep11 m (inIV_mStep11 m (inIV_mStep11 m h0 ha_rat h1 h0 h1) (inIV_iNeg hb_rat) h0 h0 h1) hua_iv (inIV_iScale ha_rat) h3 h1) hvb_iv h0 h0 h1) hc_iv (inIV_iNeg hp_iv) (inIV_iNeg hhA_iv) h1) hd_iv hd1_iv (inIV_iScale hhA_iv) h1
  have hR12 : InIV (evalMatAt L m).2.1 q6.2.1 := by
    unfold evalMatAt
    rw [matStep_12, matStep_12, matStep_12, matStep_12, matStep_12, matStep_12]
    exact inIV_mStep12 m (inIV_mStep12 m (inIV_mStep12 m (inIV_mStep12 m (inIV_mStep12 m (inIV_mStep12 m h0 ha_rat h1 h0 h0 h1) (inIV_iNeg hb_rat) h0 hn1 h0 h1) hua_iv (inIV_iScale ha_rat) h0 h0 h1) hvb_iv h0 (inIV_iScale hb_rat) h0 h1) hc_iv (inIV_iNeg hp_iv) (inIV_iNeg hq_iv) (inIV_iNeg hhC_iv) h1) hd_iv hd1_iv hd2_iv hd12_iv h1
  have hR22 : InIV (evalMatAt L m).2.2 q6.2.2 := by
    unfold evalMatAt
    rw [matStep_22, matStep_22, matStep_22, matStep_22, matStep_22, matStep_22]
    exact inIV_mStep11 m (inIV_mStep11 m (inIV_mStep11 m (inIV_mStep11 m (inIV_mStep11 m (inIV_mStep11 m h0 ha_rat h0 h0 h1) (inIV_iNeg hb_rat) hn1 h0 h1) hua_iv h0 h0 h1) hvb_iv (inIV_iScale hb_rat) h3 h1) hc_iv (inIV_iNeg hq_iv) (inIV_iNeg hhB_iv) h1) hd_iv hd2_iv (inIV_iScale hhB_iv) h1
  have hH11_pos : 0 < q6.1 := pos_of_inIV hR11 hm1
  have hdet_iv : InIV (iSub (iMul (evalMatAt L m).1 (evalMatAt L m).2.2) (iSq (evalMatAt L m).2.1)) (q6.1 * q6.2.2 - q6.2.1 ^ 2) :=
    inIV_iSub (inIV_iMul hR11 hR22) (inIV_iSq hR12)
  have hdet_pos : 0 < q6.1 * q6.2.2 - q6.2.1 ^ 2 := pos_of_inIV hdet_iv hm2
  have hquad_pos : 0 < u ^ 2 * q6.1 + 2 * u * v * q6.2.1 + v ^ 2 * q6.2.2 := by
    have hid : q6.1 * (u ^ 2 * q6.1 + 2 * u * v * q6.2.1 + v ^ 2 * q6.2.2) =
        (u * q6.1 + v * q6.2.1) ^ 2 + (q6.1 * q6.2.2 - q6.2.1 ^ 2) * v ^ 2 := by ring
    have hrhs : 0 < (u * q6.1 + v * q6.2.1) ^ 2 + (q6.1 * q6.2.2 - q6.2.1 ^ 2) * v ^ 2 := by
      rcases huv with hu | hv
      · by_cases hv0 : v = 0
        · subst hv0
          rw [zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
          exact sq_pos_iff.mpr (mul_ne_zero hu hH11_pos.ne')
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet_pos (sq_pos_iff.mpr hv0))
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet_pos (sq_pos_iff.mpr hv))
    exact (mul_pos_iff_of_pos_left hH11_pos).mp (by rw [hid]; exact hrhs)
  have hsum : u ^ 2 * q6.1 + 2 * u * v * q6.2.1 + v ^ 2 * q6.2.2 =
      rTerm u v m 1 a 1 0 0 0 0 + rTerm u v m 1 (-b) 0 (-1) 0 0 0 +
      rTerm u v m 1 ua (3 * a) 0 3 0 0 + rTerm u v m 1 vb 0 (3 * b) 0 0 3 +
      rTerm u v m 2 c (-p) (-q) (-hA) (-hC) (-hB) +
      rTerm u v m 1 d d1 d2 (2 * hA) d12 (2 * hB) := by
    rw [quadR_stepR u v m q5.1 q5.2.1 q5.2.2 1 d d1 d2 (2 * hA) d12 (2 * hB)]
    rw [quadR_stepR u v m q4.1 q4.2.1 q4.2.2 2 c (-p) (-q) (-hA) (-hC) (-hB)]
    rw [quadR_stepR u v m q3.1 q3.2.1 q3.2.2 1 vb 0 (3 * b) 0 0 3]
    rw [quadR_stepR u v m q2.1 q2.2.1 q2.2.2 1 ua (3 * a) 0 3 0 0]
    rw [quadR_stepR u v m q1.1 q1.2.1 q1.2.2 1 (-b) 0 (-1) 0 0 0]
    rw [quadR_stepR u v m 0 0 0 1 a 1 0 0 0 0]
    ring
  linarith [hquad_pos, hsum]

private lemma leaf_sound {al ah bl bh rl rh Rl Rh : ℤ} {a b : ℝ}
    (ha : (al : ℝ) ≤ (D_val : ℝ) * a ∧ (D_val : ℝ) * a ≤ ah)
    (hb : (bl : ℝ) ≤ (D_val : ℝ) * b ∧ (D_val : ℝ) * b ≤ bh)
    (hok : leafOK al ah bl bh rl rh Rl Rh = true) :
    let r := Real.sqrt (1 - a ^ 2)
    let R := Real.sqrt (1 - b ^ 2)
    let w := r * R
    let x := a / r
    let y := b / R
    let A := a * R / r
    let B := b * r / R
    let ua := (3 * a ^ 2 - 1) / 2
    let vb := (3 * b ^ 2 - 1) / 2
    let c := -a * b + w / 2
    let d := -a * b - w
    let p := b + A / 2
    let q := a + B / 2
    let hA := R / (2 * r ^ 3)
    let hB := r / (2 * R ^ 3)
    let hC := 1 - a * b / (2 * w)
    let P := -(4 * x ^ 4 + 8 * x ^ 3 * y + 12 * x ^ 2 * y ^ 2 - 3 * x ^ 2 +
      8 * x * y ^ 3 - 12 * x * y + 4 * y ^ 4 - 3 * y ^ 2) / 8
    let Py := -x ^ 3 - 3 * x ^ 2 * y - 3 * x * y ^ 2 + 3 / 2 * x - 2 * y ^ 3 + 3 / 4 * y;
    -(1 / 10 : ℝ) < w * P ∧ (bl = 3712 → 0 < w * P) ∧
    (1 / 2 : ℝ) < q ∧ hB < (3 / 2 : ℝ) ∧ -(1 / 2 : ℝ) < hA * hB - hC ^ 2 ∧
    c < (31 / 100 : ℝ) ∧
    -y * P + (1 + y ^ 2) * Py + (4 / 5 : ℝ) * (x + y / 2) < 0 ∧
    0 < -y * P + (1 + y ^ 2) * Py + 5 * (x + y / 2) ∧
    0 < 1 + c ∧ 0 < 1 + d ∧ 3712 ≤ bl ∧
    ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → ∀ m : ℕ, m < 13 →
      0 < rTerm u v m 1 a 1 0 0 0 0 + rTerm u v m 1 (-b) 0 (-1) 0 0 0 +
          rTerm u v m 1 ua (3 * a) 0 3 0 0 + rTerm u v m 1 vb 0 (3 * b) 0 0 3 +
          rTerm u v m 2 c (-p) (-q) (-hA) (-hC) (-hB) +
          rTerm u v m 1 d (-b + A) (-a + B) (2 * hA) (-1 - a * b / w) (2 * hB) := by
  intro r R w x y A B ua vb c d p q hA hB hC P Py
  unfold leafOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hr_ok, hR_ok⟩, Lpre⟩, hops⟩, htail⟩, hmats⟩
  rcases hr_ok with ⟨⟨⟨⟨hal0, hr0⟩, hrle⟩, hrlo⟩, hrhi⟩
  rcases hR_ok with ⟨⟨⟨⟨hbl0, hR0⟩, hRle⟩, hRlo⟩, hRhi⟩
  have hDR : (0 : ℝ) < D_val := by exact_mod_cast D_pos
  have ha_rat : InIV ((iRat al D_val).1, (iRat ah D_val).2) a := by
    have hl := inIV_iRat al D_val D_pos
    have hr := inIV_iRat ah D_val D_pos
    constructor
    · exact le_trans hl.1 (mul_le_mul_of_nonneg_left ((div_le_iff₀ hDR).mpr (by linarith [ha.1])) (by exact_mod_cast S_pos.le))
    · exact le_trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hDR).mpr (by linarith [ha.2])) (by exact_mod_cast S_pos.le)) hr.2
  have hb_rat : InIV ((iRat bl D_val).1, (iRat bh D_val).2) b := by
    have hl := inIV_iRat bl D_val D_pos
    have hr := inIV_iRat bh D_val D_pos
    constructor
    · exact le_trans hl.1 (mul_le_mul_of_nonneg_left ((div_le_iff₀ hDR).mpr (by linarith [hb.1])) (by exact_mod_cast S_pos.le))
    · exact le_trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hDR).mpr (by linarith [hb.2])) (by exact_mod_cast S_pos.le)) hr.2
  have hr_iv := sqrt_box_inIV hal0 ha hr0 hrlo hrhi (le_trans hr0 hrle)
  have hR_iv := sqrt_box_inIV hbl0 hb hR0 hRlo hRhi (le_trans hR0 hRle)
  let L := mkLeafIVs al ah bl bh rl rh Rl Rh
  change L.preOK = true at Lpre
  simp only [L, mkLeafIVs, Bool.and_eq_true, decide_eq_true_eq] at Lpre
  rcases Lpre with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pa0, pb0⟩, pr0⟩, pR0⟩, pw0⟩, paR0⟩, pbr0⟩, pab0⟩, pr30⟩, pR30⟩, pw20⟩
  have hw_iv : InIV L.wIV w := inIV_iMul hr_iv hR_iv
  have haR_iv := inIV_iMul ha_rat hR_iv
  have hbr_iv := inIV_iMul hb_rat hr_iv
  have hab_iv := inIV_iMul ha_rat hb_rat
  have h1_iv : InIV (iRat 1 1) (1 : ℝ) := by
    have h := inIV_iRat 1 1 (by decide)
    norm_num at h
    exact h
  have hx_iv : InIV L.x x := inIV_iDivPos pa0 pr0 ha_rat hr_iv
  have hy_iv : InIV L.y y := inIV_iDivPos pb0 pR0 hb_rat hR_iv
  have hA_iv : InIV L.A A := inIV_iDivPos paR0 pr0 haR_iv hr_iv
  have hB_iv : InIV L.B B := inIV_iDivPos pbr0 pR0 hbr_iv hR_iv
  have hua_iv : InIV L.u ua :=
    inIV_iDivInt (by decide) (inIV_iSub (inIV_iScale (inIV_iSq ha_rat)) h1_iv)
  have hvb_iv : InIV L.v vb :=
    inIV_iDivInt (by decide) (inIV_iSub (inIV_iScale (inIV_iSq hb_rat)) h1_iv)
  have hc_iv : InIV L.c c := by
    have h := inIV_iSub (inIV_iDivInt (d := 2) (by decide) hw_iv) hab_iv
    rwa [show w / ((2 : ℤ) : ℝ) - a * b = c by norm_num [c]; ring] at h
  have hd_iv : InIV L.d d := by
    have h := inIV_iSub (inIV_iNeg hw_iv) hab_iv
    rwa [show -w - a * b = d by simp only [d]; ring] at h
  have hp_iv : InIV L.p p := inIV_iAdd hb_rat (inIV_iDivInt (by decide) hA_iv)
  have hq_iv : InIV L.q q := inIV_iAdd ha_rat (inIV_iDivInt (by decide) hB_iv)
  have hhA_iv : InIV L.hA hA := inIV_iDivPos pR0.le pr30 hR_iv (inIV_iScale (inIV_iPow hr_iv 3))
  have hhB_iv : InIV L.hB hB := inIV_iDivPos pr0.le pR30 hr_iv (inIV_iScale (inIV_iPow hR_iv 3))
  have hhC_iv : InIV L.hC hC :=
    inIV_iSub h1_iv (inIV_iDivPos pab0 pw20 hab_iv (inIV_iScale hw_iv))
  have hx2 := inIV_iSq hx_iv
  have hx3 : InIV (iMul L.x (iSq L.x)) (x ^ 3) := by
    have h := inIV_iMul hx_iv hx2
    rwa [show x * x ^ 2 = x ^ 3 from by ring] at h
  have hx4 : InIV (iSq (iSq L.x)) (x ^ 4) := by
    have h := inIV_iSq hx2
    rwa [show (x ^ 2) ^ 2 = x ^ 4 from by ring] at h
  have hy2 := inIV_iSq hy_iv
  have hy3 : InIV (iMul L.y (iSq L.y)) (y ^ 3) := by
    have h := inIV_iMul hy_iv hy2
    rwa [show y * y ^ 2 = y ^ 3 from by ring] at h
  have hy4 : InIV (iSq (iSq L.y)) (y ^ 4) := by
    have h := inIV_iSq hy2
    rwa [show (y ^ 2) ^ 2 = y ^ 4 from by ring] at h
  have hPnum_iv : InIV _ (4 * x ^ 4 + 8 * (x ^ 3 * y) + (12 * (x ^ 2 * y ^ 2) - 3 * x ^ 2 +
      (8 * (x * y ^ 3) - 12 * (x * y) + (4 * y ^ 4 - 3 * y ^ 2)))) :=
    inIV_iAdd (inIV_iAdd (inIV_iScale hx4) (inIV_iScale (inIV_iMul hx3 hy_iv)))
      (inIV_iAdd (inIV_iSub (inIV_iScale (inIV_iMul hx2 hy2)) (inIV_iScale hx2))
        (inIV_iAdd (inIV_iSub (inIV_iScale (inIV_iMul hx_iv hy3)) (inIV_iScale (inIV_iMul hx_iv hy_iv)))
          (inIV_iSub (inIV_iScale hy4) (inIV_iScale hy2))))
  have hP_eq : P = -(4 * x ^ 4 + 8 * (x ^ 3 * y) + (12 * (x ^ 2 * y ^ 2) - 3 * x ^ 2 +
      (8 * (x * y ^ 3) - 12 * (x * y) + (4 * y ^ 4 - 3 * y ^ 2)))) / 8 := by simp only [P]; ring
  have hP_iv : InIV L.P P := by rw [hP_eq, neg_div]; exact inIV_iNeg (inIV_iDivInt (by decide) hPnum_iv)
  have hPy_eq : Py = (-(x ^ 3) - (3 * (x ^ 2 * y) + 3 * (x * y ^ 2))) +
      (3 * x / 2 + (3 * y / 4 - 2 * y ^ 3)) := by simp only [Py]; ring
  have hPy_iv : InIV L.Py Py := by
    rw [hPy_eq]
    exact inIV_iAdd (inIV_iSub (inIV_iNeg hx3) (inIV_iAdd (inIV_iScale (inIV_iMul hx2 hy_iv))
      (inIV_iScale (inIV_iMul hx_iv hy2))))
      (inIV_iAdd (inIV_iDivInt (by decide) (inIV_iScale hx_iv))
        (inIV_iSub (inIV_iDivInt (by decide) (inIV_iScale hy_iv)) (inIV_iScale hy3)))
  have hwP_iv : InIV L.wP (w * P) := inIV_iMul hw_iv hP_iv
  have hdetH_iv : InIV L.detH (hA * hB - hC ^ 2) :=
    inIV_iSub (inIV_iMul hhA_iv hhB_iv) (inIV_iSq hhC_iv)
  have hbase_iv := inIV_iAdd (inIV_iNeg (inIV_iMul hy_iv hP_iv))
    (inIV_iMul (inIV_iAdd h1_iv hy2) hPy_iv)
  have hxy_iv := inIV_iAdd hx_iv (inIV_iDivInt (d := 2) (by decide) hy_iv)
  have hslope0_iv : InIV L.slope0 (-y * P + (1 + y ^ 2) * Py + (4 / 5 : ℝ) * (x + y / 2)) := by
    have h := inIV_iAdd hbase_iv (inIV_iDivInt (d := 5) (by decide) (inIV_iScale (k := 4) hxy_iv))
    rwa [show -(y * P) + (1 + y ^ 2) * Py + ((4 : ℤ) : ℝ) * (x + y / ((2 : ℤ) : ℝ)) / ((5 : ℤ) : ℝ) =
      -y * P + (1 + y ^ 2) * Py + (4 / 5 : ℝ) * (x + y / 2) by norm_num; ring] at h
  have hslope5_iv : InIV L.slope5 (-y * P + (1 + y ^ 2) * Py + 5 * (x + y / 2)) := by
    have h := inIV_iAdd hbase_iv (inIV_iScale (k := 5) hxy_iv)
    rwa [show -(y * P) + (1 + y ^ 2) * Py + ((5 : ℤ) : ℝ) * (x + y / ((2 : ℤ) : ℝ)) =
      -y * P + (1 + y ^ 2) * Py + 5 * (x + y / 2) by norm_num] at h
  rcases htail with ⟨⟨⟨⟨⟨⟨⟨⟨ht1, ht2⟩, ht3⟩, ht4⟩, ht5⟩, ht6⟩, ht7⟩, hbl3712⟩, ht8⟩
  rcases hops with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hc_op⟩, hd_op⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbl3712, ?_⟩
  · have h := gt_of_inIV_rat (by decide) hwP_iv ht1; norm_num at h ⊢; exact h
  · intro hbl
    have hbeq : (bl == 3712) = true := beq_iff_eq.mpr hbl
    simp only [hbeq, ite_true, decide_eq_true_eq] at ht8
    exact pos_of_inIV hwP_iv ht8
  · have h := gt_of_inIV_rat (by decide) hq_iv ht2; norm_num at h ⊢; exact h
  · have h := lt_of_inIV_rat (by decide) hhB_iv ht3; norm_num at h ⊢; exact h
  · have h := gt_of_inIV_rat (by decide) hdetH_iv ht4; norm_num at h ⊢; exact h
  · have h := lt_of_inIV_rat (by decide) hc_iv ht5; norm_num at h ⊢; exact h
  · exact neg_of_inIV hslope0_iv ht6
  · exact pos_of_inIV hslope5_iv ht7
  · exact pos_of_inIV (inIV_iAdd h1_iv hc_iv) hc_op
  · exact pos_of_inIV (inIV_iAdd h1_iv hd_iv) hd_op
  · intro u v huv m hm
    rw [List.all_eq_true] at hmats
    have hm_ok := hmats m (List.mem_range.mpr hm)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm_ok
    have hd1_iv : InIV L.d1 (-b + A) := by
      have h := inIV_iSub hA_iv hb_rat
      rwa [show A - b = -b + A from by ring] at h
    have hd2_iv : InIV L.d2 (-a + B) := by
      have h := inIV_iSub hB_iv ha_rat
      rwa [show B - a = -a + B from by ring] at h
    have hd12_iv : InIV L.d12 (-1 - a * b / w) :=
      inIV_iSub (by have hn1 := inIV_iRat (-1) 1 (by decide); norm_num at hn1; exact hn1) (inIV_iDivPos pab0 pw0 hab_iv hw_iv)
    exact m451_small_m_pos L m u v a b ua vb c d p q hA hB hC (-b + A) (-a + B) (-1 - a * b / w)
      ha_rat hb_rat hua_iv hvb_iv hc_iv hd_iv hp_iv hq_iv hhA_iv hhC_iv hhB_iv hd1_iv hd2_iv hd12_iv
      hm_ok.1 hm_ok.2 huv

private lemma deriv_bc_D (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1 / 3)
    (ha_cube : 3 * a ^ 3 - 9 * a ^ 2 - 3 * a + 1 ≤ 0) :
    let r := Real.sqrt (1 - a ^ 2)
    let b := (1 - 5 * a ^ 2) / (1 + 3 * a ^ 2)
    let R := Real.sqrt (1 - b ^ 2)
    let w := r * R
    let x := a / r
    let y := b / R
    let P := -(4 * x ^ 4 + 8 * x ^ 3 * y + 12 * x ^ 2 * y ^ 2 - 3 * x ^ 2 +
      8 * x * y ^ 3 - 12 * x * y + 4 * y ^ 4 - 3 * y ^ 2) / 8;
    -a * b + w / 2 = a ∧ 0 ≤ w * P := by
  intro r b R w x y P
  have ha1lt : a < 1 := by linarith
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1a
  have hr2 : r ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1a.le
  have hden : 0 < 1 + 3 * a ^ 2 := by positivity
  have hb1 : 1 - b ^ 2 = 16 * a ^ 2 * (1 - a ^ 2) / (1 + 3 * a ^ 2) ^ 2 := by
    dsimp only [b]
    field_simp [hden.ne']
    ring
  have hR_eq : R = 4 * a * r / (1 + 3 * a ^ 2) := by
    dsimp only [R]
    rw [Real.sqrt_eq_iff_mul_self_eq]
    · rw [hb1, ← hr2]; field_simp [hden.ne']; ring
    · rw [hb1]; positivity
    · exact div_nonneg (by positivity) hden.le
  have hc : -a * b + w / 2 = a := by
    change -a * b + r * R / 2 = a
    rw [hR_eq]
    simp only [b]
    field_simp [hden.ne']
    nlinarith [hr2]
  refine ⟨hc, ?_⟩
  have hD_eq : w * P = -(3 * a ^ 3 - 9 * a ^ 2 - 3 * a + 1) * (3 * a ^ 3 + 9 * a ^ 2 - 3 * a - 1) /
      (128 * a ^ 3 * (a - 1) * (a + 1)) := by
    change r * R * P = _
    simp only [P, x, y, b]
    rw [hR_eq]
    field_simp [ha0.ne', hr_pos.ne', hden.ne', (show a - 1 ≠ 0 by linarith), (show a + 1 ≠ 0 by linarith)]
    rw [hr2]
    ring
  rw [hD_eq]
  have hfac2 : 3 * a ^ 3 + 9 * a ^ 2 - 3 * a - 1 ≤ 0 := by
    have h1 : 9 * a ^ 2 - 1 ≤ 0 := by nlinarith
    have h2 : a ^ 2 - 1 ≤ 0 := by nlinarith
    have h3 : 3 * a * (a ^ 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h2
    linarith [show 3 * a ^ 3 + 9 * a ^ 2 - 3 * a - 1 = 3 * a * (a ^ 2 - 1) + (9 * a ^ 2 - 1) by ring]
  have hnum : -(3 * a ^ 3 - 9 * a ^ 2 - 3 * a + 1) * (3 * a ^ 3 + 9 * a ^ 2 - 3 * a - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hfac2
  have hden_neg : 128 * a ^ 3 * (a - 1) * (a + 1) < 0 := by nlinarith [pow_pos ha0 3]
  exact div_nonneg_of_nonpos hnum hden_neg.le

private lemma D_of_root {a b : ℝ} (ha : a ∈ Set.Icc (21 / 100 : ℝ) (31 / 100))
    (hb : b ∈ Set.Icc (58 / 100 : ℝ) (69 / 100))
    (ha_cube : 3 * a ^ 3 - 9 * a ^ 2 - 3 * a + 1 ≤ 0) :
    let r := Real.sqrt (1 - a ^ 2)
    let R := Real.sqrt (1 - b ^ 2)
    let w := r * R
    let x := a / r
    let y := b / R
    let c := -a * b + w / 2
    let P := -(4 * x ^ 4 + 8 * x ^ 3 * y + 12 * x ^ 2 * y ^ 2 - 3 * x ^ 2 +
      8 * x * y ^ 3 - 12 * x * y + 4 * y ^ 4 - 3 * y ^ 2) / 8
    let D := w * P
    (a ≤ c → (4 / 5 : ℝ) * (c - a) ≤ D) ∧ (c < a → -(5 : ℝ) * (a - c) ≤ D) := by
  intro r R w x y c P D
  have ha0 : 0 < a := by linarith [ha.1]
  have ha13 : a ≤ 1 / 3 := by linarith [ha.2]
  have ha_tree : (1344 : ℝ) ≤ (D_val : ℝ) * a ∧ (D_val : ℝ) * a ≤ 1984 := by
    have hD : (D_val : ℝ) = 6400 := by unfold D_val; norm_num
    rw [hD]; constructor <;> linarith [ha.1, ha.2]
  let bc : ℝ := (1 - 5 * a ^ 2) / (1 + 3 * a ^ 2)
  have hbc_pos : 0 < bc := by
    apply div_pos <;> nlinarith [ha.1, ha.2]
  have hbc_hi : bc ≤ 69 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [ha.1]
  have hbc_D := deriv_bc_D a ha0 ha13 ha_cube
  have h1a : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1a
  have hP_deriv : ∀ z : ℝ, HasDerivAt
      (fun u => -(4 * x ^ 4 + 8 * x ^ 3 * u + 12 * x ^ 2 * u ^ 2 - 3 * x ^ 2 +
        8 * x * u ^ 3 - 12 * x * u + 4 * u ^ 4 - 3 * u ^ 2) / 8)
      (-x ^ 3 - 3 * x ^ 2 * z - 3 * x * z ^ 2 + 3 / 2 * x - 2 * z ^ 3 + 3 / 4 * z) z := by
    intro z
    have hi := hasDerivAt_id z
    have h2 := hi.pow 2
    have h3 := hi.pow 3
    have h4 := hi.pow 4
    have hc := hasDerivAt_const z (4 * x ^ 4 - 3 * x ^ 2)
    have hd := (((((((hi.const_mul (8 * x ^ 3)).add (h2.const_mul (12 * x ^ 2))).add
      (h3.const_mul (8 * x))).sub (hi.const_mul (12 * x))).add (h4.const_mul 4)).sub
      (h2.const_mul 3)).add hc).neg.div_const 8
    convert hd using 1
    · ext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply, id]; ring
    · simp only [id]; ring
  let Yfn : ℝ → ℝ := fun z => z / Real.sqrt (1 - z ^ 2)
  let Cfn : ℝ → ℝ := fun z => -a * z + r * Real.sqrt (1 - z ^ 2) / 2
  let Dfn : ℝ → ℝ := fun z => r * Real.sqrt (1 - z ^ 2) *
    (-(4 * x ^ 4 + 8 * x ^ 3 * Yfn z + 12 * x ^ 2 * (Yfn z) ^ 2 - 3 * x ^ 2 +
      8 * x * (Yfn z) ^ 3 - 12 * x * Yfn z + 4 * (Yfn z) ^ 4 - 3 * (Yfn z) ^ 2) / 8)
  let φ : ℝ → ℝ := fun z => Dfn z - (4 / 5 : ℝ) * (Cfn z - a)
  let ψ : ℝ → ℝ := fun z => Dfn z + 5 * (a - Cfn z)
  have hbox_deriv : ∀ z ∈ Set.Icc (58 / 100 : ℝ) (69 / 100),
      ∃ (al' ah' bl' bh' rl rh Rl Rh : ℤ),
        HasDerivAt φ (r * (-(Yfn z) * (-(4 * x ^ 4 + 8 * x ^ 3 * Yfn z + 12 * x ^ 2 * (Yfn z) ^ 2 -
          3 * x ^ 2 + 8 * x * (Yfn z) ^ 3 - 12 * x * Yfn z + 4 * (Yfn z) ^ 4 - 3 * (Yfn z) ^ 2) / 8) +
          (1 + (Yfn z) ^ 2) * (-x ^ 3 - 3 * x ^ 2 * Yfn z - 3 * x * (Yfn z) ^ 2 + 3 / 2 * x -
            2 * (Yfn z) ^ 3 + 3 / 4 * Yfn z) +
          (4 / 5 : ℝ) * (x + Yfn z / 2))) z ∧
        HasDerivAt ψ (r * (-(Yfn z) * (-(4 * x ^ 4 + 8 * x ^ 3 * Yfn z + 12 * x ^ 2 * (Yfn z) ^ 2 -
          3 * x ^ 2 + 8 * x * (Yfn z) ^ 3 - 12 * x * Yfn z + 4 * (Yfn z) ^ 4 - 3 * (Yfn z) ^ 2) / 8) +
          (1 + (Yfn z) ^ 2) * (-x ^ 3 - 3 * x ^ 2 * Yfn z - 3 * x * (Yfn z) ^ 2 + 3 / 2 * x -
            2 * (Yfn z) ^ 3 + 3 / 4 * Yfn z) +
          5 * (x + Yfn z / 2))) z ∧
        (al' : ℝ) ≤ (D_val : ℝ) * a ∧ (D_val : ℝ) * a ≤ ah' ∧
        (bl' : ℝ) ≤ (D_val : ℝ) * z ∧ (D_val : ℝ) * z ≤ bh' ∧
        leafOK al' ah' bl' bh' rl rh Rl Rh = true := by
    intro z hz
    have hz_tree : (3712 : ℝ) ≤ (D_val : ℝ) * z ∧ (D_val : ℝ) * z ≤ 4416 := by
      have hD : (D_val : ℝ) = 6400 := by unfold D_val; norm_num
      rw [hD]; constructor <;> linarith [hz.1, hz.2]
    rcases tree_covers mainTree 1344 1984 3712 4416 a z ha_tree hz_tree mainTree_ok with
      ⟨al', ah', bl', bh', rl, rh, Rl, Rh, hal, hah, hbl, hbh, hok⟩
    have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hRz_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr h1z
    have hRz2 : (Real.sqrt (1 - z ^ 2)) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1z.le
    have hsqrt_d : HasDerivAt (fun t => Real.sqrt (1 - t ^ 2)) (-z / Real.sqrt (1 - z ^ 2)) z := by
      have h1in : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * z)) z := by
        simpa [two_mul] using ((hasDerivAt_id z).pow 2).const_sub (1 : ℝ)
      have h0 := HasDerivAt.sqrt h1in h1z.ne'
      convert h0 using 1
      field_simp [hRz_pos.ne']
    have hY_d : HasDerivAt Yfn ((1 + (Yfn z) ^ 2) / Real.sqrt (1 - z ^ 2)) z := by
      have hd := (hasDerivAt_id z).div hsqrt_d hRz_pos.ne'
      convert hd using 1
      · ext t; rfl
      · simp only [Yfn, id]
        field_simp [hRz_pos.ne']
        nlinarith [hRz2]
    have hC_d : HasDerivAt Cfn (-r * (x + Yfn z / 2)) z := by
      have hd := ((hasDerivAt_id z).const_mul (-a)).add ((hsqrt_d.const_mul r).div_const 2)
      convert hd using 1
      · ext t; simp only [Cfn, Pi.add_apply, id]
      · simp only [x, Yfn]
        field_simp [hr_pos.ne', hRz_pos.ne']
        ring
    have hPy_comp := (hP_deriv (Yfn z)).comp z hY_d
    have hD_d : HasDerivAt Dfn (r * (-(Yfn z) * (-(4 * x ^ 4 + 8 * x ^ 3 * Yfn z +
        12 * x ^ 2 * (Yfn z) ^ 2 - 3 * x ^ 2 + 8 * x * (Yfn z) ^ 3 - 12 * x * Yfn z +
        4 * (Yfn z) ^ 4 - 3 * (Yfn z) ^ 2) / 8) +
        (1 + (Yfn z) ^ 2) * (-x ^ 3 - 3 * x ^ 2 * Yfn z - 3 * x * (Yfn z) ^ 2 + 3 / 2 * x -
          2 * (Yfn z) ^ 3 + 3 / 4 * Yfn z))) z := by
      have hd := (hsqrt_d.const_mul r).mul hPy_comp
      convert hd using 1
      · ext t; rfl
      · dsimp only [Function.comp_def, Yfn]
        field_simp [hRz_pos.ne']
    refine ⟨al', ah', bl', bh', rl, rh, Rl, Rh, ?_, ?_, hal, hah, hbl, hbh, hok⟩
    · convert hD_d.sub ((hC_d.sub_const a).const_mul (4 / 5 : ℝ)) using 1; ring
    · convert hD_d.add (((hasDerivAt_const z a).sub hC_d).const_mul 5) using 1; ring
  have hφ_anti : AntitoneOn φ (Set.Icc (58 / 100 : ℝ) (69 / 100)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro z hz
      rcases hbox_deriv z hz with ⟨_, _, _, _, _, _, _, _, hφd, _⟩
      exact hφd.continuousAt.continuousWithinAt
    · intro z hz
      rcases hbox_deriv z (interior_subset hz) with ⟨_, _, _, _, _, _, _, _, hφd, _⟩
      exact hφd.differentiableAt.differentiableWithinAt
    · intro z hz
      rcases hbox_deriv z (interior_subset hz) with ⟨_, _, _, _, _, _, _, _, hφd, _, hal, hah, hbl, hbh, hok⟩
      have hs := leaf_sound ⟨hal, hah⟩ ⟨hbl, hbh⟩ hok
      rw [hφd.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos hr_pos.le hs.2.2.2.2.2.2.1.le
  have hψ_mono : MonotoneOn ψ (Set.Icc (58 / 100 : ℝ) (69 / 100)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro z hz
      rcases hbox_deriv z hz with ⟨_, _, _, _, _, _, _, _, _, hψd, _⟩
      exact hψd.continuousAt.continuousWithinAt
    · intro z hz
      rcases hbox_deriv z (interior_subset hz) with ⟨_, _, _, _, _, _, _, _, _, hψd, _⟩
      exact hψd.differentiableAt.differentiableWithinAt
    · intro z hz
      rcases hbox_deriv z (interior_subset hz) with ⟨_, _, _, _, _, _, _, _, _, hψd, hal, hah, hbl, hbh, hok⟩
      have hs := leaf_sound ⟨hal, hah⟩ ⟨hbl, hbh⟩ hok
      rw [hψd.deriv]
      exact mul_nonneg hr_pos.le hs.2.2.2.2.2.2.2.1.le
  have hc_anti : ∀ y1 y2 : ℝ, 0 ≤ y1 → y1 ≤ y2 → y2 ≤ 1 → Cfn y2 ≤ Cfn y1 := by
    intro y1 y2 hy10 hy12 hy21
    have hsq : Real.sqrt (1 - y2 ^ 2) ≤ Real.sqrt (1 - y1 ^ 2) := by
      apply Real.sqrt_le_sqrt; nlinarith
    simp only [Cfn]
    nlinarith [hr_pos, ha0]
  have hc_strict_anti : ∀ y1 y2 : ℝ, 0 ≤ y1 → y1 < y2 → y2 ≤ 1 → Cfn y2 < Cfn y1 := by
    intro y1 y2 hy10 hy12 hy21
    have hsq : Real.sqrt (1 - y2 ^ 2) ≤ Real.sqrt (1 - y1 ^ 2) := by
      apply Real.sqrt_le_sqrt; nlinarith
    simp only [Cfn]
    nlinarith [hr_pos, ha0]
  have hD_eq : Dfn b = D := by simp only [Dfn, D, w, P, x, y, Yfn, r, R]
  have hC_eq : Cfn b = c := by simp only [Cfn, c, w, r, R]
  have hC_bc : Cfn bc = a := hbc_D.1
  constructor
  · intro hac
    have hbbc : b ≤ bc := by
      by_contra hlt
      push Not at hlt
      have hc_lt : Cfn b < Cfn bc := hc_strict_anti bc b hbc_pos.le hlt (by linarith [hb.2])
      rw [hC_bc, hC_eq] at hc_lt
      linarith
    have h58bc : 58 / 100 ≤ bc := le_trans hb.1 hbbc
    have hφ_le := hφ_anti hb ⟨h58bc, hbc_hi⟩ hbbc
    have hbc_ge : 0 ≤ φ bc := by
      simp only [φ]
      rw [hC_bc, sub_self, mul_zero, sub_zero]
      exact hbc_D.2
    have hres : 0 ≤ Dfn b - (4 / 5 : ℝ) * (Cfn b - a) := le_trans hbc_ge hφ_le
    rw [hD_eq, hC_eq] at hres
    linarith
  · intro hca
    by_cases h58 : 58 / 100 ≤ bc
    · have hbbc : bc ≤ b := by
        by_contra hlt
        push Not at hlt
        have hc1 : Cfn bc ≤ Cfn b := hc_anti b bc (by linarith [hb.1]) hlt.le (by linarith [hbc_hi])
        rw [hC_bc, hC_eq] at hc1
        linarith
      have hψ_le := hψ_mono ⟨h58, hbc_hi⟩ hb hbbc
      have hbc_ge : 0 ≤ ψ bc := by
        simp only [ψ]
        rw [hC_bc, sub_self, mul_zero, add_zero]
        exact hbc_D.2
      have hres : 0 ≤ Dfn b + 5 * (a - Cfn b) := le_trans hbc_ge hψ_le
      rw [hD_eq, hC_eq] at hres
      linarith
    · have hbc58 : bc < 58 / 100 := lt_of_not_ge h58
      have h58_in : (58 / 100 : ℝ) ∈ Set.Icc (58 / 100 : ℝ) (69 / 100) := ⟨le_rfl, by norm_num⟩
      have hc58 : Cfn (58 / 100) ≤ a := by
        calc Cfn (58 / 100) ≤ Cfn bc := hc_anti bc (58 / 100) hbc_pos.le hbc58.le (by norm_num)
          _ = a := hC_bc
      have h58_tree : (3712 : ℝ) ≤ (D_val : ℝ) * (58 / 100 : ℝ) ∧ (D_val : ℝ) * (58 / 100 : ℝ) ≤ 4416 := by
        have hD : (D_val : ℝ) = 6400 := by unfold D_val; norm_num
        rw [hD]; constructor <;> linarith
      rcases tree_covers mainTree 1344 1984 3712 4416 a (58 / 100) ha_tree h58_tree mainTree_ok with
        ⟨al', ah', bl', bh', rl, rh, Rl, Rh, hal, hah, hbl, hbh, hok⟩
      have hs58 := leaf_sound ⟨hal, hah⟩ ⟨hbl, hbh⟩ hok
      have hbl_eq : bl' = 3712 := by
        have hD58 : (D_val : ℝ) * (58 / 100 : ℝ) = 3712 := by unfold D_val; norm_num
        rw [hD58] at hbl
        have hle1 : (bl' : ℝ) ≤ 3712 := hbl
        have hle2 : (3712 : ℤ) ≤ bl' := hs58.2.2.2.2.2.2.2.2.2.2.1
        have hle2R : (3712 : ℝ) ≤ bl' := by exact_mod_cast hle2
        exact_mod_cast (by linarith : (bl' : ℝ) = 3712)
      have hD58_pos : 0 < Dfn (58 / 100) := hs58.2.1 hbl_eq
      have hψ58 : 0 ≤ ψ (58 / 100) := by
        simp only [ψ]
        nlinarith [hD58_pos, hc58]
      have hψ_le := hψ_mono h58_in hb hb.1
      have hres : 0 ≤ Dfn b + 5 * (a - Cfn b) := le_trans hψ58 hψ_le
      rw [hD_eq, hC_eq] at hres
      linarith

private lemma bernoulli_sub {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * z ≤ (1 - z) ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg hz0 (sq_nonneg z), mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (mul_nonneg hz0 hz0)]

private lemma bernoulli_add {z : ℝ} (hz : 0 ≤ z) (m : ℕ) :
    1 + (m : ℝ) * z ≤ (1 + z) ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [sq_nonneg z, mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sq_nonneg z)]

private lemma iteratedDeriv_two_of_nhds {φ φ' : ℝ → ℝ} {ε φ''₀ : ℝ} (hε : 0 < ε)
    (h1 : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt φ (φ' t) t)
    (h2 : HasDerivAt φ' φ''₀ 0) :
    iteratedDeriv 2 φ 0 = φ''₀ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv φ =ᶠ[nhds 0] φ' := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
    exact (h1 t ht).deriv
  rw [heq.deriv_eq, h2.deriv]

private lemma ringCurv_linear (a b u v : ℝ) :
    0 ≤ ringCurvature (fun t => 1 + t) a b u v := by
  unfold ringCurvature
  have hfun : (fun t => ringEnergy (fun s => 1 + s) (a + t * u) (-(b + t * v))) =
      fun t => 18 + 3 * ((a - b) + t * (u - v)) + (9 / 2) * ((a - b) + t * (u - v)) ^ 2 := by
    ext t
    simp only [ringEnergy]
    ring
  rw [hfun]
  have hd1 : ∀ t : ℝ, HasDerivAt
      (fun s => 18 + 3 * ((a - b) + s * (u - v)) + (9 / 2) * ((a - b) + s * (u - v)) ^ 2)
      (3 * (u - v) + 9 * (u - v) * ((a - b) + t * (u - v))) t := by
    intro t
    have hlin : HasDerivAt (fun s => (a - b) + s * (u - v)) (u - v) t := by
      simpa using ((hasDerivAt_id t).mul_const (u - v)).const_add (a - b)
    have hsq := hlin.pow 2
    convert ((hlin.const_mul 3).const_add 18).add (hsq.const_mul (9 / 2)) using 1
    ring
  have hd2 : HasDerivAt
      (fun t => 3 * (u - v) + 9 * (u - v) * ((a - b) + t * (u - v)))
      (9 * (u - v) ^ 2) 0 := by
    have hlin : HasDerivAt (fun s => (a - b) + s * (u - v)) (u - v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u - v)).const_add (a - b)
    convert (hlin.const_mul (9 * (u - v))).const_add (3 * (u - v)) using 1
    ring
  rw [iteratedDeriv_two_of_nhds zero_lt_one (fun t _ => hd1 t) hd2]
  positivity

private lemma ringCurv_pow_formula {a b u v : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (m : ℕ) :
    let r := Real.sqrt (1 - a ^ 2)
    let R := Real.sqrt (1 - b ^ 2)
    let w := r * R
    let A := a * R / r
    let B := b * r / R
    let ua := (3 * a ^ 2 - 1) / 2
    let vb := (3 * b ^ 2 - 1) / 2
    let c := -a * b + w / 2
    let d := -a * b - w
    let p := b + A / 2
    let q := a + B / 2
    let hA := R / (2 * r ^ 3)
    let hB := r / (2 * R ^ 3)
    let hC := 1 - a * b / (2 * w)
    ringCurvature (fun s => (1 + s) ^ (m + 2)) a b u v =
      3 * ((m : ℝ) + 2) *
        (rTerm u v m 1 a 1 0 0 0 0 +
         rTerm u v m 1 (-b) 0 (-1) 0 0 0 +
         rTerm u v m 1 ua (3 * a) 0 3 0 0 +
         rTerm u v m 1 vb 0 (3 * b) 0 0 3 +
         rTerm u v m 2 c (-p) (-q) (-hA) (-hC) (-hB) +
         rTerm u v m 1 d (-b + A) (-a + B) (2 * hA) (-1 - a * b / w) (2 * hB)) := by
  intro r R w A B ua vb c d p q hA hB hC
  have h1a : 0 < 1 - a ^ 2 := by linarith
  have h1b : 0 < 1 - b ^ 2 := by linarith
  have habs_a : |a| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have habs_b : |b| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  let ε : ℝ := min ((1 - |a|) / (|u| + 1)) ((1 - |b|) / (|v| + 1))
  have hε : 0 < ε := lt_min (div_pos (sub_pos.mpr habs_a) (by positivity))
    (div_pos (sub_pos.mpr habs_b) (by positivity))
  let α : ℝ → ℝ := fun t => a + t * u
  let β : ℝ → ℝ := fun t => b + t * v
  have hα_pos : ∀ t ∈ Set.Ioo (-ε) ε, 0 < 1 - (α t) ^ 2 := by
    intro t ht
    have htu : |t * u| < 1 - |a| := by
      have h1 : |t| < (1 - |a|) / (|u| + 1) := lt_of_lt_of_le (abs_lt.mpr ht) (min_le_left _ _)
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg u, show (0 : ℝ) < |u| + 1 by positivity,
        mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < |u| + 1 by positivity),
        mul_div_cancel₀ (1 - |a|) (show |u| + 1 ≠ 0 by positivity)]
    have hαabs : |α t| < 1 := by
      calc |a + t * u| ≤ |a| + |t * u| := abs_add_le _ _
        _ < |a| + (1 - |a|) := by linarith
        _ = 1 := by ring
    obtain ⟨h1, h2⟩ := abs_lt.mp hαabs
    nlinarith
  have hβ_pos : ∀ t ∈ Set.Ioo (-ε) ε, 0 < 1 - (β t) ^ 2 := by
    intro t ht
    have htv : |t * v| < 1 - |b| := by
      have h1 : |t| < (1 - |b|) / (|v| + 1) := lt_of_lt_of_le (abs_lt.mpr ht) (min_le_right _ _)
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg v, show (0 : ℝ) < |v| + 1 by positivity,
        mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < |v| + 1 by positivity),
        mul_div_cancel₀ (1 - |b|) (show |v| + 1 ≠ 0 by positivity)]
    have hβabs : |β t| < 1 := by
      calc |b + t * v| ≤ |b| + |t * v| := abs_add_le _ _
        _ < |b| + (1 - |b|) := by linarith
        _ = 1 := by ring
    obtain ⟨h1, h2⟩ := abs_lt.mp hβabs
    nlinarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1a
  have hR_pos : 0 < R := Real.sqrt_pos.mpr h1b
  have hw_pos : 0 < w := mul_pos hr_pos hR_pos
  have hr2 : r ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1a.le
  have hR2 : R ^ 2 = 1 - b ^ 2 := Real.sq_sqrt h1b.le
  have hαd : ∀ t, HasDerivAt α u t := fun t => by
    simpa [α] using ((hasDerivAt_id t).mul_const u).const_add a
  have hβd : ∀ t, HasDerivAt β v t := fun t => by
    simpa [β] using ((hasDerivAt_id t).mul_const v).const_add b
  let s1 : ℝ → ℝ := fun t => Real.sqrt (1 - (α t) ^ 2)
  let s2 : ℝ → ℝ := fun t => Real.sqrt (1 - (β t) ^ 2)
  let s1' : ℝ → ℝ := fun t => -(α t * u) / s1 t
  let s2' : ℝ → ℝ := fun t => -(β t * v) / s2 t
  have hs1d : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt s1 (s1' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => 1 - (α x) ^ 2) (-2 * α t * u) t := by
      have hp := ((hαd t).pow 2).const_sub (1 : ℝ)
      convert hp using 1
      ring
    have hs := HasDerivAt.sqrt h1 (hα_pos t ht).ne'
    have hs0 : s1 t ≠ 0 := (Real.sqrt_pos.mpr (hα_pos t ht)).ne'
    convert hs using 1
    field_simp [hs0]; ring
  have hs2d : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt s2 (s2' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => 1 - (β x) ^ 2) (-2 * β t * v) t := by
      have hp := ((hβd t).pow 2).const_sub (1 : ℝ)
      convert hp using 1
      ring
    have hs := HasDerivAt.sqrt h1 (hβ_pos t ht).ne'
    have hs0 : s2 t ≠ 0 := (Real.sqrt_pos.mpr (hβ_pos t ht)).ne'
    convert hs using 1
    field_simp [hs0]; ring
  have hs1'' : HasDerivAt s1' (-(u ^ 2) / r ^ 3) 0 := by
    have hnum : HasDerivAt (fun t => -(α t * u)) (-(u ^ 2)) 0 := by
      convert ((hαd 0).mul_const u).neg using 1
      ring
    have hs1_0 : HasDerivAt s1 (s1' 0) 0 := hs1d 0 ⟨neg_lt_zero.mpr hε, hε⟩
    have hs10_ne : s1 0 ≠ 0 := by simpa [s1, α] using hr_pos.ne'
    have hd := hnum.div hs1_0 hs10_ne
    convert hd using 1
    simp only [α, s1, s1', zero_mul, add_zero]
    change _ = ((-u ^ 2) * r - -(a * u) * (-(a * u) / r)) / r ^ 2
    field_simp [hr_pos.ne']
    nlinarith [hr2]
  have hs2'' : HasDerivAt s2' (-(v ^ 2) / R ^ 3) 0 := by
    have hnum : HasDerivAt (fun t => -(β t * v)) (-(v ^ 2)) 0 := by
      convert ((hβd 0).mul_const v).neg using 1
      ring
    have hs2_0 : HasDerivAt s2 (s2' 0) 0 := hs2d 0 ⟨neg_lt_zero.mpr hε, hε⟩
    have hs20_ne : s2 0 ≠ 0 := by simpa [s2, β] using hR_pos.ne'
    have hd := hnum.div hs2_0 hs20_ne
    convert hd using 1
    simp only [β, s2, s2', zero_mul, add_zero]
    change _ = ((-v ^ 2) * R - -(b * v) * (-(b * v) / R)) / R ^ 2
    field_simp [hR_pos.ne']
    nlinarith [hR2]
  let W : ℝ → ℝ := fun t => s1 t * s2 t
  let W' : ℝ → ℝ := fun t => s1' t * s2 t + s1 t * s2' t
  have hWd : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt W (W' t) t := fun t ht =>
    (hs1d t ht).mul (hs2d t ht)
  have hW'' : HasDerivAt W' (-u ^ 2 * (R / r ^ 3) + 2 * u * v * (a * b / w) - v ^ 2 * (r / R ^ 3)) 0 := by
    have h1 := hs1''.mul (hs2d 0 ⟨neg_lt_zero.mpr hε, hε⟩)
    have h2 := (hs1d 0 ⟨neg_lt_zero.mpr hε, hε⟩).mul hs2''
    convert h1.add h2 using 1
    simp only [s1, s2, s1', s2', α, β, zero_mul, add_zero]
    change _ = -(u ^ 2) / r ^ 3 * R + -(a * u) / r * (-(b * v) / R) + (-(a * u) / r * (-(b * v) / R) + r * (-(v ^ 2) / R ^ 3))
    field_simp [hr_pos.ne', hR_pos.ne', hw_pos.ne']
    ring
  let f : ℝ → ℝ := fun s => (1 + s) ^ (m + 2)
  let f' : ℝ → ℝ := fun s => ((m : ℝ) + 2) * (1 + s) ^ (m + 1)
  let f'' : ℝ → ℝ := fun s => ((m : ℝ) + 2) * ((m : ℝ) + 1) * (1 + s) ^ m
  have hf1 : ∀ s, HasDerivAt f (f' s) s := fun s => by
    have h := ((hasDerivAt_id s).const_add (1 : ℝ)).pow (m + 2)
    convert h using 1
    · ext x; rfl
    · dsimp only [f']; simp [id]
  have hf2 : ∀ s, HasDerivAt f' (f'' s) s := fun s => by
    have h := (((hasDerivAt_id s).const_add (1 : ℝ)).pow (m + 1)).const_mul ((m : ℝ) + 2)
    convert h using 1
    · ext x; rfl
    · dsimp only [f'']; simp [id]; ring
  have comp2 : ∀ (γ γ' : ℝ → ℝ) (γ0 γ'0 γ''0 : ℝ),
      γ 0 = γ0 → γ' 0 = γ'0 →
      (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt γ (γ' t) t) →
      HasDerivAt γ' γ''0 0 →
      (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt (fun t => f (γ t)) (f' (γ t) * γ' t) t) ∧
      HasDerivAt (fun t => f' (γ t) * γ' t) (f'' γ0 * γ'0 ^ 2 + f' γ0 * γ''0) 0 := by
    intro γ γ' γ0 γ'0 γ''0 hγ0 hγ'0 hγ1 hγ2
    refine ⟨fun t ht => (hf1 (γ t)).comp t (hγ1 t ht), ?_⟩
    have hc1 := (hf2 (γ 0)).comp 0 (hγ1 0 ⟨neg_lt_zero.mpr hε, hε⟩)
    convert hc1.mul hγ2 using 1
    · ext t; rfl
    · simp only [Function.comp_def, hγ0, hγ'0]; ring
  have ha_2 := comp2 α (fun _ => u) a u 0 (by simp [α]) rfl (fun t _ => hαd t) (hasDerivAt_const 0 u)
  have hb_2 := comp2 (fun t => -β t) (fun _ => -v) (-b) (-v) 0 (by simp [β]) rfl
    (fun t _ => (hβd t).neg) (hasDerivAt_const 0 (-v))
  let g_u : ℝ → ℝ := fun t => (3 * (α t) ^ 2 - 1) / 2
  let g_u' : ℝ → ℝ := fun t => 3 * α t * u
  have hgu_2 := comp2 g_u g_u' ua (3 * a * u) (3 * u ^ 2)
    (by simp [g_u, α, ua]) (by simp [g_u', α])
    (fun t _ => by convert (((hαd t).pow 2).const_mul 3 |>.sub_const 1).div_const 2 using 1; dsimp only [g_u']; ring)
    (by convert ((hαd 0).const_mul 3).mul_const u using 1; ring)
  let g_v : ℝ → ℝ := fun t => (3 * (β t) ^ 2 - 1) / 2
  let g_v' : ℝ → ℝ := fun t => 3 * β t * v
  have hgv_2 := comp2 g_v g_v' vb (3 * b * v) (3 * v ^ 2)
    (by simp [g_v, β, vb]) (by simp [g_v', β])
    (fun t _ => by convert (((hβd t).pow 2).const_mul 3 |>.sub_const 1).div_const 2 using 1; dsimp only [g_v']; ring)
    (by convert ((hβd 0).const_mul 3).mul_const v using 1; ring)
  let abp : ℝ → ℝ := fun t => -(α t * β t)
  let abp' : ℝ → ℝ := fun t => -(u * β t + α t * v)
  have habd : ∀ t, HasDerivAt abp (abp' t) t := fun t => ((hαd t).mul (hβd t)).neg
  have hab'' : HasDerivAt abp' (-(2 * u * v)) 0 := by
    have h1 := ((hasDerivAt_const 0 u).mul (hβd 0)).add ((hαd 0).mul (hasDerivAt_const 0 v))
    convert h1.neg using 1; simp; ring
  let g_c : ℝ → ℝ := fun t => abp t + W t / 2
  let g_c' : ℝ → ℝ := fun t => abp' t + W' t / 2
  have hc'0 : g_c' 0 = -p * u - q * v := by
    simp only [g_c', abp', W', s1', s2', s1, s2, α, β, zero_mul, add_zero, p, q, A, B]
    field_simp [hr_pos.ne', hR_pos.ne']; ring
  have hc''0 : HasDerivAt g_c' (-u ^ 2 * hA - 2 * u * v * hC - v ^ 2 * hB) 0 := by
    convert hab''.add (hW''.div_const 2) using 1
    simp only [hA, hB, hC]; ring
  have hgc_2 := comp2 g_c g_c' c (-p * u - q * v) (-u ^ 2 * hA - 2 * u * v * hC - v ^ 2 * hB)
    (by simp [g_c, abp, W, s1, s2, α, β, c, w, r, R]) hc'0
    (fun t ht => (habd t).add ((hWd t ht).div_const 2)) hc''0
  let g_d : ℝ → ℝ := fun t => abp t - W t
  let g_d' : ℝ → ℝ := fun t => abp' t - W' t
  have hd'0 : g_d' 0 = (-b + A) * u + (-a + B) * v := by
    simp only [g_d', abp', W', s1', s2', s1, s2, α, β, zero_mul, add_zero, A, B]
    field_simp [hr_pos.ne', hR_pos.ne']; ring
  have hd''0 : HasDerivAt g_d' (u ^ 2 * (2 * hA) + 2 * u * v * (-1 - a * b / w) + v ^ 2 * (2 * hB)) 0 := by
    convert hab''.sub hW'' using 1
    simp only [hA, hB]; ring
  have hgd_2 := comp2 g_d g_d' d ((-b + A) * u + (-a + B) * v)
    (u ^ 2 * (2 * hA) + 2 * u * v * (-1 - a * b / w) + v ^ 2 * (2 * hB))
    (by simp [g_d, abp, W, s1, s2, α, β, d, w, r, R]) hd'0
    (fun t ht => (habd t).sub (hWd t ht)) hd''0
  let E : ℝ → ℝ := fun t =>
    3 * (f (α t) + f (-β t) + f (g_u t) + f (g_v t) + 2 * f (g_c t) + f (g_d t))
  let E' : ℝ → ℝ := fun t =>
    3 * (f' (α t) * u + f' (-β t) * (-v) + f' (g_u t) * g_u' t + f' (g_v t) * g_v' t +
      2 * (f' (g_c t) * g_c' t) + f' (g_d t) * g_d' t)
  have hEfun : (fun t => ringEnergy f (a + t * u) (-(b + t * v))) = E := by
    ext t
    have hsq : (-(b + t * v)) ^ 2 = (b + t * v) ^ 2 := by ring
    have hc_eq : (a + t * u) * (-(b + t * v)) +
        Real.sqrt (1 - (a + t * u) ^ 2) * Real.sqrt (1 - (-(b + t * v)) ^ 2) / 2 = g_c t := by
      simp only [g_c, abp, W, s1, s2, α, β, hsq]; ring
    have hd_eq : (a + t * u) * (-(b + t * v)) -
        Real.sqrt (1 - (a + t * u) ^ 2) * Real.sqrt (1 - (-(b + t * v)) ^ 2) = g_d t := by
      simp only [g_d, abp, W, s1, s2, α, β, hsq]; ring
    have hu_eq : (3 * (a + t * u) ^ 2 - 1) / 2 = g_u t := by simp only [g_u, α]
    have hv_eq : (3 * (-(b + t * v)) ^ 2 - 1) / 2 = g_v t := by simp only [g_v, β, hsq]
    simp only [ringEnergy, E, α, β]
    rw [hc_eq, hd_eq, hu_eq, hv_eq]
  have hE1 : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt E (E' t) t := by
    intro t ht
    exact (((((ha_2.1 t ht).add (hb_2.1 t ht)).add (hgu_2.1 t ht)).add (hgv_2.1 t ht)).add
      ((hgc_2.1 t ht).const_mul 2)).add (hgd_2.1 t ht) |>.const_mul 3
  have hE2 : HasDerivAt E'
      (3 * ((f'' a * u ^ 2 + f' a * 0) + (f'' (-b) * (-v) ^ 2 + f' (-b) * 0) +
        (f'' ua * (3 * a * u) ^ 2 + f' ua * (3 * u ^ 2)) +
        (f'' vb * (3 * b * v) ^ 2 + f' vb * (3 * v ^ 2)) +
        2 * (f'' c * (-p * u - q * v) ^ 2 + f' c * (-u ^ 2 * hA - 2 * u * v * hC - v ^ 2 * hB)) +
        (f'' d * ((-b + A) * u + (-a + B) * v) ^ 2 +
          f' d * (u ^ 2 * (2 * hA) + 2 * u * v * (-1 - a * b / w) + v ^ 2 * (2 * hB))))) 0 :=
    (((((ha_2.2.add hb_2.2).add hgu_2.2).add hgv_2.2).add (hgc_2.2.const_mul 2)).add hgd_2.2).const_mul 3
  unfold ringCurvature
  rw [hEfun, iteratedDeriv_two_of_nhds hε hE1 hE2]
  simp only [f', f'', rTerm]
  ring

private lemma m451_ha_cube {a x₀ : ℝ}
    (ha : 21 / 100 ≤ a ∧ a ≤ 31 / 100)
    (hx0l : 21013 / 100000 < x₀) (hx0u : x₀ < 10507 / 50000)
    (hx0eq : 3 * x₀ ^ 3 - 9 * x₀ ^ 2 - 3 * x₀ + 1 = 0) (hx0a : x₀ ≤ a) :
    3 * a ^ 3 - 9 * a ^ 2 - 3 * a + 1 ≤ 0 := by
  have hdiff : 3 * a ^ 3 - 9 * a ^ 2 - 3 * a + 1 - (3 * x₀ ^ 3 - 9 * x₀ ^ 2 - 3 * x₀ + 1) =
      -(a - x₀) * (3 + 9 * (a + x₀) - 3 * (a ^ 2 + a * x₀ + x₀ ^ 2)) := by ring
  have hp : 0 ≤ 3 + 9 * (a + x₀) - 3 * (a ^ 2 + a * x₀ + x₀ ^ 2) := by
    nlinarith [ha.1, ha.2, hx0l, hx0u, hx0a]
  have hsub : -(a - x₀) * (3 + 9 * (a + x₀) - 3 * (a ^ 2 + a * x₀ + x₀ ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hp
  linarith [hx0eq]

private lemma m451_qd_nonneg
    {a b u v r R w A B d hA hB : ℝ} {m : ℕ}
    (ha : 21 / 100 ≤ a ∧ a ≤ 31 / 100) (hb : 29 / 50 ≤ b ∧ b ≤ 69 / 100)
    (hr_pos : 0 < r) (hR_pos : 0 < R) (hw_pos : 0 < w)
    (hr2 : r ^ 2 = 1 - a ^ 2) (hR2 : R ^ 2 = 1 - b ^ 2) (hw_eq : w = r * R)
    (hd_eq : d = -a * b - w) (hhA_eq : hA = R / (2 * r ^ 3)) (hhB_eq : hB = r / (2 * R ^ 3))
    (hd_pos1 : 0 < 1 + d) :
    0 ≤ 1 * (1 + d) ^ m * ((1 + d) * (u ^ 2 * (2 * hA) + 2 * u * v * (-1 - a * b / w) +
      v ^ 2 * (2 * hB)) + ((m : ℝ) + 1) * (u * (-b + A) + v * (-a + B)) ^ 2) := by
  have hd_neg : d < 0 := by rw [hd_eq]; nlinarith [ha.1, hb.1, hw_pos]
  have h1md : 0 < 1 - d := by linarith
  have h2hA : 0 < 2 * hA := by
    rw [hhA_eq]; exact mul_pos two_pos (div_pos hR_pos (mul_pos two_pos (pow_pos hr_pos 3)))
  have hw2 : w ^ 2 = r ^ 2 * R ^ 2 := by rw [hw_eq]; ring
  have hdetd : (2 * hA) * (2 * hB) - (-1 - a * b / w) ^ 2 = (1 + d) * (1 - d) / w ^ 2 := by
    rw [hhA_eq, hhB_eq, hd_eq]
    field_simp [hr_pos.ne', hR_pos.ne', hw_pos.ne']
    rw [hw2, hr2, hR2]
    ring
  have hqform : (2 * hA) * (u ^ 2 * (2 * hA) + 2 * u * v * (-1 - a * b / w) + v ^ 2 * (2 * hB)) =
      (2 * hA * u + (-1 - a * b / w) * v) ^ 2 + ((1 + d) * (1 - d) / w ^ 2) * v ^ 2 := by
    rw [← hdetd]; ring
  have hinner : 0 ≤ u ^ 2 * (2 * hA) + 2 * u * v * (-1 - a * b / w) + v ^ 2 * (2 * hB) := by
    have hp : 0 ≤ (2 * hA * u + (-1 - a * b / w) * v) ^ 2 + ((1 + d) * (1 - d) / w ^ 2) * v ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg (mul_nonneg hd_pos1.le h1md.le) (sq_nonneg w)) (sq_nonneg v))
    rw [← mul_le_mul_iff_right₀ h2hA, mul_zero, hqform]; exact hp
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := add_nonneg (Nat.cast_nonneg m) zero_le_one
  exact mul_nonneg (mul_nonneg one_pos.le (pow_nonneg hd_pos1.le m))
    (add_nonneg (mul_nonneg hd_pos1.le hinner) (mul_nonneg hm1_nn (sq_nonneg _)))

private lemma m451_K22_gt
    {c q hB : ℝ} {m : ℕ}
    (hm : 13 ≤ m) (hclt : c < 31 / 100) (h1c : 0 < 1 + c) (hqgt : 1 / 2 < q) (hhBlt : hB < 3 / 2) :
    307 / 262 < ((m : ℝ) + 1) / (1 + c) * q ^ 2 - hB := by
  have hm13R : (13 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : 14 ≤ (m : ℝ) + 1 := by linarith
  have hc131 : 1 + c < 131 / 100 := by linarith
  have hL_ge : 1400 / 131 < ((m : ℝ) + 1) / (1 + c) := by
    rw [lt_div_iff₀ h1c]; nlinarith [hN, hc131]
  have hq2 : 1 / 4 < q ^ 2 := by nlinarith [hqgt]
  nlinarith [hL_ge, hq2, hhBlt]

private lemma m451_detK_pos
    {a c hB q Dval hA hC : ℝ} {m : ℕ}
    (ha : 21 / 100 ≤ a ∧ a ≤ 31 / 100) (hm : 13 ≤ m)
    (hclt : c < 31 / 100) (h1c : 0 < 1 + c) (hdetHgt : -(1 / 2) < hA * hB - hC ^ 2)
    (hK22 : 307 / 262 < ((m : ℝ) + 1) / (1 + c) * q ^ 2 - hB)
    (hD1 : a ≤ c → 4 / 5 * (c - a) ≤ Dval)
    (hD2 : c < a → -(5 : ℝ) * (a - c) ≤ Dval) :
    0 < (hA * hB - hC ^ 2) + (((m : ℝ) + 1) / (1 + c)) * Dval +
        (((m : ℝ) + 1) / (2 * (1 + c)) * ((1 + a) / (1 + c)) ^ m) *
          (((m : ℝ) + 1) / (1 + c) * q ^ 2 - hB) := by
  have hm13R : (13 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := add_nonneg (Nat.cast_nonneg m) zero_le_one
  set N : ℝ := (m : ℝ) + 1
  have hN : 14 ≤ N := by linarith
  set L : ℝ := N / (1 + c)
  set U : ℝ := (N / (2 * (1 + c))) * ((1 + a) / (1 + c)) ^ m
  have hK22_pos : 0 < L * q ^ 2 - hB := by linarith
  by_cases hac : a ≤ c
  · have hD_ge := hD1 hac
    set z := (c - a) / (1 + c)
    have hz0 : 0 ≤ z := div_nonneg (by linarith) h1c.le
    have hz1 : z ≤ 1 := by rw [div_le_one h1c]; nlinarith [ha.1]
    by_cases hbig : 3 / 4 ≤ N * z
    · have hLD : 3 / 5 ≤ L * (4 / 5 * (c - a)) := by
        have heq : L * (4 / 5 * (c - a)) = 4 / 5 * (N * z) := by simp only [L, z]; ring
        rw [heq]; linarith
      have hLD2 : 3 / 5 ≤ L * Dval := le_trans hLD (mul_le_mul_of_nonneg_left hD_ge (div_nonneg hm1_nn h1c.le))
      have hU_nonneg : 0 ≤ U * (L * q ^ 2 - hB) :=
        mul_nonneg (mul_nonneg (div_nonneg hm1_nn (by linarith))
          (pow_nonneg (div_nonneg (by linarith [ha.1]) h1c.le) m)) hK22_pos.le
      linarith only [hdetHgt, hLD2, hU_nonneg]
    · have hmz : (m : ℝ) * z ≤ 3 / 4 := by
        have : (m : ℝ) * z ≤ N * z := mul_le_mul_of_nonneg_right (by linarith only) hz0
        linarith only [this, le_of_not_ge hbig]
      have hpow : 1 / 4 ≤ ((1 + a) / (1 + c)) ^ m := by
        have heq : (1 + a) / (1 + c) = 1 - z := by simp only [z]; field_simp [h1c.ne']; ring
        rw [heq]; linarith only [bernoulli_sub hz0 hz1 m, hmz]
      have hU_ge : (14 / (2 * (131 / 100))) * (1 / 4) * (307 / 262) < U * (L * q ^ 2 - hB) := by
        have hc131 : 1 + c < 131 / 100 := by linarith only [hclt]
        have h1 : 14 / (2 * (131 / 100)) < N / (2 * (1 + c)) := by
          rw [lt_div_iff₀ (by linarith only [h1c])]; nlinarith [hN, hc131]
        have hU2 : (14 / (2 * (131 / 100))) * (1 / 4) < U := by nlinarith [h1, hpow]
        nlinarith [hU2, hK22]
      have hLD_nonneg : 0 ≤ L * Dval :=
        mul_nonneg (div_nonneg hm1_nn h1c.le) (le_trans (mul_nonneg (by norm_num) (by linarith only [hac])) hD_ge)
      linarith only [hdetHgt, hLD_nonneg, hU_ge]
  · have hca : c < a := lt_of_not_ge hac
    have hD_ge := hD2 hca
    set z := (a - c) / (1 + c)
    have hz0 : 0 ≤ z := div_nonneg (by linarith only [hca]) h1c.le
    have hpow : 1 + (m : ℝ) * z ≤ ((1 + a) / (1 + c)) ^ m := by
      have heq : (1 + a) / (1 + c) = 1 + z := by simp only [z]; field_simp [h1c.ne']; ring
      rw [heq]; exact bernoulli_add hz0 m
    have hUK : (N / (2 * (1 + c))) * (1 + (m : ℝ) * z) * (L * q ^ 2 - hB) ≤ U * (L * q ^ 2 - hB) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (div_nonneg hm1_nn (by linarith only [h1c]))) hK22_pos.le
    have hc131 : 1 + c < 131 / 100 := by linarith only [hclt]
    have hcoef : 0 < (m : ℝ) * (L * q ^ 2 - hB) / (2 * (1 + c)) - 5 := by
      have hmK : 13 * (307 / 262) < (m : ℝ) * (L * q ^ 2 - hB) := by nlinarith [hm13R, hK22]
      rw [sub_pos, lt_div_iff₀ (by linarith only [h1c])]; nlinarith [hmK, hc131]
    have hbase : 1 / 2 < (N / (2 * (1 + c))) * (L * q ^ 2 - hB) := by
      have h1 : 14 / (2 * (131 / 100)) < N / (2 * (1 + c)) := by
        rw [lt_div_iff₀ (by linarith only [h1c])]; nlinarith [hN, hc131]
      nlinarith [h1, hK22]
    have hcomb : (N / (2 * (1 + c))) * (L * q ^ 2 - hB) +
        N * z * ((m : ℝ) * (L * q ^ 2 - hB) / (2 * (1 + c)) - 5) ≤ L * Dval + U * (L * q ^ 2 - hB) := by
      have hLD2 : -(5 : ℝ) * (N * z) ≤ L * Dval := by
        have heq : -(5 : ℝ) * (N * z) = L * (-(5 : ℝ) * (a - c)) := by simp only [L, z]; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hD_ge (div_nonneg hm1_nn h1c.le)
      have hrhs : (N / (2 * (1 + c))) * (1 + (m : ℝ) * z) * (L * q ^ 2 - hB) =
          (N / (2 * (1 + c))) * (L * q ^ 2 - hB) + N * z * ((m : ℝ) * (L * q ^ 2 - hB) / (2 * (1 + c))) := by
        field_simp [h1c.ne']
      linarith only [hLD2, hUK, hrhs]
    have h2pos : 0 ≤ N * z * ((m : ℝ) * (L * q ^ 2 - hB) / (2 * (1 + c)) - 5) :=
      mul_nonneg (mul_nonneg hm1_nn hz0) hcoef.le
    linarith only [hdetHgt, hbase, hcomb, h2pos]

private lemma m451_hac_pos
    {a c u v p q hA hB hC Dval : ℝ} {m : ℕ}
    (huv : u ≠ 0 ∨ v ≠ 0) (h1c : 0 < 1 + c)
    (hK22_pos : 0 < ((m : ℝ) + 1) / (1 + c) * q ^ 2 - hB)
    (hJac : 2 * p * q * hC - hA * q ^ 2 - hB * p ^ 2 = Dval)
    (hdetK : 0 < (hA * hB - hC ^ 2) + (((m : ℝ) + 1) / (1 + c)) * Dval +
        (((m : ℝ) + 1) / (2 * (1 + c)) * ((1 + a) / (1 + c)) ^ m) *
          (((m : ℝ) + 1) / (1 + c) * q ^ 2 - hB)) :
    0 < 1 * (1 + a) ^ m * ((1 + a) * (u ^ 2 * 0 + 2 * u * v * 0 + v ^ 2 * 0) +
          ((m : ℝ) + 1) * (u * 1 + v * 0) ^ 2) +
        2 * (1 + c) ^ m * ((1 + c) * (u ^ 2 * (-hA) + 2 * u * v * (-hC) + v ^ 2 * (-hB)) +
          ((m : ℝ) + 1) * (u * (-p) + v * (-q)) ^ 2) := by
  set L : ℝ := ((m : ℝ) + 1) / (1 + c)
  set U : ℝ := (((m : ℝ) + 1) / (2 * (1 + c))) * ((1 + a) / (1 + c)) ^ m
  have hK_pos : 0 < (U - hA + L * p ^ 2) * u ^ 2 + 2 * (L * p * q - hC) * u * v +
      (L * q ^ 2 - hB) * v ^ 2 := by
    have hid : (L * q ^ 2 - hB) * ((U - hA + L * p ^ 2) * u ^ 2 + 2 * (L * p * q - hC) * u * v +
        (L * q ^ 2 - hB) * v ^ 2) =
        ((L * q ^ 2 - hB) * v + (L * p * q - hC) * u) ^ 2 +
        ((hA * hB - hC ^ 2) + L * (2 * p * q * hC - hA * q ^ 2 - hB * p ^ 2) + U * (L * q ^ 2 - hB)) * u ^ 2 := by
      ring
    have hdetK' : 0 < (hA * hB - hC ^ 2) + L * (2 * p * q * hC - hA * q ^ 2 - hB * p ^ 2) +
        U * (L * q ^ 2 - hB) := by rwa [hJac]
    have hrhs : 0 < ((L * q ^ 2 - hB) * v + (L * p * q - hC) * u) ^ 2 +
        ((hA * hB - hC ^ 2) + L * (2 * p * q * hC - hA * q ^ 2 - hB * p ^ 2) + U * (L * q ^ 2 - hB)) * u ^ 2 := by
      rcases huv with hu | hv
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdetK' (sq_pos_iff.mpr hu))
      · by_cases hu0 : u = 0
        · subst hu0
          have hsqp : 0 < ((L * q ^ 2 - hB) * v + (L * p * q - hC) * 0) ^ 2 := by
            rw [mul_zero, add_zero]
            exact sq_pos_iff.mpr (mul_ne_zero hK22_pos.ne' hv)
          have h0z : 0 ≤ ((hA * hB - hC ^ 2) + L * (2 * p * q * hC - hA * q ^ 2 - hB * p ^ 2) +
              U * (L * q ^ 2 - hB)) * 0 ^ 2 := by
            rw [zero_pow (by decide : 2 ≠ 0), mul_zero]
          exact add_pos_of_pos_of_nonneg hsqp h0z
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdetK' (sq_pos_iff.mpr hu0))
    nlinarith [hid, hK22_pos]
  have hac_comb : 1 * (1 + a) ^ m * ((1 + a) * (u ^ 2 * 0 + 2 * u * v * 0 + v ^ 2 * 0) +
        ((m : ℝ) + 1) * (u * 1 + v * 0) ^ 2) +
      2 * (1 + c) ^ m * ((1 + c) * (u ^ 2 * (-hA) + 2 * u * v * (-hC) + v ^ 2 * (-hB)) +
        ((m : ℝ) + 1) * (u * (-p) + v * (-q)) ^ 2) =
      2 * (1 + c) ^ (m + 1) * ((U - hA + L * p ^ 2) * u ^ 2 + 2 * (L * p * q - hC) * u * v +
        (L * q ^ 2 - hB) * v ^ 2) := by
    simp only [U, L]; rw [pow_succ, div_pow]; field_simp [h1c.ne']; ring
  rw [hac_comb]
  exact mul_pos (mul_pos two_pos (pow_pos h1c _)) hK_pos

private lemma m451_tail_ge13
    (a b u v r R w A B ua vb c d p q hA hB hC Dval : ℝ) (m : ℕ)
    (ha : 21 / 100 ≤ a ∧ a ≤ 31 / 100)
    (hb : 29 / 50 ≤ b ∧ b ≤ 69 / 100)
    (huv : u ≠ 0 ∨ v ≠ 0) (hm : 13 ≤ m)
    (hr_pos : 0 < r) (hR_pos : 0 < R) (hw_pos : 0 < w)
    (hr2 : r ^ 2 = 1 - a ^ 2) (hR2 : R ^ 2 = 1 - b ^ 2) (hw_eq : w = r * R)
    (hua_eq : ua = (3 * a ^ 2 - 1) / 2) (hvb_eq : vb = (3 * b ^ 2 - 1) / 2)
    (hd_eq : d = -a * b - w)
    (hhA_eq : hA = R / (2 * r ^ 3)) (hhB_eq : hB = r / (2 * R ^ 3))
    (hqgt : 1 / 2 < q) (hhBlt : hB < 3 / 2) (hclt : c < 31 / 100)
    (hdetHgt : -(1 / 2) < hA * hB - hC ^ 2) (h1c : 0 < 1 + c) (hd_pos1 : 0 < 1 + d)
    (hD1 : a ≤ c → 4 / 5 * (c - a) ≤ Dval)
    (hD2 : c < a → -(5 : ℝ) * (a - c) ≤ Dval)
    (hJac : 2 * p * q * hC - hA * q ^ 2 - hB * p ^ 2 = Dval) :
    0 < rTerm u v m 1 a 1 0 0 0 0 +
        rTerm u v m 1 (-b) 0 (-1) 0 0 0 +
        rTerm u v m 1 ua (3 * a) 0 3 0 0 +
        rTerm u v m 1 vb 0 (3 * b) 0 0 3 +
        rTerm u v m 2 c (-p) (-q) (-hA) (-hC) (-hB) +
        rTerm u v m 1 d (-b + A) (-a + B) (2 * hA) (-1 - a * b / w) (2 * hB) := by
  dsimp only [rTerm]
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := add_nonneg (Nat.cast_nonneg m) zero_le_one
  have hqb_simp : 0 ≤ 1 * (1 + (-b)) ^ m * ((1 + (-b)) * (u ^ 2 * 0 + 2 * u * v * 0 + v ^ 2 * 0) +
      ((m : ℝ) + 1) * (u * 0 + v * (-1)) ^ 2) := by
    have hb1_nn : 0 ≤ 1 + (-b) := by linarith [hb.2]
    refine mul_nonneg (mul_nonneg zero_le_one (pow_nonneg hb1_nn m))
      (add_nonneg (mul_nonneg hb1_nn ?_) (mul_nonneg hm1_nn (sq_nonneg _)))
    rw [mul_zero, mul_zero, mul_zero, zero_add, zero_add]
  have hua_pos : 0 ≤ 1 + ua := by
    rw [hua_eq, show (1 : ℝ) + (3 * a ^ 2 - 1) / 2 = (1 + 3 * a ^ 2) / 2 from by ring]
    exact div_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num) (sq_nonneg a))) (by norm_num)
  have hvb_pos : 0 ≤ 1 + vb := by
    rw [hvb_eq, show (1 : ℝ) + (3 * b ^ 2 - 1) / 2 = (1 + 3 * b ^ 2) / 2 from by ring]
    exact div_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num) (sq_nonneg b))) (by norm_num)
  have hqu : 0 ≤ 1 * (1 + ua) ^ m * ((1 + ua) * (u ^ 2 * 3 + 2 * u * v * 0 + v ^ 2 * 0) +
      ((m : ℝ) + 1) * (u * (3 * a) + v * 0) ^ 2) :=
    mul_nonneg (mul_nonneg zero_le_one (pow_nonneg hua_pos m))
      (add_nonneg (mul_nonneg hua_pos (by rw [mul_zero, add_zero, mul_zero, add_zero]; exact mul_nonneg (sq_nonneg u) (by norm_num)))
        (mul_nonneg hm1_nn (sq_nonneg _)))
  have hqv : 0 ≤ 1 * (1 + vb) ^ m * ((1 + vb) * (u ^ 2 * 0 + 2 * u * v * 0 + v ^ 2 * 3) +
      ((m : ℝ) + 1) * (u * 0 + v * (3 * b)) ^ 2) :=
    mul_nonneg (mul_nonneg zero_le_one (pow_nonneg hvb_pos m))
      (add_nonneg (mul_nonneg hvb_pos (by rw [mul_zero, mul_zero, zero_add, zero_add]; exact mul_nonneg (sq_nonneg v) (by norm_num)))
        (mul_nonneg hm1_nn (sq_nonneg _)))
  have hqd := m451_qd_nonneg (u := u) (v := v) (A := A) (B := B) (m := m) ha hb hr_pos hR_pos hw_pos hr2 hR2 hw_eq hd_eq hhA_eq hhB_eq hd_pos1
  have hK22 := m451_K22_gt hm hclt h1c hqgt hhBlt
  have hdetK := m451_detK_pos ha hm hclt h1c hdetHgt hK22 hD1 hD2
  have hac_pos := m451_hac_pos huv h1c (by linarith only [hK22]) hJac hdetK
  linarith only [hqu, hqv, hqd, hqb_simp, hac_pos]

theorem verifiedM451_impl : M451 := by
  intro a b u v ⟨ha0, hb0⟩ ⟨x₀, ⟨hx0l, hx0u, hx0eq⟩, hx0a⟩ huv
  have ha := ha0
  have hb := hb0
  norm_num [Set.mem_Icc] at ha hb hx0l hx0u
  refine ⟨ringCurv_linear a b u v, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have ha1 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
  have hb1 : b ^ 2 < 1 := by nlinarith [hb.1, hb.2]
  rw [ringCurv_pow_formula ha1 hb1 m]
  apply mul_pos (by positivity)
  have ha_tree : (1344 : ℝ) ≤ (D_val : ℝ) * a ∧ (D_val : ℝ) * a ≤ 1984 := by
    have hD : (D_val : ℝ) = 6400 := by unfold D_val; norm_num
    rw [hD]; constructor <;> linarith [ha.1, ha.2]
  have hb_tree : (3712 : ℝ) ≤ (D_val : ℝ) * b ∧ (D_val : ℝ) * b ≤ 4416 := by
    have hD : (D_val : ℝ) = 6400 := by unfold D_val; norm_num
    rw [hD]; constructor <;> linarith [hb.1, hb.2]
  rcases tree_covers mainTree 1344 1984 3712 4416 a b ha_tree hb_tree mainTree_ok with
    ⟨al', ah', bl', bh', rl, rh, Rl, Rh, hal, hah, hbl, hbh, hok⟩
  rcases leaf_sound ⟨hal, hah⟩ ⟨hbl, hbh⟩ hok with
    ⟨_, _, hqgt, hhBlt, hdetHgt, hclt, _, _, h1c, hd_pos1, _, hfin⟩
  by_cases hm : m < 13
  · exact hfin u v huv m hm
  · have hm13 : 13 ≤ m := by omega
    set r := Real.sqrt (1 - a ^ 2)
    set R := Real.sqrt (1 - b ^ 2)
    set w := r * R
    set A := a * R / r
    set B := b * r / R
    set ua := (3 * a ^ 2 - 1) / 2
    set vb := (3 * b ^ 2 - 1) / 2
    set c := -a * b + w / 2
    set d := -a * b - w
    set p := b + A / 2
    set q := a + B / 2
    set hA := R / (2 * r ^ 3)
    set hB := r / (2 * R ^ 3)
    set hC := 1 - a * b / (2 * w)
    have h1a : 0 < 1 - a ^ 2 := by linarith
    have h1b : 0 < 1 - b ^ 2 := by linarith
    have hr_pos : 0 < r := Real.sqrt_pos.mpr h1a
    have hR_pos : 0 < R := Real.sqrt_pos.mpr h1b
    have hw_pos : 0 < w := mul_pos hr_pos hR_pos
    have ha_cube := m451_ha_cube ha hx0l hx0u hx0eq hx0a
    have hDr := D_of_root ⟨ha.1, ha.2⟩ ⟨by linarith [hb.1], hb.2⟩ ha_cube
    have hr2 : r ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1a.le
    have hR2 : R ^ 2 = 1 - b ^ 2 := Real.sq_sqrt h1b.le
    have hJac : 2 * p * q * hC - hA * q ^ 2 - hB * p ^ 2 = w *
        (-(4 * (a / r) ^ 4 + 8 * (a / r) ^ 3 * (b / R) + 12 * (a / r) ^ 2 * (b / R) ^ 2 -
          3 * (a / r) ^ 2 + 8 * (a / r) * (b / R) ^ 3 - 12 * (a / r) * (b / R) +
          4 * (b / R) ^ 4 - 3 * (b / R) ^ 2) / 8) := by
      have hr3 : r ^ 3 = r * (1 - a ^ 2) := by rw [pow_succ, hr2, mul_comm]
      have hR3 : R ^ 3 = R * (1 - b ^ 2) := by rw [pow_succ, hR2, mul_comm]
      have hr4 : r ^ 4 = (1 - a ^ 2) ^ 2 := by rw [show r ^ 4 = (r ^ 2) ^ 2 from by ring, hr2]
      have hR4 : R ^ 4 = (1 - b ^ 2) ^ 2 := by rw [show R ^ 4 = (R ^ 2) ^ 2 from by ring, hR2]
      simp only [p, q, A, B, hA, hB, hC, w]
      field_simp [hr_pos.ne', hR_pos.ne']
      ring_nf
      rw [hr4, hR4, hr3, hR3, hr2, hR2]
      ring
    exact m451_tail_ge13 a b u v r R w A B ua vb c d p q hA hB hC
      (w * (-(4 * (a / r) ^ 4 + 8 * (a / r) ^ 3 * (b / R) + 12 * (a / r) ^ 2 * (b / R) ^ 2 -
        3 * (a / r) ^ 2 + 8 * (a / r) * (b / R) ^ 3 - 12 * (a / r) * (b / R) +
        4 * (b / R) ^ 4 - 3 * (b / R) ^ 2) / 8))
      m ha hb huv hm13 hr_pos hR_pos hw_pos hr2 hR2 rfl rfl rfl
      rfl rfl rfl hqgt hhBlt hclt hdetHgt h1c hd_pos1 hDr.1 hDr.2 hJac

end M451Proof

theorem verifiedM451 : M451 := M451Proof.verifiedM451_impl

end Sphere.Proofs
