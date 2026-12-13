import SphereTasks.Part4
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

open scoped BigOperators
open Sphere.Tasks

namespace Sphere.Work.M436

def S_nat : ℕ := 35184372088832
def S_val : ℤ := 35184372088832
def D_nat : ℕ := 20480
def D_val : ℤ := 20480

abbrev NIV := ℕ × ℕ
abbrev IV := ℤ × ℤ

def ndn (a b : ℕ) : ℕ := a / b
def nup (a b : ℕ) : ℕ := (a + b - 1) / b
def nRat (a b : ℕ) : NIV := (ndn (a * S_nat) b, nup (a * S_nat) b)
def nAdd (x y : NIV) : NIV := (x.1 + y.1, x.2 + y.2)
def nMul (x y : NIV) : NIV := (ndn (x.1 * y.1) S_nat, nup (x.2 * y.2) S_nat)
def nSq (x : NIV) : NIV := (ndn (x.1 * x.1) S_nat, nup (x.2 * x.2) S_nat)
def nDiv (x : NIV) (k : ℕ) : NIV := (ndn x.1 k, nup x.2 k)
def nScale (x : NIV) (k : ℕ) : NIV := (k * x.1, k * x.2)
def nSubClamped (x y : NIV) : NIV := (x.1 - y.2, x.2 - y.1)

def nPow19 (x : NIV) : NIV :=
  let x2 := nSq x
  let x3 := nMul x2 x
  let x4 := nSq x2
  let x8 := nSq x4
  let x16 := nSq x8
  nMul x16 x3

def nPow20 (x : NIV) : NIV :=
  let x2 := nSq x
  let x4 := nSq x2
  let x8 := nSq x4
  let x16 := nSq x8
  nMul x16 x4

def PI_L : ℕ := 110534941879297
def PI_H : ℕ := 110534977063670
def RT3_L : ℕ := 60941091676461
def RT3_H : ℕ := 60941126860834
def TS_L : ℕ := 1276347427175021
def TS_H : ℕ := 1276348570349250

theorem PI_ok : (ndn (3141592 * S_nat) 1000000, nup (3141593 * S_nat) 1000000) = (PI_L, PI_H) := by decide
theorem RT3_ok : (ndn (1732050 * S_nat) 1000000, nup (1732051 * S_nat) 1000000) = (RT3_L, RT3_H) := by decide
theorem TS_ok : (ndn (20 * PI_L * S_nat) RT3_H, nup (20 * PI_H * S_nat) RT3_L) = (TS_L, TS_H) := by decide

def cosLbN (xh_pt : ℕ) : ℕ :=
  let t := nMul (xh_pt, xh_pt) (PI_H, PI_H)
  let y := nSq t
  let c1 := nDiv (nMul (S_nat, S_nat) y) 2
  let c2 := nDiv (nMul c1 y) 12
  let c3 := nDiv (nMul c2 y) 30
  let c4 := nDiv (nMul c3 y) 56
  let c5 := nDiv (nMul c4 y) 90
  (S_nat + c2.1 + c4.1) - (c1.2 + c3.2 + c5.2)

def cosUbN (xl_pt : ℕ) : ℕ :=
  let t := nMul (xl_pt, xl_pt) (PI_L, PI_L)
  let y := nSq t
  let c1 := nDiv (nMul (S_nat, S_nat) y) 2
  let c2 := nDiv (nMul c1 y) 12
  let c3 := nDiv (nMul c2 y) 30
  let c4 := nDiv (nMul c3 y) 56
  let c5 := nDiv (nMul c4 y) 90
  let c6 := nDiv (nMul c5 y) 132
  min S_nat ((S_nat + c2.2 + c4.2 + c6.2) - (c1.1 + c3.1 + c5.1))

def nCos (x : NIV) : NIV := (cosLbN x.2, cosUbN x.1)

def sinLbN (xl_pt : ℕ) : ℕ :=
  let t := nMul (xl_pt, xl_pt) (PI_L, PI_L)
  let y := nSq t
  let s1 := nDiv (nMul t y) 6
  let s2 := nDiv (nMul s1 y) 20
  let s3 := nDiv (nMul s2 y) 42
  (t.1 + s2.1) - (s1.2 + s3.2)

def sinUbN (xh_pt : ℕ) : ℕ :=
  let t := nMul (xh_pt, xh_pt) (PI_H, PI_H)
  let y := nSq t
  let s1 := nDiv (nMul t y) 6
  let s2 := nDiv (nMul s1 y) 20
  let s3 := nDiv (nMul s2 y) 42
  let s4 := nDiv (nMul s3 y) 72
  min S_nat ((t.2 + s2.2 + s4.2) - (s1.1 + s3.1))

def nSin (x : NIV) : NIV := (sinLbN x.1, sinUbN x.2)

def idivDn (a b : ℤ) : ℤ :=
  if 0 ≤ a then (a.toNat / b.toNat : ℕ)
  else -((( (-a + b - 1).toNat / b.toNat : ℕ) : ℤ))
def idivUp (a b : ℤ) : ℤ := -idivDn (-a) b
def ivAdd (a b : IV) : IV := (a.1 + b.1, a.2 + b.2)
def ivSub (a b : IV) : IV := (a.1 - b.2, a.2 - b.1)
def ivScale (a : IV) (k : ℤ) : IV := if 0 ≤ k then (k * a.1, k * a.2) else (k * a.2, k * a.1)
def ivDivPosInt (a : IV) (k : ℤ) : IV := (idivDn a.1 k, idivUp a.2 k)
def min4 (a b c d : ℤ) : ℤ := min (min a b) (min c d)
def max4 (a b c d : ℤ) : ℤ := max (max a b) (max c d)
def ivMul (a b : IV) : IV :=
  (idivDn (min4 (a.1*b.1) (a.1*b.2) (a.2*b.1) (a.2*b.2)) S_val,
   idivUp (max4 (a.1*b.1) (a.1*b.2) (a.2*b.1) (a.2*b.2)) S_val)
def toIV (x : NIV) : IV := (x.1, x.2)

def tailFN (a x : NIV) : IV :=
  let U := nDiv (nScale (nAdd (nRat 1 1) a) 3) 4
  let onePco := nAdd (nRat 1 1) (nCos x)
  let V := nMul (nDiv (nScale (nSubClamped (nRat 1 1) (nSq a)) 3) 4) onePco
  let uv := toIV (nAdd (nPow20 U) (nPow20 V))
  let slopeterm := ivMul (TS_L, TS_H) (ivSub (toIV x) (idivDn S_val 3, idivUp S_val 3))
  ivSub (ivAdd uv slopeterm) (2 * S_val, 2 * S_val)

def gaIV (a x : NIV) : IV :=
  let co := nCos x
  let onePco := nAdd (nRat 1 1) co
  let U := nDiv (nScale (nAdd (nRat 1 1) a) 3) 4
  let oneMinusAsq := nSubClamped (nRat 1 1) (nSq a)
  let V := nMul (nDiv (nScale oneMinusAsq 3) 4) onePco
  let u19 := nDiv (nScale (nPow19 U) 3) 4
  let v19co := nMul (nPow19 V) onePco
  let ga_neg := ivScale (ivDivPosInt (ivScale (toIV (nMul v19co a)) (-3)) 2) 1
  ivScale (ivAdd (toIV u19) ga_neg) 20

def gxIV (a x : NIV) : IV :=
  let co := nCos x
  let onePco := nAdd (nRat 1 1) co
  let oneMinusAsq := nSubClamped (nRat 1 1) (nSq a)
  let V := nMul (nDiv (nScale oneMinusAsq 3) 4) onePco
  let si := nSin x
  let gx_neg := ivScale (toIV (nMul (nMul (nMul (nPow19 V) oneMinusAsq) (PI_L, PI_H)) si)) (-15)
  ivAdd gx_neg (TS_L, TS_H)

def leafOK (kind : ℕ) (al ah xl xh : ℕ) : Bool :=
  al ≤ ah && ah ≤ 10240 && xl ≤ xh && xh ≤ 8192 &&
  if kind == 0 then
    332 * D_nat ≤ 1000 * al && 1000 * ah ≤ 335 * D_nat &&
    332 * D_nat ≤ 1000 * xl && 1000 * xh ≤ 335 * D_nat
  else
    let a : NIV := (ndn (al * S_nat) D_nat, nup (ah * S_nat) D_nat)
    let x : NIV := (ndn (xl * S_nat) D_nat, nup (xh * S_nat) D_nat)
    if kind == 1 then
      0 < (tailFN a x).1
    else
      let ac : NIV := nRat (al + ah) (2 * D_nat)
      let xc : NIV := nRat (xl + xh) (2 * D_nat)
      let fc := tailFN ac xc
      let ga := gaIV a x
      let gx := gxIV a x
      let da : IV := (idivDn (((al : ℤ) - ah) * S_val) (2 * D_val), idivUp (((ah : ℤ) - al) * S_val) (2 * D_val))
      let dx : IV := (idivDn (((xl : ℤ) - xh) * S_val) (2 * D_val), idivUp (((xh : ℤ) - xl) * S_val) (2 * D_val))
      0 < (ivAdd (ivAdd fc (ivMul ga da)) (ivMul gx dx)).1

inductive BTree where
  | leaf (kind : ℕ)
  | splitA (m : ℕ) (l r : BTree)
  | splitX (m : ℕ) (l r : BTree)

def treeCheck (t : BTree) (al ah xl xh : ℕ) : Bool :=
  match t with
  | .leaf k => leafOK k al ah xl xh
  | .splitA m l r => al ≤ m && m ≤ ah && treeCheck l al m xl xh && treeCheck r m ah xl xh
  | .splitX m l r => xl ≤ m && m ≤ xh && treeCheck l al ah xl m && treeCheck r al ah m xh


noncomputable def objF (a x : ℝ) : ℝ :=
  (3 * (1 + a) / 4) ^ 20 + (3 * (1 - a ^ 2) * (1 + Real.cos (Real.pi * x)) / 4) ^ 20 +
    20 * Real.pi / Real.sqrt 3 * (x - 1 / 3) - 2

lemma S_posR : (0 : ℝ) < (S_nat : ℝ) := by unfold S_nat; norm_num
lemma D_posR : (0 : ℝ) < (D_nat : ℝ) := by unfold D_nat; norm_num
lemma S_val_eq : (S_val : ℝ) = (S_nat : ℝ) := by unfold S_val S_nat; norm_num
lemma D_val_eq : (D_val : ℝ) = (D_nat : ℝ) := by unfold D_val D_nat; norm_num
lemma S_posZ : (0 : ℤ) < S_val := by unfold S_val; decide
lemma S_posN : (0 : ℕ) < S_nat := by unfold S_nat; decide

def InNIV (iv : NIV) (x : ℝ) : Prop :=
  (iv.1 : ℝ) ≤ (S_nat : ℝ) * x ∧ (S_nat : ℝ) * x ≤ (iv.2 : ℝ)

def InIV (iv : IV) (x : ℝ) : Prop :=
  (iv.1 : ℝ) ≤ (S_val : ℝ) * x ∧ (S_val : ℝ) * x ≤ (iv.2 : ℝ)

lemma toIV_inIV {iv : NIV} {x : ℝ} (hx : InNIV iv x) : InIV (toIV iv) x := by
  rw [InIV, S_val_eq]; exact ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩

lemma ndn_mul_le (a b : ℕ) : ((ndn a b * b : ℕ) : ℝ) ≤ (a : ℝ) := by
  exact_mod_cast Nat.div_mul_le_self a b

lemma le_nup_mul (a b : ℕ) (hb : 0 < b) : (a : ℝ) ≤ ((nup a b * b : ℕ) : ℝ) := by
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at hdiv
  set q := (a + b - 1) / b
  set r := (a + b - 1) % b
  have h : a ≤ q * b := by omega
  exact_mod_cast h

lemma idivDn_mul_le (a b : ℤ) (hb : 0 < b) : idivDn a b * b ≤ a := by
  have hbn : 0 < b.toNat := by omega
  have hb_eq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.le
  by_cases ha : 0 ≤ a
  · simp only [idivDn, ha, ite_true]
    have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
    have hZ : ((a.toNat / b.toNat : ℕ) : ℤ) * (b.toNat : ℤ) ≤ (a.toNat : ℤ) := by
      exact_mod_cast Nat.div_mul_le_self _ _
    rw [hb_eq, ha_eq] at hZ; exact hZ
  · simp only [idivDn, ha, ite_false]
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
    have hZ : (m : ℤ) ≤ (b.toNat : ℤ) * ((N.toNat / b.toNat : ℕ) : ℤ) := by exact_mod_cast hnat
    nlinarith

lemma le_idivUp_mul (a b : ℤ) (hb : 0 < b) : a ≤ idivUp a b * b := by
  have h := idivDn_mul_le (-a) b hb; unfold idivUp; linarith

lemma inNIV_nRat (a b : ℕ) (hb : 0 < b) : InNIV (nRat a b) ((a : ℝ) / b) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 := ndn_mul_le (a * S_nat) b
  have h2 := le_nup_mul (a * S_nat) b hb
  push_cast at h1 h2
  constructor <;> simp only [nRat]
  · rw [mul_div_assoc', le_div_iff₀ hbR]; linarith
  · rw [mul_div_assoc', div_le_iff₀ hbR]; linarith

lemma inNIV_nAdd {x y : NIV} {X Y : ℝ} (hx : InNIV x X) (hy : InNIV y Y) :
    InNIV (nAdd x y) (X + Y) := by
  constructor <;> simp only [nAdd] <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma inNIV_nScale {k : ℕ} {x : NIV} {X : ℝ} (hx : InNIV x X) :
    InNIV (nScale x k) ((k : ℝ) * X) := by
  have hk : (0 : ℝ) ≤ k := by positivity
  constructor <;> simp only [nScale] <;> push_cast <;> nlinarith [hx.1, hx.2, hk]

lemma inNIV_nDiv {x : NIV} {d : ℕ} {X : ℝ} (hd : 0 < d) (hx : InNIV x X) :
    InNIV (nDiv x d) (X / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := ndn_mul_le x.1 d
  have h2 := le_nup_mul x.2 d hd
  push_cast at h1 h2
  constructor <;> simp only [nDiv]
  · rw [mul_div_assoc', le_div_iff₀ hdR]; nlinarith [hx.1]
  · rw [mul_div_assoc', div_le_iff₀ hdR]; nlinarith [hx.2]

lemma inNIV_nMul {x y : NIV} {X Y : ℝ} (hx : InNIV x X) (hy : InNIV y Y) :
    InNIV (nMul x y) (X * Y) := by
  have hX0 : 0 ≤ (S_nat : ℝ) * X := le_trans (Nat.cast_nonneg _) hx.1
  have hY0 : 0 ≤ (S_nat : ℝ) * Y := le_trans (Nat.cast_nonneg _) hy.1
  have hlo : (x.1 : ℝ) * y.1 ≤ ((S_nat : ℝ) * X) * ((S_nat : ℝ) * Y) :=
    mul_le_mul hx.1 hy.1 (Nat.cast_nonneg _) hX0
  have hhi : ((S_nat : ℝ) * X) * ((S_nat : ℝ) * Y) ≤ (x.2 : ℝ) * y.2 :=
    mul_le_mul hx.2 hy.2 hY0 (le_trans hX0 hx.2)
  have h1 := ndn_mul_le (x.1 * y.1) S_nat
  have h2 := le_nup_mul (x.2 * y.2) S_nat S_posN
  push_cast at h1 h2
  have heq : (S_nat : ℝ) * X * ((S_nat : ℝ) * Y) = ((S_nat : ℝ) * (X * Y)) * (S_nat : ℝ) := by ring
  rw [heq] at hlo hhi
  constructor <;> simp only [nMul]
  · exact le_of_mul_le_mul_right (le_trans h1 hlo) S_posR
  · exact le_of_mul_le_mul_right (le_trans hhi h2) S_posR

lemma inNIV_nSq {x : NIV} {X : ℝ} (hx : InNIV x X) : InNIV (nSq x) (X ^ 2) := by
  have h := inNIV_nMul hx hx
  rw [← sq] at h
  exact h

lemma inNIV_nSub {x y : NIV} {X Y : ℝ} (hXY : Y ≤ X) (hx : InNIV x X) (hy : InNIV y Y) :
    InNIV (nSubClamped x y) (X - Y) := by
  constructor <;> simp only [nSubClamped]
  · by_cases h : y.2 ≤ x.1
    · rw [Nat.cast_sub h]; linarith [hx.1, hy.2]
    · simp only [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hXY)
  · have hyx : y.1 ≤ x.2 := by
      have : (y.1 : ℝ) ≤ (x.2 : ℝ) := by nlinarith [hx.2, hy.1, hXY, S_posR]
      exact_mod_cast this
    rw [Nat.cast_sub hyx]; linarith [hx.2, hy.1]

lemma inNIV_nPow19 {x : NIV} {X : ℝ} (hx : InNIV x X) : InNIV (nPow19 x) (X ^ 19) := by
  have hx2 := inNIV_nSq hx
  have hx3 := inNIV_nMul hx2 hx
  have hx4 := inNIV_nSq hx2
  have hx8 := inNIV_nSq hx4
  have hx16 := inNIV_nSq hx8
  have h := inNIV_nMul hx16 hx3
  unfold nPow19
  rwa [show (((X ^ 2) ^ 2) ^ 2) ^ 2 * (X ^ 2 * X) = X ^ 19 from by ring] at h

lemma inNIV_nPow20 {x : NIV} {X : ℝ} (hx : InNIV x X) : InNIV (nPow20 x) (X ^ 20) := by
  have hx2 := inNIV_nSq hx
  have hx4 := inNIV_nSq hx2
  have hx8 := inNIV_nSq hx4
  have hx16 := inNIV_nSq hx8
  have h := inNIV_nMul hx16 hx4
  unfold nPow20
  rwa [show (((X ^ 2) ^ 2) ^ 2) ^ 2 * (X ^ 2) ^ 2 = X ^ 20 from by ring] at h

lemma inIV_iAdd {x y : IV} {X Y : ℝ} (hx : InIV x X) (hy : InIV y Y) :
    InIV (ivAdd x y) (X + Y) := by
  constructor <;> simp only [ivAdd] <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma inIV_iSub {x y : IV} {X Y : ℝ} (hx : InIV x X) (hy : InIV y Y) :
    InIV (ivSub x y) (X - Y) := by
  constructor <;> simp only [ivSub] <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma inIV_iScale {k : ℤ} {x : IV} {X : ℝ} (hx : InIV x X) :
    InIV (ivScale x k) ((k : ℝ) * X) := by
  by_cases hk : 0 ≤ k
  · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [ivScale, hk, ite_true]
    constructor <;> push_cast <;> nlinarith [hx.1, hx.2, hkR]
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
    simp only [ivScale, hk, ite_false]
    constructor <;> push_cast <;> nlinarith [hx.1, hx.2, hkR]

lemma inIV_iDivPos {x : IV} {d : ℤ} {X : ℝ} (hd : 0 < d) (hx : InIV x X) :
    InIV (ivDivPosInt x d) (X / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((idivDn x.1 d * d : ℤ) : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast idivDn_mul_le x.1 d hd
  have h2 : (x.2 : ℝ) ≤ ((idivUp x.2 d * d : ℤ) : ℝ) := by exact_mod_cast le_idivUp_mul x.2 d hd
  push_cast at h1 h2
  constructor <;> simp only [ivDivPosInt]
  · rw [mul_div_assoc', le_div_iff₀ hdR]; nlinarith [hx.1]
  · rw [mul_div_assoc', div_le_iff₀ hdR]; nlinarith [hx.2]

lemma prod_between_corners {x y : IV} {X Y : ℝ} (hx : InIV x X) (hy : InIV y Y) :
    (min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℝ) ≤ (S_val : ℝ) * X * ((S_val : ℝ) * Y) ∧
    (S_val : ℝ) * X * ((S_val : ℝ) * Y) ≤ (max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℝ) := by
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
  have hx1_bnd : ((min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) ≤ (x.1 : ℝ) * ((S_val : ℝ) * Y) ∧
      (x.1 : ℝ) * ((S_val : ℝ) * Y) ≤ ((max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) := by
    rcases le_total (0 : ℝ) (x.1 : ℝ) with h | h
    · exact ⟨le_trans hmin1 (mul_le_mul_of_nonneg_left hb.1 h), le_trans (mul_le_mul_of_nonneg_left hb.2 h) hmax2⟩
    · exact ⟨le_trans hmin2 (mul_le_mul_of_nonpos_left hb.2 h), le_trans (mul_le_mul_of_nonpos_left hb.1 h) hmax1⟩
  have hx2_bnd : ((min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) ≤ (x.2 : ℝ) * ((S_val : ℝ) * Y) ∧
      (x.2 : ℝ) * ((S_val : ℝ) * Y) ≤ ((max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) := by
    rcases le_total (0 : ℝ) (x.2 : ℝ) with h | h
    · exact ⟨le_trans hmin3 (mul_le_mul_of_nonneg_left hb.1 h), le_trans (mul_le_mul_of_nonneg_left hb.2 h) hmax4⟩
    · exact ⟨le_trans hmin4 (mul_le_mul_of_nonpos_left hb.2 h), le_trans (mul_le_mul_of_nonpos_left hb.1 h) hmax3⟩
  rcases le_total (0 : ℝ) ((S_val : ℝ) * Y) with hv | hv
  · exact ⟨le_trans hx1_bnd.1 (mul_le_mul_of_nonneg_right ha.1 hv), le_trans (mul_le_mul_of_nonneg_right ha.2 hv) hx2_bnd.2⟩
  · exact ⟨le_trans hx2_bnd.1 (mul_le_mul_of_nonpos_right ha.2 hv), le_trans (mul_le_mul_of_nonpos_right ha.1 hv) hx1_bnd.2⟩


lemma inIV_iMul {x y : IV} {X Y : ℝ} (hx : InIV x X) (hy : InIV y Y) :
    InIV (ivMul x y) (X * Y) := by
  have hSR : (0 : ℝ) < S_val := by rw [S_val_eq]; exact S_posR
  have hc := prod_between_corners hx hy
  have hm_dn : ((idivDn (min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2)) S_val * S_val : ℤ) : ℝ) ≤
      ((min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) := by
    exact_mod_cast idivDn_mul_le _ S_val S_posZ
  have hm_up : ((max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2) : ℤ) : ℝ) ≤
      ((idivUp (max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2)) S_val * S_val : ℤ) : ℝ) := by
    exact_mod_cast le_idivUp_mul _ S_val S_posZ
  push_cast at hm_dn hm_up
  have heq : (S_val : ℝ) * X * ((S_val : ℝ) * Y) = ((S_val : ℝ) * (X * Y)) * (S_val : ℝ) := by ring
  rw [heq] at hc
  constructor <;> simp only [ivMul]
  · exact le_of_mul_le_mul_right (le_trans hm_dn hc.1) hSR
  · exact le_of_mul_le_mul_right (le_trans hc.2 hm_up) hSR

lemma inNIV_PI : InNIV (PI_L, PI_H) Real.pi := by
  have h1 : (3141592 : ℝ) / 1000000 < Real.pi := by linarith [Real.pi_gt_d6]
  have h2 : Real.pi < (3141593 : ℝ) / 1000000 := by linarith [Real.pi_lt_d6]
  have hnr1 := inNIV_nRat 3141592 1000000 (by decide)
  have hnr2 := inNIV_nRat 3141593 1000000 (by decide)
  simp only [nRat] at hnr1 hnr2
  have hpi := PI_ok
  have hL : (PI_L : ℝ) = (ndn (3141592 * S_nat) 1000000 : ℕ) := by
    have := congrArg Prod.fst hpi; exact_mod_cast this.symm
  have hH : (PI_H : ℝ) = (nup (3141593 * S_nat) 1000000 : ℕ) := by
    have := congrArg Prod.snd hpi; exact_mod_cast this.symm
  constructor
  · rw [hL]; exact le_trans hnr1.1 (mul_le_mul_of_nonneg_left h1.le S_posR.le)
  · rw [hH]; exact le_trans (mul_le_mul_of_nonneg_left h2.le S_posR.le) hnr2.2

lemma inNIV_RT3 : InNIV (RT3_L, RT3_H) (Real.sqrt 3) := by
  have h1 : (1732050 : ℝ) / 1000000 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2 : Real.sqrt 3 ≤ (1732051 : ℝ) / 1000000 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hnr1 := inNIV_nRat 1732050 1000000 (by decide)
  have hnr2 := inNIV_nRat 1732051 1000000 (by decide)
  simp only [nRat] at hnr1 hnr2
  have hrt := RT3_ok
  have hL : (RT3_L : ℝ) = (ndn (1732050 * S_nat) 1000000 : ℕ) := by
    have := congrArg Prod.fst hrt; exact_mod_cast this.symm
  have hH : (RT3_H : ℝ) = (nup (1732051 * S_nat) 1000000 : ℕ) := by
    have := congrArg Prod.snd hrt; exact_mod_cast this.symm
  constructor
  · rw [hL]; exact le_trans hnr1.1 (mul_le_mul_of_nonneg_left h1 S_posR.le)
  · rw [hH]; exact le_trans (mul_le_mul_of_nonneg_left h2 S_posR.le) hnr2.2

lemma inNIV_TS : InNIV (TS_L, TS_H) (20 * Real.pi / Real.sqrt 3) := by
  have hpi := inNIV_PI
  have hrt := inNIV_RT3
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hRT_pos : 0 < RT3_L := by unfold RT3_L; decide
  have hts := TS_ok
  have hL : (TS_L : ℝ) = (ndn (20 * PI_L * S_nat) RT3_H : ℕ) := by
    have := congrArg Prod.fst hts; exact_mod_cast this.symm
  have hH : (TS_H : ℝ) = (nup (20 * PI_H * S_nat) RT3_L : ℕ) := by
    have := congrArg Prod.snd hts; exact_mod_cast this.symm
  have hdn := ndn_mul_le (20 * PI_L * S_nat) RT3_H
  have hup := le_nup_mul (20 * PI_H * S_nat) RT3_L hRT_pos
  push_cast at hdn hup
  constructor
  · rw [hL, mul_div_assoc', le_div_iff₀ hs3]
    refine le_of_mul_le_mul_right ?_ S_posR
    have h1 : (ndn (20 * PI_L * S_nat) RT3_H : ℝ) * (S_nat * Real.sqrt 3) ≤
        (ndn (20 * PI_L * S_nat) RT3_H : ℝ) * RT3_H :=
      mul_le_mul_of_nonneg_left hrt.2 (Nat.cast_nonneg _)
    have h2 : 20 * (PI_L : ℝ) * S_nat ≤ 20 * (S_nat * Real.pi) * S_nat :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi.1 (by norm_num)) S_posR.le
    calc (ndn (20 * PI_L * S_nat) RT3_H : ℝ) * Real.sqrt 3 * S_nat
        = (ndn (20 * PI_L * S_nat) RT3_H : ℝ) * (S_nat * Real.sqrt 3) := by ring
      _ ≤ 20 * (S_nat * Real.pi) * S_nat := le_trans h1 (le_trans hdn h2)
      _ = S_nat * (20 * Real.pi) * S_nat := by ring
  · rw [hH, mul_div_assoc', div_le_iff₀ hs3]
    refine le_of_mul_le_mul_right ?_ S_posR
    have h1 : (S_nat * (20 * Real.pi)) * S_nat ≤ 20 * (PI_H : ℝ) * S_nat := by
      have : (20 : ℝ) * Real.pi * S_nat ≤ 20 * (PI_H : ℝ) := by
        calc 20 * Real.pi * S_nat = 20 * (S_nat * Real.pi) := by ring
          _ ≤ 20 * PI_H := mul_le_mul_of_nonneg_left hpi.2 (by norm_num)
      calc S_nat * (20 * Real.pi) * S_nat = (20 * Real.pi * S_nat) * S_nat := by ring
        _ ≤ 20 * PI_H * S_nat := mul_le_mul_of_nonneg_right this S_posR.le
    have h2 : (nup (20 * PI_H * S_nat) RT3_L : ℝ) * RT3_L ≤
        (nup (20 * PI_H * S_nat) RT3_L : ℝ) * (S_nat * Real.sqrt 3) :=
      mul_le_mul_of_nonneg_left hrt.1 (Nat.cast_nonneg _)
    calc S_nat * (20 * Real.pi) * S_nat ≤ (nup (20 * PI_H * S_nat) RT3_L : ℝ) * (S_nat * Real.sqrt 3) :=
          le_trans h1 (le_trans hup h2)
      _ = (nup (20 * PI_H * S_nat) RT3_L : ℝ) * Real.sqrt 3 * S_nat := by ring

noncomputable def C_poly (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)

noncomputable def S_poly (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)

lemma hasDerivAt_S (n : ℕ) (t : ℝ) : HasDerivAt (S_poly n) (C_poly n t) t := by
  have hd : HasDerivAt (fun x => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ))
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k) / (Nat.factorial (2 * k + 1) : ℝ)) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hp := hasDerivAt_pow (2 * k + 1) t
    convert (hp.const_mul ((-1 : ℝ) ^ k)).div_const (Nat.factorial (2 * k + 1) : ℝ) using 1
    rw [Nat.add_sub_cancel]; push_cast; ring
  change HasDerivAt (fun x => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) (C_poly n t) t
  convert hd using 1
  unfold C_poly
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfac : (Nat.factorial (2 * k + 1) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne : (Nat.factorial (2 * k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac]; field_simp [hne, hk1]

lemma hasDerivAt_C (n : ℕ) (t : ℝ) : HasDerivAt (C_poly (n + 1)) (-S_poly n t) t := by
  have hexp : ∀ x, C_poly (n + 1) x = 1 + ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 2) / (Nat.factorial (2 * k + 2) : ℝ) := by
    intro x; simp only [C_poly, Finset.sum_range_succ']
    rw [mul_zero, pow_zero, one_mul, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun k _ => ?_)
    ring_nf
  have hd : HasDerivAt (fun x => 1 + ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 2) / (Nat.factorial (2 * k + 2) : ℝ))
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * ((2 * k + 2 : ℕ) : ℝ) * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 2) : ℝ)) t := by
    refine (HasDerivAt.fun_sum fun k _ => ?_).const_add 1
    have hp := hasDerivAt_pow (2 * k + 2) t
    convert (hp.const_mul ((-1 : ℝ) ^ (k + 1))).div_const (Nat.factorial (2 * k + 2) : ℝ) using 1
    rw [show 2 * k + 2 - 1 = 2 * k + 1 from by omega]; push_cast; ring
  rw [show C_poly (n + 1) = _ from funext hexp]
  convert hd using 1
  unfold S_poly
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfac : (Nat.factorial (2 * k + 2) : ℝ) = ((2 * k + 2 : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk2 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac, pow_succ]; field_simp [hne, hk2]; ring

lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ s, 0 ≤ s → HasDerivAt f (f' s) s) (hp : ∀ s, 0 ≤ s → 0 ≤ f' s)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := interior_subset hs
      rw [(hd s hs0).deriv]
      exact hp s hs0
  exact h0.trans (hm (by simp) ht ht)

lemma taylor_trig_bounds : ∀ m : ℕ,
    (∀ t ≥ 0, Real.cos t ≤ C_poly (2 * m + 1) t) ∧
    (∀ t ≥ 0, Real.sin t ≤ S_poly (2 * m + 1) t) ∧
    (∀ t ≥ 0, C_poly (2 * m + 2) t ≤ Real.cos t) ∧
    (∀ t ≥ 0, S_poly (2 * m + 2) t ≤ Real.sin t) := by
  intro m
  induction m with
  | zero =>
    have h1 : ∀ t ≥ 0, Real.cos t ≤ C_poly 1 t := by
      intro t _
      simp only [C_poly, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
      exact Real.cos_le_one t
    have h2 : ∀ t ≥ 0, Real.sin t ≤ S_poly 1 t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => S_poly 1 s - Real.sin s) (f' := fun s => C_poly 1 s - Real.cos s)
      · simp only [S_poly, Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, Real.sin_zero, sub_zero, le_refl]
      · intro s _; exact (hasDerivAt_S 1 s).sub (Real.hasDerivAt_sin s)
      · intro s hs; exact sub_nonneg.mpr (h1 s hs)
      · exact ht
    have h3 : ∀ t ≥ 0, C_poly 2 t ≤ Real.cos t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => Real.cos s - C_poly 2 s) (f' := fun s => S_poly 1 s - Real.sin s)
      · simp only [C_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        norm_num [Nat.factorial]
      · intro s _; exact (Real.hasDerivAt_cos s).sub (hasDerivAt_C 1 s) |>.congr_deriv (by ring)
      · intro s hs; exact sub_nonneg.mpr (h2 s hs)
      · exact ht
    have h4 : ∀ t ≥ 0, S_poly 2 t ≤ Real.sin t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => Real.sin s - S_poly 2 s) (f' := fun s => Real.cos s - C_poly 2 s)
      · simp only [S_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        norm_num [Nat.factorial]
      · intro s _; exact (Real.hasDerivAt_sin s).sub (hasDerivAt_S 2 s)
      · intro s hs; exact sub_nonneg.mpr (h3 s hs)
      · exact ht
    exact ⟨h1, h2, h3, h4⟩
  | succ m ih =>
    have hC0 : ∀ n ≥ 1, C_poly n 0 = 1 := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [C_poly, Finset.sum_range_succ']
      rw [mul_zero, pow_zero, one_mul, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have hz : ∑ i ∈ Finset.range k, (-1 : ℝ) ^ (i + 1) * (0 : ℝ) ^ (2 * (i + 1)) / (Nat.factorial (2 * (i + 1)) : ℝ) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega), mul_zero, zero_div]
      rw [hz, zero_add]
    have hS0 : ∀ n, S_poly n 0 = 0 := fun n => by
      simp only [S_poly]
      exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega), mul_zero, zero_div]
    have h1 : ∀ t ≥ 0, Real.cos t ≤ C_poly (2 * (m + 1) + 1) t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => C_poly (2 * (m + 1) + 1) s - Real.cos s) (f' := fun s => Real.sin s - S_poly (2 * m + 2) s)
      · rw [hC0 _ (by omega), Real.cos_zero, sub_self]
      · intro s _
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega]
        exact (hasDerivAt_C (2 * m + 2) s).sub (Real.hasDerivAt_cos s) |>.congr_deriv (by ring)
      · intro s hs; exact sub_nonneg.mpr (ih.2.2.2 s hs)
      · exact ht
    have h2 : ∀ t ≥ 0, Real.sin t ≤ S_poly (2 * (m + 1) + 1) t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => S_poly (2 * (m + 1) + 1) s - Real.sin s) (f' := fun s => C_poly (2 * (m + 1) + 1) s - Real.cos s)
      · rw [hS0 _, Real.sin_zero, sub_self]
      · intro s _; exact (hasDerivAt_S _ s).sub (Real.hasDerivAt_sin s)
      · intro s hs; exact sub_nonneg.mpr (h1 s hs)
      · exact ht
    have h3 : ∀ t ≥ 0, C_poly (2 * (m + 1) + 2) t ≤ Real.cos t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => Real.cos s - C_poly (2 * (m + 1) + 2) s) (f' := fun s => S_poly (2 * (m + 1) + 1) s - Real.sin s)
      · rw [hC0 _ (by omega), Real.cos_zero, sub_self]
      · intro s _
        rw [show 2 * (m + 1) + 2 = (2 * (m + 1) + 1) + 1 by omega]
        exact (Real.hasDerivAt_cos s).sub (hasDerivAt_C (2 * (m + 1) + 1) s) |>.congr_deriv (by ring)
      · intro s hs; exact sub_nonneg.mpr (h2 s hs)
      · exact ht
    have h4 : ∀ t ≥ 0, S_poly (2 * (m + 1) + 2) t ≤ Real.sin t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => Real.sin s - S_poly (2 * (m + 1) + 2) s) (f' := fun s => Real.cos s - C_poly (2 * (m + 1) + 2) s)
      · rw [hS0 _, Real.sin_zero, sub_self]
      · intro s _; exact (Real.hasDerivAt_sin s).sub (hasDerivAt_S _ s)
      · intro s hs; exact sub_nonneg.mpr (h3 s hs)
      · exact ht
    exact ⟨h1, h2, h3, h4⟩

lemma cos_ge_C6 {t : ℝ} (ht : 0 ≤ t) : C_poly 6 t ≤ Real.cos t := (taylor_trig_bounds 2).2.2.1 t ht
lemma cos_le_C7 {t : ℝ} (ht : 0 ≤ t) : Real.cos t ≤ C_poly 7 t := (taylor_trig_bounds 3).1 t ht
lemma sin_ge_S4 {t : ℝ} (ht : 0 ≤ t) : S_poly 4 t ≤ Real.sin t := (taylor_trig_bounds 1).2.2.2 t ht
lemma sin_le_S5 {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ S_poly 5 t := (taylor_trig_bounds 2).2.1 t ht

lemma C6_eq (t : ℝ) :
    C_poly 6 t = (1 + t ^ 4 / 24 + t ^ 8 / 40320) - (t ^ 2 / 2 + t ^ 6 / 720 + t ^ 10 / 3628800) := by
  simp only [C_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]; ring

lemma C7_eq (t : ℝ) :
    C_poly 7 t = (1 + t ^ 4 / 24 + t ^ 8 / 40320 + t ^ 12 / 479001600) - (t ^ 2 / 2 + t ^ 6 / 720 + t ^ 10 / 3628800) := by
  simp only [C_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]; ring

lemma S4_eq (t : ℝ) :
    S_poly 4 t = (t + t ^ 5 / 120) - (t ^ 3 / 6 + t ^ 7 / 5040) := by
  simp only [S_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]; ring

lemma S5_eq (t : ℝ) :
    S_poly 5 t = (t + t ^ 5 / 120 + t ^ 9 / 362880) - (t ^ 3 / 6 + t ^ 7 / 5040) := by
  simp only [S_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]; ring

lemma inNIV_tayStep {x_iv y_iv : NIV} {x y z : ℝ} (k : ℕ) (hk : 0 < k)
    (hx : InNIV x_iv x) (hy : InNIV y_iv y) (hz : z = x * y / (k : ℝ)) :
    InNIV (nDiv (nMul x_iv y_iv) k) z := by
  simpa only [hz] using inNIV_nDiv hk (inNIV_nMul hx hy)


lemma inNIV_eq {iv : NIV} {x y : ℝ} (h : InNIV iv x) (hxy : x = y) : InNIV iv y := by
  simpa only [hxy] using h

lemma inIV_eq {iv : IV} {x y : ℝ} (h : InIV iv x) (hxy : x = y) : InIV iv y := by
  simpa only [hxy] using h

end Sphere.Work.M436

