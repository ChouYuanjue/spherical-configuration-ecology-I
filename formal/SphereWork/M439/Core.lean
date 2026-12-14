import SphereTasks.Part4
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

open scoped BigOperators
open Sphere.Tasks

namespace Sphere.Work.M439

def S_nat : ℕ := 35184372088832
def S_val : ℤ := 35184372088832
def D_nat : ℕ := 102400
def D_val : ℤ := 102400

abbrev NIV := ℕ × ℕ
abbrev IV := ℤ × ℤ

def ndn (a b : ℕ) : ℕ := a / b
def nup (a b : ℕ) : ℕ := (b - 1 + a) / b
def nRat (a b : ℕ) : NIV := (ndn (a * S_nat) b, nup (a * S_nat) b)
def nAdd (x y : NIV) : NIV := (x.1 + y.1, x.2 + y.2)
def nMul (x y : NIV) : NIV := (ndn (x.1 * y.1) S_nat, nup (x.2 * y.2) S_nat)
def nSq (x : NIV) : NIV := (ndn (x.1 * x.1) S_nat, nup (x.2 * x.2) S_nat)
def nDiv (x : NIV) (k : ℕ) : NIV := (ndn x.1 k, nup x.2 k)
def nScale (x : NIV) (k : ℕ) : NIV := (k * x.1, k * x.2)
def nSubClamped (x y : NIV) : NIV := (x.1 - y.2, x.2 - y.1)
def nRoot (x : NIV) : NIV :=
  let r := Nat.sqrt (x.2 * S_nat)
  (Nat.sqrt (x.1 * S_nat), if r * r < x.2 * S_nat then r + 1 else r)
def nDivNIV (b a : NIV) : NIV := (ndn (b.1 * S_nat) a.2, nup (b.2 * S_nat) a.1)

def nPow23 (x : NIV) : NIV :=
  let x2 := nSq x
  let x4 := nSq x2
  let x8 := nSq x4
  let x16 := nSq x8
  let x7 := nMul x4 (nMul x2 x)
  nMul x16 x7

def nPow24 (x : NIV) : NIV :=
  let x2 := nSq x
  let x4 := nSq x2
  let x8 := nSq x4
  let x16 := nSq x8
  nMul x16 x8

def PI_L : ℕ := 110534941879297
def PI_H : ℕ := 110534977063670

theorem PI_ok : (ndn (3141592 * S_nat) 1000000, nup (3141593 * S_nat) 1000000) = (PI_L, PI_H) := by decide

def cosLbN (xh_pt : ℕ) : ℕ :=
  let t := nMul (xh_pt, xh_pt) (PI_H, PI_H)
  let y := nSq t
  let c1 := nDiv (nMul (S_nat, S_nat) y) 2
  let c2 := nDiv (nMul c1 y) 12
  let c3 := nDiv (nMul c2 y) 30
  let c4 := nDiv (nMul c3 y) 56
  let c5 := nDiv (nMul c4 y) 90
  let c6 := nDiv (nMul c5 y) 132
  let c7 := nDiv (nMul c6 y) 182
  (S_nat + c2.1 + c4.1 + c6.1) - (c1.2 + c3.2 + c5.2 + c7.2)

def cosUbN (xl_pt : ℕ) : ℕ :=
  let t := nMul (xl_pt, xl_pt) (PI_L, PI_L)
  let y := nSq t
  let c1 := nDiv (nMul (S_nat, S_nat) y) 2
  let c2 := nDiv (nMul c1 y) 12
  let c3 := nDiv (nMul c2 y) 30
  let c4 := nDiv (nMul c3 y) 56
  let c5 := nDiv (nMul c4 y) 90
  let c6 := nDiv (nMul c5 y) 132
  let c7 := nDiv (nMul c6 y) 182
  let c8 := nDiv (nMul c7 y) 240
  min S_nat ((S_nat + c2.2 + c4.2 + c6.2 + c8.2) - (c1.1 + c3.1 + c5.1 + c7.1))

def nCos (x : NIV) : NIV := (cosLbN x.2, cosUbN x.1)

def sinLbN (xl_pt : ℕ) : ℕ :=
  let t := nMul (xl_pt, xl_pt) (PI_L, PI_L)
  let y := nSq t
  let s1 := nDiv (nMul t y) 6
  let s2 := nDiv (nMul s1 y) 20
  let s3 := nDiv (nMul s2 y) 42
  let s4 := nDiv (nMul s3 y) 72
  let s5 := nDiv (nMul s4 y) 110
  (t.1 + s2.1 + s4.1) - (s1.2 + s3.2 + s5.2)

def SIN_CAP : ℕ := 17591834200695
theorem SIN_CAP_eq : S_nat * 49999 / 100000 = SIN_CAP := by decide
lemma SIN_CAP_le : (SIN_CAP : ℝ) ≤ (S_nat : ℝ) * (49999 / 100000) := by unfold SIN_CAP S_nat; norm_num

def sinUbN (xh_pt : ℕ) : ℕ :=
  if SIN_CAP ≤ xh_pt then S_nat else
  let t := nMul (xh_pt, xh_pt) (PI_H, PI_H)
  let y := nSq t
  let s1 := nDiv (nMul t y) 6
  let s2 := nDiv (nMul s1 y) 20
  let s3 := nDiv (nMul s2 y) 42
  let s4 := nDiv (nMul s3 y) 72
  let s5 := nDiv (nMul s4 y) 110
  let s6 := nDiv (nMul s5 y) 156
  min S_nat ((t.2 + s2.2 + s4.2 + s6.2) - (s1.1 + s3.1 + s5.1))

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

def trigBox (right : Bool) (xl xh : ℕ) : IV × IV :=
  if !right then
    let x := (ndn (xl * S_nat) D_nat, nup (xh * S_nat) D_nat)
    (toIV (nCos x), toIV (nSin x))
  else
    let xp := (ndn ((xl - 51200) * S_nat) D_nat, nup ((xh - 51200) * S_nat) D_nat)
    (ivScale (toIV (nSin xp)) (-1), toIV (nCos xp))

def trigMid (right : Bool) (xl xh : ℕ) : IV :=
  if !right then
    let xc := nRat (xl + xh) (2 * D_nat)
    toIV (nCos xc)
  else
    let xpc := nRat (xl + xh - 102400) (2 * D_nat)
    ivScale (toIV (nSin xpc)) (-1)

def tailFN (q r x : NIV) (co : IV) : Option IV :=
  let one := nRat 1 1
  let omq := nSubClamped one q
  let omr := nSubClamped one r
  let Uq := nDiv (nScale omq 3) 2
  let Ur := nDiv (nScale omr 3) 2
  let usum := nDiv (nAdd (nPow24 Uq) (nPow24 Ur)) 2
  let gB := ivMul (toIV (nRoot (nMul omq omr))) co
  let sqr := toIV (nRoot (nMul q r))
  let inner := ivDivPosInt (ivScale (ivAdd (ivAdd (S_val, S_val) gB) sqr) 3) 4
  if 0 ≤ inner.1 then
    let v24 := nScale (nPow24 (inner.1.toNat, inner.2.toNat)) 2
    let dx := ivSub (toIV x) (idivDn S_val 2, idivUp S_val 2)
    let lin := ivScale (ivMul (PI_L, PI_H) dx) 24
    some (ivSub (ivAdd (ivAdd (toIV usum) (toIV v24)) lin) (3 * S_val, 3 * S_val))
  else none

def boxV (q r : NIV) (co : IV) : Option NIV :=
  let one := nRat 1 1
  let omq := nSubClamped one q
  let omr := nSubClamped one r
  let gB := ivMul (toIV (nRoot (nMul omq omr))) co
  let sqr := toIV (nRoot (nMul q r))
  let inner := ivDivPosInt (ivScale (ivAdd (ivAdd (S_val, S_val) gB) sqr) 3) 4
  if 0 ≤ inner.1 then some (inner.1.toNat, inner.2.toNat) else none

def dfqIV (q r : NIV) (co : IV) (v23 : IV) : IV :=
  let one := nRat 1 1
  let omq := nSubClamped one q
  let omr := nSubClamped one r
  let a := nRoot q
  let b := nRoot r
  let c := nRoot omq
  let d := nRoot omr
  let gq := ivScale (ivSub (toIV (nDivNIV b a)) (ivMul (toIV (nDivNIV d c)) co)) 18
  let Uq := nDiv (nScale omq 3) 2
  ivSub (ivMul v23 gq) (ivScale (toIV (nPow23 Uq)) 18)

def dfxIV (q r : NIV) (si : IV) (v23 : IV) : IV :=
  let one := nRat 1 1
  let omq := nSubClamped one q
  let omr := nSubClamped one r
  let c := nRoot omq
  let d := nRoot omr
  let mul3 := ivMul (ivMul v23 (toIV (nMul c d))) (ivMul (PI_L, PI_H) si)
  ivAdd (ivScale mul3 (-36)) (ivScale (PI_L, PI_H) 24)

def linearOK (right : Bool) (ql qh rl rh xl xh : ℕ) : Bool :=
  let q := (ndn (ql * S_nat) D_nat, nup (qh * S_nat) D_nat)
  let r := (ndn (rl * S_nat) D_nat, nup (rh * S_nat) D_nat)
  let qc := nRat (ql + qh) (2 * D_nat)
  let rc := nRat (rl + rh) (2 * D_nat)
  let xc := nRat (xl + xh) (2 * D_nat)
  let co_c := trigMid right xl xh
  let tr := trigBox right xl xh
  let one := nRat 1 1
  let omq := nSubClamped one q
  let omr := nSubClamped one r
  let a := nRoot q
  let b := nRoot r
  let c := nRoot omq
  let d := nRoot omr
  if 0 < a.1 && 0 < b.1 && 0 < c.1 && 0 < d.1 then
    match tailFN qc rc xc co_c, boxV q r tr.1 with
    | some fc, some vB =>
      let v23 := toIV (nPow23 vB)
      let dfq := dfqIV q r tr.1 v23
      let dfr := dfqIV r q tr.1 v23
      let dfx := dfxIV q r tr.2 v23
      let dq : IV := (idivDn (((ql : ℤ) - qh) * S_val) (2 * D_val), idivUp (((qh : ℤ) - ql) * S_val) (2 * D_val))
      let dr : IV := (idivDn (((rl : ℤ) - rh) * S_val) (2 * D_val), idivUp (((rh : ℤ) - rl) * S_val) (2 * D_val))
      let dx : IV := (idivDn (((xl : ℤ) - xh) * S_val) (2 * D_val), idivUp (((xh : ℤ) - xl) * S_val) (2 * D_val))
      let tot := ivAdd fc (ivAdd (ivMul dfq dq) (ivAdd (ivMul dfr dr) (ivMul dfx dx)))
      decide (0 < tot.1)
    | _, _ => false
  else false

def leafOK (right : Bool) (kind ql qh rl rh xl xh : ℕ) : Bool :=
  ql ≤ qh && qh ≤ 102400 && rl ≤ rh && rh ≤ 102400 && xl ≤ xh && xh ≤ 55296 &&
  (if !right then xh ≤ 51200 else 51200 ≤ xl) &&
  if kind == 0 then
    33622 ≤ ql && qh ≤ 34644 && 33622 ≤ rl && rh ≤ 34644 && 50688 ≤ xl && xh ≤ 51712
  else if kind == 1 then
    let q := (ndn (ql * S_nat) D_nat, nup (qh * S_nat) D_nat)
    let r := (ndn (rl * S_nat) D_nat, nup (rh * S_nat) D_nat)
    let x := (ndn (xl * S_nat) D_nat, nup (xh * S_nat) D_nat)
    match tailFN q r x (trigBox right xl xh).1 with
    | some iv => decide (0 < iv.1)
    | none => false
  else
    10240 ≤ ql && qh ≤ 101376 && 10240 ≤ rl && rh ≤ 101376 && linearOK right ql qh rl rh xl xh

inductive BTree where
  | leaf (kind : ℕ) : BTree
  | splitQ (m : ℕ) (l r : BTree) : BTree
  | splitR (m : ℕ) (l r : BTree) : BTree
  | splitX (m : ℕ) (l r : BTree) : BTree

def treeCheck (right : Bool) : BTree → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf k, ql, qh, rl, rh, xl, xh => leafOK right k ql qh rl rh xl xh
  | .splitQ m l r, ql, qh, rl, rh, xl, xh =>
      ql ≤ m && m ≤ qh && treeCheck right l ql m rl rh xl xh && treeCheck right r m qh rl rh xl xh
  | .splitR m l r, ql, qh, rl, rh, xl, xh =>
      rl ≤ m && m ≤ rh && treeCheck right l ql qh rl m xl xh && treeCheck right r ql qh m rh xl xh
  | .splitX m l r, ql, qh, rl, rh, xl, xh =>
      xl ≤ m && m ≤ xh && treeCheck right l ql qh rl rh xl m && treeCheck right r ql qh rl rh m xh

noncomputable def objF (q r x : ℝ) : ℝ :=
  ((3 * (1 - q) / 2) ^ 24 + (3 * (1 - r) / 2) ^ 24) / 2 +
    2 * (3 * (1 + gapBase q r x + Real.sqrt (q * r)) / 4) ^ 24 + 24 * Real.pi * (x - 1 / 2) - 3

def InNIV (iv : NIV) (x : ℝ) : Prop := (iv.1 : ℝ) ≤ (S_nat : ℝ) * x ∧ (S_nat : ℝ) * x ≤ iv.2
def InIV (iv : IV) (x : ℝ) : Prop := (iv.1 : ℝ) ≤ (S_val : ℝ) * x ∧ (S_val : ℝ) * x ≤ iv.2

lemma S_posN : 0 < S_nat := by unfold S_nat; decide
lemma S_posR : (0 : ℝ) < S_nat := by unfold S_nat; norm_num
lemma S_posZ : (0 : ℤ) < S_val := by unfold S_val; decide
lemma D_posR : (0 : ℝ) < D_nat := by unfold D_nat; norm_num
lemma S_val_eq : (S_val : ℝ) = S_nat := by unfold S_val S_nat; norm_num
lemma D_val_eq : (D_val : ℝ) = D_nat := by unfold D_val D_nat; norm_num

lemma toIV_inIV {iv : NIV} {x : ℝ} (h : InNIV iv x) : InIV (toIV iv) x := by
  simpa [InIV, InNIV, toIV, S_val_eq] using h

lemma ndn_mul_le (a b : ℕ) : ((ndn a b * b : ℕ) : ℝ) ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

lemma le_nup_mul (a b : ℕ) (hb : 0 < b) : (a : ℝ) ≤ ((nup a b * b : ℕ) : ℝ) := by
  have hdiv := Nat.div_add_mod (b - 1 + a) b
  have hmod := Nat.mod_lt (b - 1 + a) hb
  rw [Nat.mul_comm] at hdiv
  have hle : a ≤ (b - 1 + a) / b * b := by omega
  exact_mod_cast hle

lemma idivDn_mul_le (a b : ℤ) (hb : 0 < b) : ((idivDn a b * b : ℤ) : ℝ) ≤ a := by
  have hbn : 0 < b.toNat := by omega
  have hb_eq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (le_of_lt hb)
  by_cases ha : 0 ≤ a
  · simp only [idivDn, ha, ite_true]
    have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
    have hZ : (((a.toNat / b.toNat : ℕ) : ℤ) * b) ≤ a := by
      rw [← hb_eq, ← ha_eq]; exact_mod_cast Nat.div_mul_le_self a.toNat b.toNat
    exact_mod_cast hZ
  · simp only [idivDn, ha, ite_false]
    set m : ℕ := (-a).toNat
    have hm_eq : (m : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    set N : ℤ := -a + b - 1
    have hN0 : 0 ≤ N := by omega
    have hN_eq : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN0
    have hdiv := Nat.div_add_mod N.toNat b.toNat
    have hmod := Nat.mod_lt N.toNat hbn
    have hnat : m ≤ (N.toNat / b.toNat) * b.toNat := by
      have hNnat : N.toNat = m + b.toNat - 1 := by omega
      rw [Nat.mul_comm] at hdiv; omega
    have hZ : (-((N.toNat / b.toNat : ℕ) : ℤ)) * b ≤ a := by
      have : (m : ℤ) ≤ ((N.toNat / b.toNat : ℕ) : ℤ) * (b.toNat : ℤ) := by exact_mod_cast hnat
      rw [hb_eq, hm_eq] at this; linarith
    exact_mod_cast hZ

lemma le_idivUp_mul (a b : ℤ) (hb : 0 < b) : a ≤ ((idivUp a b * b : ℤ) : ℝ) := by
  have h := idivDn_mul_le (-a) b hb; unfold idivUp; push_cast at h ⊢; linarith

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
  rwa [← sq] at h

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

lemma inNIV_nRoot {x : NIV} {X : ℝ} (hx0 : 0 ≤ X) (hx : InNIV x X) :
    InNIV (nRoot x) (Real.sqrt X) := by
  constructor <;> simp only [nRoot]
  · have hsq1 : ((Nat.sqrt (x.1 * S_nat) : ℕ) : ℝ) ^ 2 ≤ (x.1 : ℝ) * S_nat := by
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le' (x.1 * S_nat))
    have hsq2 : ((Nat.sqrt (x.1 * S_nat) : ℕ) : ℝ) ^ 2 ≤ ((S_nat : ℝ) * Real.sqrt X) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx0]; nlinarith [hx.1, S_posR]
    exact (abs_le_of_sq_le_sq' hsq2 (mul_nonneg S_posR.le (Real.sqrt_nonneg X))).2
  · set r := Nat.sqrt (x.2 * S_nat)
    have hlt : x.2 * S_nat < (r + 1) * (r + 1) := by simpa [r, sq] using Nat.lt_succ_sqrt' (x.2 * S_nat)
    have hN : x.2 * S_nat ≤ (if r * r < x.2 * S_nat then r + 1 else r) * (if r * r < x.2 * S_nat then r + 1 else r) := by
      split_ifs with h
      · exact hlt.le
      · exact le_of_not_gt h
    have hR : (x.2 : ℝ) * S_nat ≤ ((if r * r < x.2 * S_nat then r + 1 else r : ℕ) : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast hN
    have hsq2 : ((S_nat : ℝ) * Real.sqrt X) ^ 2 ≤ ((if r * r < x.2 * S_nat then r + 1 else r : ℕ) : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx0]; nlinarith [hx.2, S_posR]
    exact (abs_le_of_sq_le_sq' hsq2 (Nat.cast_nonneg _)).2

lemma inNIV_nDivNIV {b a : NIV} {B A : ℝ} (hA : 0 < A) (haL : 0 < a.1)
    (hb : InNIV b B) (ha : InNIV a A) :
    InNIV (nDivNIV b a) (B / A) := by
  have haH_R : (0 : ℝ) < a.2 := by nlinarith only [ha.1, ha.2, S_posR, hA]
  have h1 := ndn_mul_le (b.1 * S_nat) a.2
  have h2 := le_nup_mul (b.2 * S_nat) a.1 haL
  push_cast at h1 h2
  constructor <;> simp only [nDivNIV]
  · rw [mul_div_assoc', le_div_iff₀ hA]
    refine le_of_mul_le_mul_right ?_ haH_R
    have h1' : (ndn (b.1 * S_nat) a.2 : ℝ) * a.2 ≤ (S_nat : ℝ) * B * S_nat := by
      nlinarith only [h1, hb.1, S_posR]
    have h2' : (ndn (b.1 * S_nat) a.2 : ℝ) * (S_nat * A) ≤ (ndn (b.1 * S_nat) a.2 : ℝ) * a.2 :=
      mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg _)
    nlinarith only [h1', h2', S_posR, haH_R, hA]
  · rw [mul_div_assoc', div_le_iff₀ hA]
    have haL_R : (0 : ℝ) < a.1 := by exact_mod_cast haL
    refine le_of_mul_le_mul_right ?_ haL_R
    have h1' : (S_nat : ℝ) * B * S_nat ≤ (nup (b.2 * S_nat) a.1 : ℝ) * a.1 := by
      nlinarith only [h2, hb.2, S_posR]
    have h2' : (nup (b.2 * S_nat) a.1 : ℝ) * a.1 ≤ (nup (b.2 * S_nat) a.1 : ℝ) * (S_nat * A) :=
      mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg _)
    nlinarith only [h1', h2', S_posR, haL_R, hA]

lemma inNIV_nPow23 {x : NIV} {X : ℝ} (hx : InNIV x X) : InNIV (nPow23 x) (X ^ 23) := by
  have hx2 := inNIV_nSq hx
  have hx4 := inNIV_nSq hx2
  have hx8 := inNIV_nSq hx4
  have hx16 := inNIV_nSq hx8
  have hx7 := inNIV_nMul hx4 (inNIV_nMul hx2 hx)
  have h := inNIV_nMul hx16 hx7
  unfold nPow23
  rwa [show (((X ^ 2) ^ 2) ^ 2) ^ 2 * ((X ^ 2) ^ 2 * ((X ^ 2) * X)) = X ^ 23 from by ring] at h

lemma inNIV_nPow24 {x : NIV} {X : ℝ} (hx : InNIV x X) : InNIV (nPow24 x) (X ^ 24) := by
  have hx2 := inNIV_nSq hx
  have hx4 := inNIV_nSq hx2
  have hx8 := inNIV_nSq hx4
  have hx16 := inNIV_nSq hx8
  have h := inNIV_nMul hx16 hx8
  unfold nPow24
  rwa [show (((X ^ 2) ^ 2) ^ 2) ^ 2 * (((X ^ 2) ^ 2) ^ 2) = X ^ 24 from by ring] at h

lemma inIV_iAdd {x y : IV} {X Y : ℝ} (hx : InIV x X) (hy : InIV y Y) : InIV (ivAdd x y) (X + Y) := by
  constructor <;> simp only [ivAdd] <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma inIV_iSub {x y : IV} {X Y : ℝ} (hx : InIV x X) (hy : InIV y Y) : InIV (ivSub x y) (X - Y) := by
  constructor <;> simp only [ivSub] <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma inIV_iScale {k : ℤ} {x : IV} {X : ℝ} (hx : InIV x X) : InIV (ivScale x k) ((k : ℝ) * X) := by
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
  have h1 := idivDn_mul_le x.1 d hd
  have h2 := le_idivUp_mul x.2 d hd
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

lemma inIV_iMul {x y : IV} {X Y : ℝ} (hx : InIV x X) (hy : InIV y Y) : InIV (ivMul x y) (X * Y) := by
  have hSR : (0 : ℝ) < S_val := by rw [S_val_eq]; exact S_posR
  have hc := prod_between_corners hx hy
  have hm_dn := idivDn_mul_le (min4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2)) S_val S_posZ
  have hm_up := le_idivUp_mul (max4 (x.1*y.1) (x.1*y.2) (x.2*y.1) (x.2*y.2)) S_val S_posZ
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
      rw [(hd s hs0).deriv]; exact hp s hs0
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
      intro t _; simp only [C_poly, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]; exact Real.cos_le_one t
    have h2 : ∀ t ≥ 0, Real.sin t ≤ S_poly 1 t := by
      intro t ht; rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => S_poly 1 s - Real.sin s) (f' := fun s => C_poly 1 s - Real.cos s)
      · simp only [S_poly, Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, Real.sin_zero, sub_zero, le_refl]
      · intro s _; exact (hasDerivAt_S 1 s).sub (Real.hasDerivAt_sin s)
      · intro s hs; exact sub_nonneg.mpr (h1 s hs)
      · exact ht
    have h3 : ∀ t ≥ 0, C_poly 2 t ≤ Real.cos t := by
      intro t ht; rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => Real.cos s - C_poly 2 s) (f' := fun s => S_poly 1 s - Real.sin s)
      · simp only [C_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num [Nat.factorial]
      · intro s _; exact (Real.hasDerivAt_cos s).sub (hasDerivAt_C 1 s) |>.congr_deriv (by ring)
      · intro s hs; exact sub_nonneg.mpr (h2 s hs)
      · exact ht
    have h4 : ∀ t ≥ 0, S_poly 2 t ≤ Real.sin t := by
      intro t ht; rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => Real.sin s - S_poly 2 s) (f' := fun s => Real.cos s - C_poly 2 s)
      · simp only [S_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num [Nat.factorial]
      · intro s _; exact (Real.hasDerivAt_sin s).sub (hasDerivAt_S 2 s)
      · intro s hs; exact sub_nonneg.mpr (h3 s hs)
      · exact ht
    exact ⟨h1, h2, h3, h4⟩
  | succ m ih =>
    have hC0 : ∀ n ≥ 1, C_poly n 0 = 1 := by
      intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [C_poly, Finset.sum_range_succ']
      rw [mul_zero, pow_zero, one_mul, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have hz : ∑ i ∈ Finset.range k, (-1 : ℝ) ^ (i + 1) * (0 : ℝ) ^ (2 * (i + 1)) / (Nat.factorial (2 * (i + 1)) : ℝ) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega), mul_zero, zero_div]
      rw [hz, zero_add]
    have hS0 : ∀ n, S_poly n 0 = 0 := fun n => by
      simp only [S_poly]; exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega), mul_zero, zero_div]
    have h1 : ∀ t ≥ 0, Real.cos t ≤ C_poly (2 * (m + 1) + 1) t := by
      intro t ht; rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => C_poly (2 * (m + 1) + 1) s - Real.cos s) (f' := fun s => Real.sin s - S_poly (2 * m + 2) s)
      · rw [hC0 _ (by omega), Real.cos_zero, sub_self]
      · intro s _; rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega]; exact (hasDerivAt_C (2 * m + 2) s).sub (Real.hasDerivAt_cos s) |>.congr_deriv (by ring)
      · intro s hs; exact sub_nonneg.mpr (ih.2.2.2 s hs)
      · exact ht
    have h2 : ∀ t ≥ 0, Real.sin t ≤ S_poly (2 * (m + 1) + 1) t := by
      intro t ht; rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => S_poly (2 * (m + 1) + 1) s - Real.sin s) (f' := fun s => C_poly (2 * (m + 1) + 1) s - Real.cos s)
      · rw [hS0 _, Real.sin_zero, sub_self]
      · intro s _; exact (hasDerivAt_S _ s).sub (Real.hasDerivAt_sin s)
      · intro s hs; exact sub_nonneg.mpr (h1 s hs)
      · exact ht
    have h3 : ∀ t ≥ 0, C_poly (2 * (m + 1) + 2) t ≤ Real.cos t := by
      intro t ht; rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => Real.cos s - C_poly (2 * (m + 1) + 2) s) (f' := fun s => S_poly (2 * (m + 1) + 1) s - Real.sin s)
      · rw [hC0 _ (by omega), Real.cos_zero, sub_self]
      · intro s _; rw [show 2 * (m + 1) + 2 = (2 * (m + 1) + 1) + 1 by omega]; exact (Real.hasDerivAt_cos s).sub (hasDerivAt_C (2 * (m + 1) + 1) s) |>.congr_deriv (by ring)
      · intro s hs; exact sub_nonneg.mpr (h2 s hs)
      · exact ht
    have h4 : ∀ t ≥ 0, S_poly (2 * (m + 1) + 2) t ≤ Real.sin t := by
      intro t ht; rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => Real.sin s - S_poly (2 * (m + 1) + 2) s) (f' := fun s => Real.cos s - C_poly (2 * (m + 1) + 2) s)
      · rw [hS0 _, Real.sin_zero, sub_self]
      · intro s _; exact (Real.hasDerivAt_sin s).sub (hasDerivAt_S _ s)
      · intro s hs; exact sub_nonneg.mpr (h3 s hs)
      · exact ht
    exact ⟨h1, h2, h3, h4⟩

lemma cos_ge_C8 {t : ℝ} (ht : 0 ≤ t) : C_poly 8 t ≤ Real.cos t := (taylor_trig_bounds 3).2.2.1 t ht
lemma cos_le_C9 {t : ℝ} (ht : 0 ≤ t) : Real.cos t ≤ C_poly 9 t := (taylor_trig_bounds 4).1 t ht
lemma sin_ge_S6 {t : ℝ} (ht : 0 ≤ t) : S_poly 6 t ≤ Real.sin t := (taylor_trig_bounds 2).2.2.2 t ht
lemma sin_le_S7 {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ S_poly 7 t := (taylor_trig_bounds 3).2.1 t ht

lemma C8_eq (t : ℝ) :
    C_poly 8 t = (1 + t ^ 4 / 24 + t ^ 8 / 40320 + t ^ 12 / 479001600) -
      (t ^ 2 / 2 + t ^ 6 / 720 + t ^ 10 / 3628800 + t ^ 14 / 87178291200) := by
  simp only [C_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]; ring

lemma C9_eq (t : ℝ) :
    C_poly 9 t = (1 + t ^ 4 / 24 + t ^ 8 / 40320 + t ^ 12 / 479001600 + t ^ 16 / 20922789888000) -
      (t ^ 2 / 2 + t ^ 6 / 720 + t ^ 10 / 3628800 + t ^ 14 / 87178291200) := by
  simp only [C_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]; ring

lemma S6_eq (t : ℝ) :
    S_poly 6 t = (t + t ^ 5 / 120 + t ^ 9 / 362880) - (t ^ 3 / 6 + t ^ 7 / 5040 + t ^ 11 / 39916800) := by
  simp only [S_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]; ring

lemma S7_eq (t : ℝ) :
    S_poly 7 t = (t + t ^ 5 / 120 + t ^ 9 / 362880 + t ^ 13 / 6227020800) -
      (t ^ 3 / 6 + t ^ 7 / 5040 + t ^ 11 / 39916800) := by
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

end Sphere.Work.M439
