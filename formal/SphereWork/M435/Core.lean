import SphereTasks.Part4
import SphereTasks.Common
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

namespace Sphere.Work.M435

open Sphere Sphere.Tasks

def S_nat : ℕ := 35184372088832
def S_val : ℤ := 35184372088832
def D_nat : ℕ := 4294967296
def D_val : ℤ := 4294967296
def U0_den : ℕ := 1048576
def AM_den : ℕ := 65536

lemma S_posN : 0 < S_nat := by decide
lemma S_posR : (0 : ℝ) < S_nat := by unfold S_nat; norm_num
lemma D_posN : 0 < D_nat := by decide
lemma D_posR : (0 : ℝ) < D_nat := by unfold D_nat; norm_num
lemma U0_posN : 0 < U0_den := by decide
lemma U0_posR : (0 : ℝ) < U0_den := by unfold U0_den; norm_num
lemma AM_posN : 0 < AM_den := by decide
lemma AM_posR : (0 : ℝ) < AM_den := by unfold AM_den; norm_num
lemma D_posZ : (0 : ℤ) < D_val := by decide
lemma S_posZ : (0 : ℤ) < S_val := by decide
lemma S_val_eq : (S_val : ℝ) = (S_nat : ℝ) := by unfold S_val S_nat; norm_num
lemma D_val_eq : (D_val : ℝ) = (D_nat : ℝ) := by unfold D_val D_nat; norm_num

abbrev NIV := ℕ × ℕ
abbrev IV := ℤ × ℤ

def InNIV (a : NIV) (x : ℝ) : Prop := (a.1 : ℝ) ≤ S_nat * x ∧ S_nat * x ≤ (a.2 : ℝ)
def InIV (a : IV) (x : ℝ) : Prop := (a.1 : ℝ) ≤ S_nat * x ∧ S_nat * x ≤ (a.2 : ℝ)

def toIV (a : NIV) : IV := ((a.1 : ℤ), (a.2 : ℤ))

lemma toIV_inIV {a : NIV} {x : ℝ} (h : InNIV a x) : InIV (toIV a) x := by
  exact ⟨by simpa [toIV] using h.1, by simpa [toIV] using h.2⟩

lemma inIV_eq {a : IV} {x y : ℝ} (h : InIV a x) (heq : x = y) : InIV a y := heq ▸ h
lemma inNIV_eq {a : NIV} {x y : ℝ} (h : InNIV a x) (heq : x = y) : InNIV a y := heq ▸ h

def ndn (a b : ℕ) : ℕ := a / b
def nup (a b : ℕ) : ℕ := (b - 1 + a) / b
def nRat (a b : ℕ) : NIV := (ndn (a * S_nat) b, nup (a * S_nat) b)
def nDiv (a : NIV) (d : ℕ) : NIV := (ndn a.1 d, nup a.2 d)
def nMul (a b : NIV) : NIV := (ndn (a.1 * b.1) S_nat, nup (a.2 * b.2) S_nat)
def nSubClamped (a b : NIV) : NIV := (a.1 - b.2, a.2 - b.1)
def nRoot (a : NIV) : NIV :=
  let r := Nat.sqrt (a.1 * S_nat)
  let s := Nat.sqrt (a.2 * S_nat)
  (r, if s * s = a.2 * S_nat then s else s + 1)

lemma ndn_mul_le (a b : ℕ) : ndn a b * b ≤ a := by
  unfold ndn; exact Nat.div_mul_le_self a b

lemma le_nup_mul (a b : ℕ) (hb : 0 < b) : a ≤ nup a b * b := by
  unfold nup
  have hdiv := Nat.div_add_mod (b - 1 + a) b
  have hmod := Nat.mod_lt (b - 1 + a) hb
  rw [Nat.mul_comm] at hdiv
  omega

lemma inNIV_nRat (a b : ℕ) (hb : 0 < b) : InNIV (nRat a b) ((a : ℝ) / b) := by
  have h1 : (ndn (a * S_nat) b : ℝ) * b ≤ (a : ℝ) * S_nat := by
    exact_mod_cast ndn_mul_le (a * S_nat) b
  have h2 : (a : ℝ) * S_nat ≤ (nup (a * S_nat) b : ℝ) * b := by
    exact_mod_cast le_nup_mul (a * S_nat) b hb
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  unfold InNIV nRat
  constructor
  · exact le_of_mul_le_mul_right (by calc (ndn (a * S_nat) b : ℝ) * b ≤ a * S_nat := h1
      _ = (S_nat * (a / b)) * b := by field_simp [hbR.ne']) hbR
  · exact le_of_mul_le_mul_right (by calc (S_nat * ((a : ℝ) / b)) * b = a * S_nat := by field_simp [hbR.ne']
      _ ≤ nup (a * S_nat) b * b := h2) hbR

lemma inNIV_box {lo hi : ℕ} {z : ℝ} (hlo : (lo : ℝ) ≤ D_nat * z) (hhi : (D_nat : ℝ) * z ≤ hi) :
    InNIV (ndn (lo * S_nat) D_nat, nup (hi * S_nat) D_nat) z := by
  have h1 : (ndn (lo * S_nat) D_nat : ℝ) * D_nat ≤ (lo : ℝ) * S_nat := by
    exact_mod_cast ndn_mul_le (lo * S_nat) D_nat
  have h2 : (hi : ℝ) * S_nat ≤ (nup (hi * S_nat) D_nat : ℝ) * D_nat := by
    exact_mod_cast le_nup_mul (hi * S_nat) D_nat D_posN
  constructor <;> nlinarith only [h1, h2, hlo, hhi, D_posR, S_posR]

lemma inNIV_box_den {den : ℕ} (hden : 0 < den) {n : ℕ} :
    InNIV (ndn (n * S_nat) den, nup (n * S_nat) den) ((n : ℝ) / den) := by
  simpa [nRat] using inNIV_nRat n den hden

lemma inNIV_nDiv {a : NIV} {x : ℝ} {d : ℕ} (hd : 0 < d) (ha : InNIV a x) :
    InNIV (nDiv a d) (x / d) := by
  have h1 : (ndn a.1 d : ℝ) * d ≤ a.1 := by exact_mod_cast ndn_mul_le a.1 d
  have h2 : (a.2 : ℝ) ≤ nup a.2 d * d := by exact_mod_cast le_nup_mul a.2 d hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold InNIV nDiv
  constructor
  · exact le_of_mul_le_mul_right (by
      calc (ndn a.1 d : ℝ) * d ≤ a.1 := h1
      _ ≤ S_nat * x := ha.1
      _ = S_nat * (x / d) * d := by field_simp [hdR.ne']) hdR
  · exact le_of_mul_le_mul_right (by
      calc S_nat * (x / d) * d = S_nat * x := by field_simp [hdR.ne']
      _ ≤ a.2 := ha.2
      _ ≤ nup a.2 d * d := h2) hdR

lemma inNIV_nMul {a b : NIV} {x y : ℝ} (ha : InNIV a x) (hb : InNIV b y) :
    InNIV (nMul a b) (x * y) := by
  have hx0 : 0 ≤ (S_nat : ℝ) * x := le_trans (by exact_mod_cast Nat.zero_le a.1) ha.1
  have hy0 : 0 ≤ (S_nat : ℝ) * y := le_trans (by exact_mod_cast Nat.zero_le b.1) hb.1
  have h1 : (ndn (a.1 * b.1) S_nat : ℝ) * S_nat ≤ a.1 * b.1 := by
    exact_mod_cast ndn_mul_le (a.1 * b.1) S_nat
  have h2 : (a.2 : ℝ) * b.2 ≤ nup (a.2 * b.2) S_nat * S_nat := by
    exact_mod_cast le_nup_mul (a.2 * b.2) S_nat S_posN
  have hmul1 : (a.1 : ℝ) * b.1 ≤ (S_nat * x) * (S_nat * y) :=
    mul_le_mul ha.1 hb.1 (by exact_mod_cast Nat.zero_le b.1) hx0
  have hmul2 : (S_nat * x) * (S_nat * y) ≤ (a.2 : ℝ) * b.2 :=
    mul_le_mul ha.2 hb.2 hy0 (le_trans hx0 ha.2)
  unfold InNIV nMul
  constructor <;> nlinarith only [h1, h2, hmul1, hmul2, S_posR]

lemma inNIV_nSub {a b : NIV} {x y : ℝ} (hyx : y ≤ x) (ha : InNIV a x) (hb : InNIV b y) :
    InNIV (nSubClamped a b) (x - y) := by
  unfold InNIV nSubClamped
  constructor
  · by_cases hle : b.2 ≤ a.1
    · rw [Nat.cast_sub hle]; linarith only [ha.1, hb.2]
    · have hz : a.1 - b.2 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
      rw [hz]; simp; exact mul_nonneg S_posR.le (sub_nonneg.mpr hyx)
  · by_cases hle : b.1 ≤ a.2
    · rw [Nat.cast_sub hle]; linarith only [ha.2, hb.1]
    · have hz : a.2 - b.1 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
      have ha_lt : (a.2 : ℝ) < b.1 := by exact_mod_cast lt_of_not_ge hle
      linarith only [ha.2, hb.1, ha_lt, S_posR]

lemma inNIV_nRoot {a : NIV} {x : ℝ} (hx : 0 ≤ x) (ha : InNIV a x) :
    InNIV (nRoot a) (Real.sqrt x) := by
  have hS0 : 0 ≤ (S_nat : ℝ) := S_posR.le
  have hr_sq : (Nat.sqrt (a.1 * S_nat) : ℝ) ^ 2 ≤ a.1 * S_nat := by
    have hnat : Nat.sqrt (a.1 * S_nat) * Nat.sqrt (a.1 * S_nat) ≤ a.1 * S_nat := Nat.sqrt_le (a.1 * S_nat)
    have hreal : (Nat.sqrt (a.1 * S_nat) : ℝ) * Nat.sqrt (a.1 * S_nat) ≤ a.1 * S_nat := by exact_mod_cast hnat
    linarith [sq (Nat.sqrt (a.1 * S_nat) : ℝ)]
  have h1 : (Nat.sqrt (a.1 * S_nat) : ℝ) ^ 2 ≤ (S_nat * Real.sqrt x) ^ 2 := by
    calc (Nat.sqrt (a.1 * S_nat) : ℝ) ^ 2 ≤ a.1 * S_nat := hr_sq
    _ ≤ (S_nat * x) * S_nat := mul_le_mul_of_nonneg_right ha.1 hS0
    _ = (S_nat * Real.sqrt x) ^ 2 := by rw [mul_pow, Real.sq_sqrt hx]; ring
  have h1_le : (Nat.sqrt (a.1 * S_nat) : ℝ) ≤ S_nat * Real.sqrt x :=
    le_of_sq_le_sq h1 (mul_nonneg hS0 (Real.sqrt_nonneg x))
  let s := Nat.sqrt (a.2 * S_nat)
  have hs_upN : a.2 * S_nat ≤ (if s * s = a.2 * S_nat then s else s + 1) ^ 2 := by
    split_ifs with heq
    · rw [sq, heq]
    · have hlt := Nat.lt_succ_sqrt (a.2 * S_nat)
      exact Nat.le_of_lt (by simpa [sq] using hlt)
  have hs_up : (a.2 : ℝ) * S_nat ≤ ((if s * s = a.2 * S_nat then s else s + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hs_upN
  have h2 : (S_nat * Real.sqrt x) ^ 2 ≤ ((if s * s = a.2 * S_nat then s else s + 1 : ℕ) : ℝ) ^ 2 := by
    calc (S_nat * Real.sqrt x) ^ 2 = (S_nat * x) * S_nat := by rw [mul_pow, Real.sq_sqrt hx]; ring
    _ ≤ (a.2 : ℝ) * S_nat := mul_le_mul_of_nonneg_right ha.2 hS0
    _ ≤ _ := hs_up
  have h2_le : S_nat * Real.sqrt x ≤ (if s * s = a.2 * S_nat then s else s + 1 : ℕ) :=
    le_of_sq_le_sq h2 (by positivity)
  exact ⟨h1_le, h2_le⟩

def idivDn (a b : ℤ) : ℤ := a / b
def idivUp (a b : ℤ) : ℤ := -((-a) / b)
def ivRat (p : ℤ) (q : ℕ) : IV := (idivDn (p * S_val) (q : ℤ), idivUp (p * S_val) (q : ℤ))
def ivAdd (a b : IV) : IV := (a.1 + b.1, a.2 + b.2)
def ivSub (a b : IV) : IV := (a.1 - b.2, a.2 - b.1)
def ivNeg (a : IV) : IV := (-a.2, -a.1)
def ivScale (a : IV) (k : ℤ) : IV :=
  if 0 ≤ k then (k * a.1, k * a.2) else (k * a.2, k * a.1)
def ivDivPosInt (a : IV) (k : ℤ) : IV := (idivDn a.1 k, idivUp a.2 k)
def ivMul (a b : IV) : IV :=
  let p1 := a.1 * b.1; let p2 := a.1 * b.2; let p3 := a.2 * b.1; let p4 := a.2 * b.2
  (idivDn (min (min p1 p2) (min p3 p4)) S_val, idivUp (max (max p1 p2) (max p3 p4)) S_val)
def ivSq (a : IV) : IV :=
  if 0 ≤ a.1 then (idivDn (a.1 * a.1) S_val, idivUp (a.2 * a.2) S_val)
  else if a.2 ≤ 0 then (idivDn (a.2 * a.2) S_val, idivUp (a.1 * a.1) S_val)
  else
    let m := max (-a.1) a.2
    (0, idivUp (m * m) S_val)

lemma idivDn_mul_le (a b : ℤ) (hb : 0 < b) : idivDn a b * b ≤ a := by
  unfold idivDn; exact Int.ediv_mul_le a hb.ne'

lemma le_idivUp_mul (a b : ℤ) (hb : 0 < b) : a ≤ idivUp a b * b := by
  unfold idivUp
  have h := Int.ediv_mul_le (-a) hb.ne'
  have h2 := Int.neg_le_neg h
  simpa [neg_mul] using h2

lemma inIV_ivRat {p : ℤ} {q : ℕ} (hq : 0 < q) : InIV (ivRat p q) ((p : ℝ) / q) := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (idivDn (p * S_val) q : ℝ) * q ≤ (p : ℝ) * S_nat := by
    rw [← S_val_eq]; exact_mod_cast idivDn_mul_le (p * S_val) q hqZ
  have h2 : (p : ℝ) * S_nat ≤ (idivUp (p * S_val) q : ℝ) * q := by
    rw [← S_val_eq]; exact_mod_cast le_idivUp_mul (p * S_val) q hqZ
  unfold InIV ivRat
  constructor
  · exact le_of_mul_le_mul_right (by calc (idivDn (p * S_val) q : ℝ) * q ≤ p * S_nat := h1
      _ = S_nat * (p / q) * q := by field_simp [hqR.ne']) hqR
  · exact le_of_mul_le_mul_right (by calc S_nat * ((p : ℝ) / q) * q = p * S_nat := by field_simp [hqR.ne']
      _ ≤ idivUp (p * S_val) q * q := h2) hqR

lemma inIV_ivAdd {a b : IV} {x y : ℝ} (ha : InIV a x) (hb : InIV b y) :
    InIV (ivAdd a b) (x + y) := by
  unfold InIV ivAdd; push_cast; constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

lemma inIV_ivSub {a b : IV} {x y : ℝ} (ha : InIV a x) (hb : InIV b y) :
    InIV (ivSub a b) (x - y) := by
  unfold InIV ivSub; push_cast; constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

lemma inIV_ivNeg {a : IV} {x : ℝ} (ha : InIV a x) : InIV (ivNeg a) (-x) := by
  unfold InIV ivNeg; push_cast; constructor <;> linarith only [ha.1, ha.2]

lemma inIV_ivScale {a : IV} {x : ℝ} (k : ℤ) (ha : InIV a x) :
    InIV (ivScale a k) ((k : ℝ) * x) := by
  unfold InIV ivScale
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; constructor <;> nlinarith only [ha.1, ha.2, hkR]
  · have hkR : (k : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hk
    push_cast; constructor <;> nlinarith only [ha.1, ha.2, hkR]

lemma inIV_ivDivPosInt {a : IV} {x : ℝ} {k : ℤ} (hk : 0 < k) (ha : InIV a x) :
    InIV (ivDivPosInt a k) (x / (k : ℝ)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (idivDn a.1 k : ℝ) * k ≤ a.1 := by exact_mod_cast idivDn_mul_le a.1 k hk
  have h2 : (a.2 : ℝ) ≤ idivUp a.2 k * k := by exact_mod_cast le_idivUp_mul a.2 k hk
  unfold InIV ivDivPosInt
  constructor
  · exact le_of_mul_le_mul_right (by
      calc (idivDn a.1 k : ℝ) * k ≤ a.1 := h1
      _ ≤ S_nat * x := ha.1
      _ = S_nat * (x / k) * k := by field_simp [hkR.ne']) hkR
  · exact le_of_mul_le_mul_right (by
      calc S_nat * (x / k) * k = S_nat * x := by field_simp [hkR.ne']
      _ ≤ a.2 := ha.2
      _ ≤ idivUp a.2 k * k := h2) hkR

private lemma mul_between {c y y1 y2 : ℝ} (hy : y1 ≤ y ∧ y ≤ y2) :
    min (c * y1) (c * y2) ≤ c * y ∧ c * y ≤ max (c * y1) (c * y2) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 hc),
           (mul_le_mul_of_nonneg_left hy.2 hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 hc),
           (mul_le_mul_of_nonpos_left hy.1 hc).trans (le_max_left _ _)⟩

lemma inIV_ivMul {a b : IV} {x y : ℝ} (ha : InIV a x) (hb : InIV b y) :
    InIV (ivMul a b) (x * y) := by
  set u := (S_nat : ℝ) * x; set v := (S_nat : ℝ) * y
  have hu : (a.1 : ℝ) ≤ u ∧ u ≤ a.2 := ha
  have hv : (b.1 : ℝ) ≤ v ∧ v ≤ b.2 := hb
  have h1 := mul_between (c := u) hv
  have h2 := mul_between (c := b.1) hu
  have h3 := mul_between (c := b.2) hu
  have hmin : ((min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) : ℤ) : ℝ) ≤ u * v := by
    push_cast
    have hb1 : min (a.1 * b.1 : ℝ) (a.2 * b.1) ≤ u * b.1 := by simpa [mul_comm] using h2.1
    have hb2 : min (a.1 * b.2 : ℝ) (a.2 * b.2) ≤ u * b.2 := by simpa [mul_comm] using h3.1
    have hL : min (min (a.1 * b.1 : ℝ) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) ≤ min (u * b.1) (u * b.2) := by
      rw [le_min_iff]; constructor
      · exact (min_le_min (min_le_left _ _) (min_le_left _ _)).trans hb1
      · exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans hb2
    exact hL.trans h1.1
  have hmax : u * v ≤ ((max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)) : ℤ) : ℝ) := by
    push_cast
    have hb1 : u * b.1 ≤ max (a.1 * b.1 : ℝ) (a.2 * b.1) := by simpa [mul_comm] using h2.2
    have hb2 : u * b.2 ≤ max (a.1 * b.2 : ℝ) (a.2 * b.2) := by simpa [mul_comm] using h3.2
    have hR : max (u * b.1) (u * b.2) ≤ max (max (a.1 * b.1 : ℝ) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)) := by
      rw [max_le_iff]; constructor
      · exact hb1.trans (max_le_max (le_max_left _ _) (le_max_left _ _))
      · exact hb2.trans (max_le_max (le_max_right _ _) (le_max_right _ _))
    exact h1.2.trans hR
  have hdn : (idivDn (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))) S_val : ℝ) * S_nat ≤ u * v := by
    have h : (idivDn (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))) S_val : ℝ) * S_nat ≤
        ((min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) : ℤ) : ℝ) := by
      rw [← S_val_eq]; exact_mod_cast idivDn_mul_le _ S_val S_posZ
    exact h.trans hmin
  have hup : u * v ≤ (idivUp (max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))) S_val : ℝ) * S_nat := by
    have h : ((max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)) : ℤ) : ℝ) ≤
        (idivUp (max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))) S_val : ℝ) * S_nat := by
      rw [← S_val_eq]; exact_mod_cast le_idivUp_mul _ S_val S_posZ
    exact hmax.trans h
  unfold InIV ivMul
  constructor
  · exact le_of_mul_le_mul_right (by nlinarith only [hdn]) S_posR
  · exact le_of_mul_le_mul_right (by nlinarith only [hup]) S_posR

lemma inIV_ivSq {a : IV} {x : ℝ} (ha : InIV a x) : InIV (ivSq a) (x ^ 2) := by
  set u := (S_nat : ℝ) * x
  have hu : (a.1 : ℝ) ≤ u ∧ u ≤ a.2 := ha
  unfold InIV ivSq
  split_ifs with h1 h2
  · have h1R : (0 : ℝ) ≤ a.1 := by exact_mod_cast h1
    have hdn : (idivDn (a.1 * a.1) S_val : ℝ) * S_nat ≤ u * u := by
      have h : (idivDn (a.1 * a.1) S_val : ℝ) * S_nat ≤ (a.1 : ℝ) * a.1 := by
        rw [← S_val_eq]; exact_mod_cast idivDn_mul_le (a.1 * a.1) S_val S_posZ
      nlinarith only [h, hu.1, hu.2, h1R]
    have hup : u * u ≤ (idivUp (a.2 * a.2) S_val : ℝ) * S_nat := by
      have h : (a.2 : ℝ) * a.2 ≤ (idivUp (a.2 * a.2) S_val : ℝ) * S_nat := by
        rw [← S_val_eq]; exact_mod_cast le_idivUp_mul (a.2 * a.2) S_val S_posZ
      nlinarith only [h, hu.1, hu.2, h1R]
    constructor
    · exact le_of_mul_le_mul_right (by calc _ ≤ u * u := hdn
        _ = (S_nat * x ^ 2) * S_nat := by simp only [u]; ring) S_posR
    · exact le_of_mul_le_mul_right (by calc (S_nat * x ^ 2) * S_nat = u * u := by simp only [u]; ring
        _ ≤ _ := hup) S_posR
  · have h2R : (a.2 : ℝ) ≤ 0 := by exact_mod_cast h2
    have hdn : (idivDn (a.2 * a.2) S_val : ℝ) * S_nat ≤ u * u := by
      have h : (idivDn (a.2 * a.2) S_val : ℝ) * S_nat ≤ (a.2 : ℝ) * a.2 := by
        rw [← S_val_eq]; exact_mod_cast idivDn_mul_le (a.2 * a.2) S_val S_posZ
      nlinarith only [h, hu.1, hu.2, h2R]
    have hup : u * u ≤ (idivUp (a.1 * a.1) S_val : ℝ) * S_nat := by
      have h : (a.1 : ℝ) * a.1 ≤ (idivUp (a.1 * a.1) S_val : ℝ) * S_nat := by
        rw [← S_val_eq]; exact_mod_cast le_idivUp_mul (a.1 * a.1) S_val S_posZ
      nlinarith only [h, hu.1, hu.2, h2R]
    constructor
    · exact le_of_mul_le_mul_right (by calc _ ≤ u * u := hdn
        _ = (S_nat * x ^ 2) * S_nat := by simp only [u]; ring) S_posR
    · exact le_of_mul_le_mul_right (by calc (S_nat * x ^ 2) * S_nat = u * u := by simp only [u]; ring
        _ ≤ _ := hup) S_posR
  · set m := max (-a.1) a.2
    have hm1 : -(m : ℝ) ≤ u := by
      have : -(m : ℤ) ≤ a.1 := by omega
      have : -(m : ℝ) ≤ a.1 := by exact_mod_cast this
      linarith only [this, hu.1]
    have hm2 : u ≤ (m : ℝ) := by
      have : a.2 ≤ m := le_max_right _ _
      exact hu.2.trans (by exact_mod_cast this)
    have hup : u * u ≤ (idivUp (m * m) S_val : ℝ) * S_nat := by
      have h : (m : ℝ) * m ≤ (idivUp (m * m) S_val : ℝ) * S_nat := by
        rw [← S_val_eq]; exact_mod_cast le_idivUp_mul (m * m) S_val S_posZ
      nlinarith only [h, hm1, hm2]
    constructor
    · simp; exact mul_nonneg S_posR.le (sq_nonneg x)
    · exact le_of_mul_le_mul_right (by calc (S_nat * x ^ 2) * S_nat = u * u := by simp only [u]; ring
        _ ≤ _ := hup) S_posR

def evalHIV (cs : List IV) (u : IV) : IV :=
  cs.foldl (fun acc c => ivAdd (ivMul acc u) c) (0, 0)

def evalHR (cs : List ℝ) (u : ℝ) : ℝ :=
  cs.foldl (fun acc c => acc * u + c) 0

private lemma evalHIV_foldl : ∀ (cs_iv : List IV) (cs : List ℝ) {u_iv acc_iv : IV} {u acc : ℝ},
    List.Forall₂ InIV cs_iv cs → InIV u_iv u → InIV acc_iv acc →
    InIV (cs_iv.foldl (fun s c => ivAdd (ivMul s u_iv) c) acc_iv)
         (cs.foldl (fun s c => s * u + c) acc)
  | [], [], _, _, _, _, .nil, _, hacc => hacc
  | _ :: cs_iv, _ :: cs, _u_iv, _acc_iv, _u, _acc, .cons hc hrest, hu, hacc =>
    evalHIV_foldl cs_iv cs hrest hu (inIV_ivAdd (inIV_ivMul hacc hu) hc)

lemma evalHIV_inIV {cs_iv : List IV} {cs : List ℝ} {u_iv : IV} {u : ℝ}
    (hcs : List.Forall₂ InIV cs_iv cs) (hu : InIV u_iv u) :
    InIV (evalHIV cs_iv u_iv) (evalHR cs u) :=
  evalHIV_foldl cs_iv cs hcs hu ⟨by simp, by simp⟩

def evalAscIV (cs : List IV) (u : IV) : IV :=
  cs.foldr (fun c acc => ivAdd c (ivMul u acc)) (0, 0)

def evalAscR (cs : List ℝ) (u : ℝ) : ℝ :=
  cs.foldr (fun c acc => c + u * acc) 0

lemma evalAscIV_inIV : ∀ (cs_iv : List IV) (cs : List ℝ) {u_iv : IV} {u : ℝ},
    List.Forall₂ InIV cs_iv cs → InIV u_iv u →
    InIV (evalAscIV cs_iv u_iv) (evalAscR cs u)
  | [], [], _, _, .nil, _ => ⟨by simp [evalAscIV, evalAscR], by simp [evalAscIV, evalAscR]⟩
  | _ :: cs_iv, _ :: cs, u_iv, u, .cons hc hrest, hu => by
    simp only [evalAscIV, evalAscR, List.foldr_cons] at *
    exact inIV_ivAdd hc (inIV_ivMul hu (evalAscIV_inIV cs_iv cs hrest hu))

def evalPowR (i : ℕ) : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => (c : ℝ) * t ^ i + evalPowR (i + 1) cs t

lemma evalPowR_eq_evalAscR : ∀ (i : ℕ) (cs : List ℚ) (t : ℝ),
    evalPowR i cs t = t ^ i * evalAscR (cs.map fun q : ℚ => (q : ℝ)) t
  | _, [], _ => by simp [evalPowR, evalAscR]
  | i, c :: cs, t => by
    simp only [evalPowR, List.map_cons, evalAscR, List.foldr_cons]
    have ih := evalPowR_eq_evalAscR (i + 1) cs t
    rw [ih, pow_succ]
    change (c : ℝ) * t ^ i + t ^ i * t * evalAscR (cs.map fun q : ℚ => (q : ℝ)) t =
      t ^ i * ((c : ℝ) + t * evalAscR (cs.map fun q : ℚ => (q : ℝ)) t)
    ring

def derivCoeffs (i : ℕ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => ((i : ℚ) * c) :: derivCoeffs (i + 1) cs

def evalPowDerivR (i : ℕ) : List ℚ → ℝ → ℝ
  | [] => fun _ => 0
  | c :: cs => fun t => (c : ℝ) * (i : ℝ) * t ^ (i - 1) + evalPowDerivR (i + 1) cs t

lemma evalPowDerivR_eq_succ : ∀ (i : ℕ) (cs : List ℚ) (t : ℝ),
    evalPowDerivR (i + 1) cs t = evalPowR i (derivCoeffs (i + 1) cs) t
  | _, [], _ => rfl
  | i, c :: cs, t => by
    simp only [evalPowDerivR, derivCoeffs, evalPowR, Rat.cast_mul, Rat.cast_natCast, Nat.add_sub_cancel]
    rw [evalPowDerivR_eq_succ (i + 1) cs t]
    ring_nf

lemma evalPowDerivR_zero (cs : List ℚ) (t : ℝ) :
    evalPowDerivR 0 cs t =
      match cs with
      | [] => 0
      | _ :: cs' => evalAscR (List.map (fun q : ℚ => (q : ℝ)) (derivCoeffs 1 cs')) t := by
  cases cs with
  | nil => rfl
  | cons c cs' =>
    simp only [evalPowDerivR, CharP.cast_eq_zero, mul_zero, zero_mul, zero_add]
    rw [evalPowDerivR_eq_succ 0 cs' t, evalPowR_eq_evalAscR 0]
    simp

def mkIVList (r : List (ℤ × ℕ)) : List IV := r.map fun pq => ivRat pq.1 pq.2
def ratsAllPos (r : List (ℤ × ℕ)) : Bool := r.all fun pq => decide (0 < pq.2)

lemma inIV_mkIVList : ∀ (r : List (ℤ × ℕ)), ratsAllPos r = true →
    List.Forall₂ InIV (mkIVList r) (r.map fun pq => (pq.1 : ℝ) / pq.2)
  | [], _ => .nil
  | pq :: r, h => by
    simp only [ratsAllPos, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons (inIV_ivRat h.1) (inIV_mkIVList r h.2)

lemma inIV_mkIVList_rat (qs : List ℚ) :
    List.Forall₂ InIV (qs.map fun q => ivRat q.num q.den) (qs.map fun q : ℚ => (q : ℝ)) := by
  induction qs with
  | nil => exact .nil
  | cons q qs ih =>
    refine .cons (inIV_eq (inIV_ivRat (Nat.pos_of_ne_zero q.den_nz)) ?_) ih
    simp only [Rat.cast_def]

private lemma xyz_apply_0 (a b c : ℝ) : xyz a b c 0 = a := rfl
private lemma xyz_apply_1 (a b c : ℝ) : xyz a b c 1 = b := rfl
private lemma xyz_apply_2 (a b c : ℝ) : xyz a b c 2 = c := rfl

lemma inner_polar (a b θ φ : ℝ) :
    inner ℝ (polar a θ) (polar b φ) =
      √(1 - a ^ 2) * √(1 - b ^ 2) * Real.cos (θ - φ) + a * b := by
  unfold polar
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, xyz_apply_0, xyz_apply_1, xyz_apply_2]
  rw [Real.cos_sub]
  ring

lemma deriv_scaled_pow (s : ℝ) (n : ℕ) (t : ℝ) :
    deriv (fun x => (s * (1 + x)) ^ n) t =
      (n : ℝ) * s * (s * (1 + t)) ^ (n - 1) := by
  have hi : HasDerivAt (fun x => s * (1 + x)) s t := by
    simpa [one_mul, mul_one] using (((hasDerivAt_id t).const_add 1).const_mul s)
  have hp := hi.pow n
  rw [show (fun x => (s * (1 + x)) ^ n) = (fun x => s * (1 + x)) ^ n from rfl, hp.deriv]
  ring

theorem qEight_energy_eq (f : ℝ → ℝ) :
    Energy (dot f) qEight = squareEnergy f (1 / 3) := by
  unfold Energy dot squareEnergy qEight antiprism
  simp only [Finset.sum_filter, Fin.sum_univ_eight]
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  simp only [inner_polar]
  have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiv2 : (2 / 3 : ℝ) / √2 = √2 / 3 := by
    rw [div_eq_iff (by positivity)]
    calc (2 / 3 : ℝ) = (√2 : ℝ) ^ 2 / 3 := by rw [hsqrt2]
    _ = √2 / 3 * √2 := by ring
  have hc0 : Real.cos 0 = 1 := Real.cos_zero
  have hs0 : Real.sin 0 = 0 := Real.sin_zero
  have hc12 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hs12 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hc22 : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  have hs22 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  have hc32 : Real.cos (3 * (Real.pi / 2)) = 0 := by
    rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, Real.cos_add,
      Real.cos_pi, Real.cos_pi_div_two, Real.sin_pi, Real.sin_pi_div_two]; ring
  have hs32 : Real.sin (3 * (Real.pi / 2)) = -1 := by
    rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, Real.sin_add,
      Real.cos_pi, Real.cos_pi_div_two, Real.sin_pi, Real.sin_pi_div_two]; ring
  have hc14 : Real.cos (Real.pi / 4) = √2 / 2 := Real.cos_pi_div_four
  have hs14 : Real.sin (Real.pi / 4) = √2 / 2 := Real.sin_pi_div_four
  have hc34 : Real.cos (Real.pi / 2 + Real.pi / 4) = -(√2 / 2) := by
    rw [Real.cos_add, hc12, hs12, hc14, hs14]; ring
  have hs34 : Real.sin (Real.pi / 2 + Real.pi / 4) = √2 / 2 := by
    rw [Real.sin_add, hc12, hs12, hc14, hs14]; ring
  have hc54 : Real.cos (2 * (Real.pi / 2) + Real.pi / 4) = -(√2 / 2) := by
    rw [Real.cos_add, hc22, hs22, hc14, hs14]; ring
  have hs54 : Real.sin (2 * (Real.pi / 2) + Real.pi / 4) = -(√2 / 2) := by
    rw [Real.sin_add, hc22, hs22, hc14, hs14]; ring
  have hc74 : Real.cos (3 * (Real.pi / 2) + Real.pi / 4) = √2 / 2 := by
    rw [Real.cos_add, hc32, hs32, hc14, hs14]; ring
  have hs74 : Real.sin (3 * (Real.pi / 2) + Real.pi / 4) = -(√2 / 2) := by
    rw [Real.sin_add, hc32, hs32, hc14, hs14]; ring
  simp only [Real.cos_sub, hc0, hs0, hc12, hs12, hc22, hs22, hc32, hs32, hc14, hs14,
    hc34, hs34, hc54, hs54, hc74, hs74]
  simp only [← sq, neg_sq]
  norm_num [hdiv2]
  have h23 : (√2 / √3 : ℝ) ^ 2 = 2 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  have h33 : (√3 : ℝ)⁻¹ * (√3)⁻¹ = 1 / 3 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have h22 : (√2 / 2 : ℝ) * (√2 / 2) = 1 / 2 := by
    rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h22s : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [h23, h33, h22, h22s]
  have hp : (2 / 3 : ℝ) * (√2 / 2) + -(1 / 3) = -(1 / 3) + √2 / 3 := by ring
  have hm : -((2 / 3 : ℝ) * (√2 / 2)) + -(1 / 3) = -(1 / 3) - √2 / 3 := by ring
  simp only [hp, hm]
  norm_num
  ring

def mulSqrt2 (a b c d : ℚ) : ℚ × ℚ := (a * c + 2 * b * d, a * d + b * c)

def powSqrt2 (a b : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | k + 1 => mulSqrt2 a b (powSqrt2 a b k).1 (powSqrt2 a b k).2

lemma powSqrt2_spec (a b : ℚ) (k : ℕ) :
    ((a : ℝ) + b * √2) ^ k = (powSqrt2 a b k).1 + (powSqrt2 a b k).2 * √2 ∧
    ((a : ℝ) - b * √2) ^ k = (powSqrt2 a b k).1 - (powSqrt2 a b k).2 * √2 := by
  induction k with
  | zero => simp [powSqrt2]
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [powSqrt2, mulSqrt2, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    constructor
    · rw [pow_succ', h1]
      linear_combination (b : ℝ) * (powSqrt2 a b k).2 * hs
    · rw [pow_succ', h2]
      linear_combination (b : ℝ) * (powSqrt2 a b k).2 * hs

lemma sum_powSqrt2 (a b : ℚ) (k : ℕ) :
    ((a : ℝ) + b * √2) ^ k + ((a : ℝ) - b * √2) ^ k = 2 * ((powSqrt2 a b k).1 : ℝ) := by
  have h := powSqrt2_spec a b k
  linarith [h.1, h.2]

def shiftPow8 (k : ℕ) : ℚ :=
  8 + 4 * (1 / 2 : ℚ) ^ k + 16 * (powSqrt2 (1 / 2) (1 / 4) k).1

def cubicSumQ (c0 c1 c2 c3 : ℚ) : ℚ :=
  8 * (c0 + c1 * (1 / 3) + c2 * (1 / 9) + c3 * (1 / 27)) +
  4 * (c0 - c1 * (1 / 3) + c2 * (1 / 9) - c3 * (1 / 27)) +
  16 * (c0 - c1 * (1 / 3) + c2 * (1 / 3) - c3 * (7 / 27))

def remSum8Q (k : ℕ) (c0 c1 c2 c3 : ℚ) : ℚ := shiftPow8 k - cubicSumQ c0 c1 c2 c3

def lhsM435Q (k : ℕ) (c0 c1 c2 c3 : ℚ) : ℚ := (remSum8Q k c0 c1 c2 c3 + (c0 - c1 + c2 - c3)) / 6

theorem remSum8_eq {k : ℕ} {a b : ℝ} {c0 c1 c2 c3 : ℚ}
    (hc : ∀ t : ℝ, cubicAt (fun x => (3 / 4 * (1 + x)) ^ k) a b t =
      (c0 : ℝ) + (c1 : ℝ) * t + (c2 : ℝ) * t ^ 2 + (c3 : ℝ) * t ^ 3) :
    remSum8 k a b = (remSum8Q k c0 c1 c2 c3 : ℝ) := by
  unfold remSum8
  rw [qEight_energy_eq]
  unfold remPower squareEnergy
  have h213 : (2 * (1 / 3 : ℝ) - 1) = -(1 / 3) := by norm_num
  simp only [hc, h213]
  have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr1 : 3 / 4 * (1 + (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2)) = (1 / 2 : ℚ) + (1 / 4 : ℚ) * √2 := by
    push_cast; field_simp; ring_nf; rw [hs2]; ring
  have hr2 : 3 / 4 * (1 + (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2)) = (1 / 2 : ℚ) - (1 / 4 : ℚ) * √2 := by
    push_cast; field_simp; ring_nf; rw [hs2]; ring
  have hp1 : (3 / 4 * (1 + (1 / 3 : ℝ))) ^ k = 1 := by
    rw [show (3 / 4 * (1 + (1 / 3 : ℝ))) = 1 by norm_num, one_pow]
  have hp2 : (3 / 4 * (1 + -(1 / 3 : ℝ))) ^ k = (1 / 2 : ℝ) ^ k := by
    rw [show (3 / 4 * (1 + -(1 / 3 : ℝ))) = 1 / 2 by norm_num]
  have hp3 : 8 * (3 / 4 * (1 + (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2))) ^ k +
      8 * (3 / 4 * (1 + (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2))) ^ k =
      16 * ((powSqrt2 (1 / 2) (1 / 4) k).1 : ℝ) := by
    rw [hr1, hr2, ← mul_add, sum_powSqrt2]; ring
  have hpow : (8 : ℝ) * (3 / 4 * (1 + (1 / 3 : ℝ))) ^ k +
      4 * (3 / 4 * (1 + -(1 / 3 : ℝ))) ^ k +
      8 * (3 / 4 * (1 + (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2))) ^ k +
      8 * (3 / 4 * (1 + (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2))) ^ k = (shiftPow8 k : ℝ) := by
    rw [hp1, hp2]
    calc 8 * (1 : ℝ) + 4 * (1 / 2 : ℝ) ^ k +
        8 * (3 / 4 * (1 + (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2))) ^ k +
        8 * (3 / 4 * (1 + (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2))) ^ k
      _ = 8 * (1 : ℝ) + (4 * (1 / 2 : ℝ) ^ k +
          (8 * (3 / 4 * (1 + (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2))) ^ k +
           8 * (3 / 4 * (1 + (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2))) ^ k)) := by ring
      _ = (shiftPow8 k : ℝ) := by rw [hp3]; unfold shiftPow8; push_cast; ring
  have hc_sum : (8 * ((c0 : ℝ) + c1 * (1 / 3) + c2 * (1 / 3) ^ 2 + c3 * (1 / 3) ^ 3) +
      4 * ((c0 : ℝ) + c1 * -(1 / 3) + c2 * (-(1 / 3)) ^ 2 + c3 * (-(1 / 3)) ^ 3) +
      8 * ((c0 : ℝ) + c1 * (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2) + c2 * (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2) ^ 2 +
        c3 * (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2) ^ 3) +
      8 * ((c0 : ℝ) + c1 * (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2) + c2 * (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2) ^ 2 +
        c3 * (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2) ^ 3)) = (cubicSumQ c0 c1 c2 c3 : ℝ) := by
    have hv2 : ((1 - 1 / 3 : ℝ) / √2) ^ 2 = 2 / 9 := by
      rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, div_pow, hs2]; norm_num
    set v : ℝ := (1 - 1 / 3 : ℝ) / √2
    have hid : (8 * ((c0 : ℝ) + c1 * (1 / 3) + c2 * (1 / 3) ^ 2 + c3 * (1 / 3) ^ 3) +
        4 * ((c0 : ℝ) + c1 * -(1 / 3) + c2 * (-(1 / 3)) ^ 2 + c3 * (-(1 / 3)) ^ 3) +
        8 * ((c0 : ℝ) + c1 * (-(1 / 3 : ℝ) + v) + c2 * (-(1 / 3 : ℝ) + v) ^ 2 + c3 * (-(1 / 3 : ℝ) + v) ^ 3) +
        8 * ((c0 : ℝ) + c1 * (-(1 / 3 : ℝ) - v) + c2 * (-(1 / 3 : ℝ) - v) ^ 2 + c3 * (-(1 / 3 : ℝ) - v) ^ 3)) =
        (8 * ((c0 : ℝ) + c1 * (1 / 3) + c2 * (1 / 9) + c3 * (1 / 27)) +
         4 * (c0 - c1 * (1 / 3) + c2 * (1 / 9) - c3 * (1 / 27)) +
         16 * (c0 - c1 * (1 / 3) + c2 * (1 / 9 + v ^ 2) - c3 * (1 / 27 + v ^ 2))) := by ring
    rw [hid, hv2]; unfold cubicSumQ; push_cast; ring
  have hsub : (8 * ((3 / 4 * (1 + (1 / 3 : ℝ))) ^ k - ((c0 : ℝ) + c1 * (1 / 3) + c2 * (1 / 3) ^ 2 + c3 * (1 / 3) ^ 3)) +
      4 * ((3 / 4 * (1 + -(1 / 3 : ℝ))) ^ k - ((c0 : ℝ) + c1 * -(1 / 3) + c2 * (-(1 / 3)) ^ 2 + c3 * (-(1 / 3)) ^ 3)) +
      8 * ((3 / 4 * (1 + (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2))) ^ k -
        ((c0 : ℝ) + c1 * (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2) + c2 * (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2) ^ 2 +
         c3 * (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2) ^ 3)) +
      8 * ((3 / 4 * (1 + (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2))) ^ k -
        ((c0 : ℝ) + c1 * (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2) + c2 * (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2) ^ 2 +
         c3 * (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2) ^ 3))) = (shiftPow8 k : ℝ) - (cubicSumQ c0 c1 c2 c3 : ℝ) := by
    calc _ = ((8 : ℝ) * (3 / 4 * (1 + (1 / 3 : ℝ))) ^ k +
        4 * (3 / 4 * (1 + -(1 / 3 : ℝ))) ^ k +
        8 * (3 / 4 * (1 + (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2))) ^ k +
        8 * (3 / 4 * (1 + (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2))) ^ k) -
      (8 * ((c0 : ℝ) + c1 * (1 / 3) + c2 * (1 / 3) ^ 2 + c3 * (1 / 3) ^ 3) +
       4 * ((c0 : ℝ) + c1 * -(1 / 3) + c2 * (-(1 / 3)) ^ 2 + c3 * (-(1 / 3)) ^ 3) +
       8 * ((c0 : ℝ) + c1 * (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2) + c2 * (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2) ^ 2 +
         c3 * (-(1 / 3 : ℝ) + (1 - 1 / 3) / √2) ^ 3) +
       8 * ((c0 : ℝ) + c1 * (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2) + c2 * (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2) ^ 2 +
         c3 * (-(1 / 3 : ℝ) - (1 - 1 / 3) / √2) ^ 3)) := by ring
      _ = (shiftPow8 k : ℝ) - (cubicSumQ c0 c1 c2 c3 : ℝ) := by rw [hpow, hc_sum]
  rw [hsub]; unfold remSum8Q; push_cast; ring

theorem lhsM435_eq {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} {c0 c1 c2 c3 : ℚ}
    (hc : ∀ t : ℝ, cubicAt (fun x => (3 / 4 * (1 + x)) ^ k) a b t =
      (c0 : ℝ) + (c1 : ℝ) * t + (c2 : ℝ) * t ^ 2 + (c3 : ℝ) * t ^ 3) :
    (remSum8 k a b - remPower k (3 / 4) a b (-1)) / 6 = (lhsM435Q k c0 c1 c2 c3 : ℝ) := by
  rw [remSum8_eq hc]
  unfold remPower lhsM435Q
  dsimp only
  rw [hc (-1)]
  have h0 : (3 / 4 * (1 + (-1 : ℝ))) ^ k = 0 := by
    rw [add_neg_cancel, mul_zero, zero_pow (by omega)]
  rw [h0]
  push_cast
  ring

end Sphere.Work.M435
