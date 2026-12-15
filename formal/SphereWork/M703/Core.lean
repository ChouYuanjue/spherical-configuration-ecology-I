import SphereTasks.Part7
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace Sphere.Work.M703

open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

def S_nat : ℕ := 4294967296
def S_val : ℤ := 4294967296
def aMaxVal : ℤ := 3848290698

lemma S_posZ : (0 : ℤ) < S_val := by decide
lemma S_posR : (0 : ℝ) < S_val := by unfold S_val; norm_num
lemma S_nat_eq : (S_nat : ℝ) = (S_val : ℝ) := by unfold S_nat S_val; norm_num

def fdivLo (a b : ℤ) : ℤ := a / b
def fdivHi (a b : ℤ) : ℤ := -((-a) / b)

structure IV where
  l : ℤ
  h : ℤ
  deriving DecidableEq, Repr

def ivC (c : ℤ) : IV := ⟨c, c⟩
def ivZ (k : ℤ) : IV := ivC (k * S_val)
def ivRat (p q : ℤ) : IV := ⟨fdivLo (p * S_val) q, fdivHi (p * S_val) q⟩
def ivAdd (a b : IV) : IV := ⟨a.l + b.l, a.h + b.h⟩
def ivSub (a b : IV) : IV := ⟨a.l - b.h, a.h - b.l⟩
def ivNeg (a : IV) : IV := ⟨-a.h, -a.l⟩
def ivAbs (a : IV) : IV :=
  if 0 ≤ a.l then a
  else if a.h ≤ 0 then ivNeg a
  else ⟨0, max (-a.l) a.h⟩

def ivMul (a b : IV) : IV :=
  let p1 := a.l * b.l
  let p2 := a.l * b.h
  let p3 := a.h * b.l
  let p4 := a.h * b.h
  ⟨fdivLo (min (min p1 p2) (min p3 p4)) S_val, fdivHi (max (max p1 p2) (max p3 p4)) S_val⟩

def ivSq (a : IV) : IV :=
  if 0 ≤ a.l then ⟨fdivLo (a.l * a.l) S_val, fdivHi (a.h * a.h) S_val⟩
  else if a.h ≤ 0 then ⟨fdivLo (a.h * a.h) S_val, fdivHi (a.l * a.l) S_val⟩
  else ⟨0, fdivHi (max (a.l * a.l) (a.h * a.h)) S_val⟩

def ivDivPos (a b : IV) : IV :=
  let p1 := a.l * S_val
  let p2 := a.h * S_val
  let c1 := fdivLo p1 b.l; let c2 := fdivLo p1 b.h; let c3 := fdivLo p2 b.l; let c4 := fdivLo p2 b.h
  let d1 := fdivHi p1 b.l; let d2 := fdivHi p1 b.h; let d3 := fdivHi p2 b.l; let d4 := fdivHi p2 b.h
  ⟨min (min c1 c2) (min c3 c4), max (max d1 d2) (max d3 d4)⟩

private def sqrtSteps : List ℕ :=
  [17179869184, 8589934592, 4294967296, 2147483648,
   1073741824, 536870912, 268435456, 134217728,
   67108864, 33554432, 16777216, 8388608,
   4194304, 2097152, 1048576, 524288,
   262144, 131072, 65536, 32768,
   16384, 8192, 4096, 2048,
   1024, 512, 256, 128,
   64, 32, 16, 8, 4, 2, 1]

def fastSqrt (n : ℕ) : ℕ :=
  sqrtSteps.foldl (fun y b => let c := y + b; if c * c ≤ n then c else y) 0

def ivSqrtLo (n : ℕ) : ℕ :=
  let y := fastSqrt n
  if y * y ≤ n then y else 0

def ivSqrtHi (n : ℕ) : ℕ :=
  let y := fastSqrt n + 1
  if n < y * y then y else n + 1

lemma ivSqrtLo_sq_le (n : ℕ) : ivSqrtLo n ^ 2 ≤ n := by
  unfold ivSqrtLo; dsimp only
  split_ifs with h
  · simpa [sq] using h
  · simp

lemma lt_ivSqrtHi_sq (n : ℕ) : n < ivSqrtHi n ^ 2 := by
  unfold ivSqrtHi; dsimp only
  split_ifs with h
  · simpa [sq] using h
  · rw [sq]; nlinarith

def ivSqrt (a : IV) : IV :=
  ⟨if a.l ≤ 0 then 0 else (ivSqrtLo (a.l.toNat * S_nat) : ℤ),
   if a.h ≤ 0 then 0 else (ivSqrtHi (a.h.toNat * S_nat) : ℤ)⟩

def ivPow (a : IV) : ℕ → IV
  | 0 => ivC S_val
  | k + 1 => ivMul a (ivPow a k)

def InIV (I : IV) (x : ℝ) : Prop := (I.l : ℝ) ≤ (S_val : ℝ) * x ∧ (S_val : ℝ) * x ≤ (I.h : ℝ)

lemma fdivLo_le {a b : ℤ} (hb : 0 < b) : (fdivLo a b : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  unfold fdivLo
  have h1 : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
  have h : (a / b) * b ≤ a := by linarith
  exact_mod_cast h

lemma le_fdivHi {a b : ℤ} (hb : 0 < b) : (a : ℝ) ≤ (fdivHi a b : ℝ) * (b : ℝ) := by
  unfold fdivHi
  have h1 : b * ((-a) / b) + (-a) % b = -a := Int.mul_ediv_add_emod (-a) b
  have h2 : 0 ≤ (-a) % b := Int.emod_nonneg (-a) (ne_of_gt hb)
  have h : a ≤ (-((-a) / b)) * b := by linarith
  exact_mod_cast h

lemma inIV_c (c : ℤ) (x : ℝ) (hx : (S_val : ℝ) * x = (c : ℝ)) : InIV (ivC c) x :=
  ⟨le_of_eq hx.symm, le_of_eq hx⟩

lemma inIV_z (k : ℤ) : InIV (ivZ k) (k : ℝ) :=
  inIV_c (k * S_val) (k : ℝ) (by push_cast; ring)

lemma inIV_rat (p q : ℤ) (hq : 0 < q) : InIV (ivRat p q) ((p : ℝ) / q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hfl := fdivLo_le (a := p * S_val) hq
  have hfh := le_fdivHi (a := p * S_val) hq
  push_cast at hfl hfh
  have h1 : (fdivLo (p * S_val) q : ℝ) ≤ (S_val : ℝ) * ((p : ℝ) / q) := by
    have hmul : (fdivLo (p * S_val) q : ℝ) * q ≤ (S_val : ℝ) * ((p : ℝ) / q) * q := by
      calc (fdivLo (p * S_val) q : ℝ) * q ≤ (p : ℝ) * S_val := hfl
        _ = (S_val : ℝ) * ((p : ℝ) / q) * q := by field_simp [hqR.ne']
    exact le_of_mul_le_mul_right hmul hqR
  have h2 : (S_val : ℝ) * ((p : ℝ) / q) ≤ (fdivHi (p * S_val) q : ℝ) := by
    have hmul : (S_val : ℝ) * ((p : ℝ) / q) * q ≤ (fdivHi (p * S_val) q : ℝ) * q := by
      calc (S_val : ℝ) * ((p : ℝ) / q) * q = (p : ℝ) * S_val := by field_simp [hqR.ne']
        _ ≤ (fdivHi (p * S_val) q : ℝ) * q := hfh
    exact le_of_mul_le_mul_right hmul hqR
  exact ⟨h1, h2⟩

lemma inIV_S : InIV (ivC S_val) 1 := by simp [InIV, ivC]

lemma inIV_mono {a b : IV} {x : ℝ} (hab : b.l ≤ a.l ∧ a.h ≤ b.h) (hx : InIV a x) : InIV b x :=
  ⟨le_trans (by exact_mod_cast hab.1) hx.1, le_trans hx.2 (by exact_mod_cast hab.2)⟩

lemma inIV_add {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) : InIV (ivAdd a b) (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp [ivAdd] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma inIV_sub {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) : InIV (ivSub a b) (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp [ivSub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma inIV_neg {a : IV} {x : ℝ} (hx : InIV a x) : InIV (ivNeg a) (-x) := by
  refine ⟨?_, ?_⟩ <;> simp [ivNeg] <;> linarith [hx.1, hx.2]

lemma inIV_abs {a : IV} {x : ℝ} (hx : InIV a x) : InIV (ivAbs a) |x| := by
  have hs := S_posR
  unfold InIV ivAbs
  split_ifs with h1 h2
  · have ha : 0 ≤ (a.l : ℝ) := by exact_mod_cast h1
    have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_right (le_trans ha hx.1) hs
    rw [abs_of_nonneg hx0]; exact hx
  · have ha : (a.h : ℝ) ≤ 0 := by exact_mod_cast h2
    have hx0 : x ≤ 0 := by nlinarith [hs, hx.2, ha]
    rw [abs_of_nonpos hx0]; exact inIV_neg hx
  · refine ⟨mul_nonneg hs.le (abs_nonneg x), ?_⟩
    push_cast
    rw [show (S_val : ℝ) * |x| = |(S_val : ℝ) * x| by rw [abs_mul, abs_of_pos hs]]
    exact abs_le.2 ⟨by linarith [hx.1, le_max_left (-a.l : ℝ) a.h],
                    by linarith [hx.2, le_max_right (-a.l : ℝ) a.h]⟩

private lemma prod_bounds {al ah bl bh u v : ℝ} (hu1 : al ≤ u) (hu2 : u ≤ ah)
    (hv1 : bl ≤ v) (hv2 : v ≤ bh) :
    min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) ≤ u * v ∧
    u * v ≤ max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) := by
  by_cases hv : 0 ≤ v
  · have h1 : al * v ≤ u * v := mul_le_mul_of_nonneg_right hu1 hv
    have h2 : u * v ≤ ah * v := mul_le_mul_of_nonneg_right hu2 hv
    constructor
    · by_cases ha : 0 ≤ al
      · exact le_trans (min_le_of_left_le (min_le_left _ _)) (le_trans (mul_le_mul_of_nonneg_left hv1 ha) h1)
      · push Not at ha
        exact le_trans (min_le_of_left_le (min_le_right _ _)) (le_trans (mul_le_mul_of_nonpos_left hv2 (le_of_lt ha)) h1)
    · by_cases ha : 0 ≤ ah
      · exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_left hv2 ha) (le_max_of_le_right (le_max_right _ _)))
      · push Not at ha
        exact le_trans h2 (le_trans (mul_le_mul_of_nonpos_left hv1 (le_of_lt ha)) (le_max_of_le_right (le_max_left _ _)))
  · push Not at hv
    have hv' := le_of_lt hv
    have h1 : ah * v ≤ u * v := mul_le_mul_of_nonpos_right hu2 hv'
    have h2 : u * v ≤ al * v := mul_le_mul_of_nonpos_right hu1 hv'
    constructor
    · by_cases ha : 0 ≤ ah
      · exact le_trans (min_le_of_right_le (min_le_left _ _)) (le_trans (mul_le_mul_of_nonneg_left hv1 ha) h1)
      · push Not at ha
        exact le_trans (min_le_of_right_le (min_le_right _ _)) (le_trans (mul_le_mul_of_nonpos_left hv2 (le_of_lt ha)) h1)
    · by_cases ha : 0 ≤ al
      · exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_left hv2 ha) (le_max_of_le_left (le_max_right _ _)))
      · push Not at ha
        exact le_trans h2 (le_trans (mul_le_mul_of_nonpos_left hv1 (le_of_lt ha)) (le_max_of_le_left (le_max_left _ _)))

lemma inIV_mul {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) : InIV (ivMul a b) (x * y) := by
  have hs := S_posR
  have hpb := prod_bounds hx.1 hx.2 hy.1 hy.2
  have hcast_lo : ((min (min (a.l * b.l) (a.l * b.h)) (min (a.h * b.l) (a.h * b.h)) : ℤ) : ℝ) ≤ (S_val : ℝ) * x * ((S_val : ℝ) * y) := by
    push_cast; exact hpb.1
  have hcast_hi : (S_val : ℝ) * x * ((S_val : ℝ) * y) ≤ ((max (max (a.l * b.l) (a.l * b.h)) (max (a.h * b.l) (a.h * b.h)) : ℤ) : ℝ) := by
    push_cast; exact hpb.2
  have hfl := fdivLo_le (a := min (min (a.l * b.l) (a.l * b.h)) (min (a.h * b.l) (a.h * b.h))) S_posZ
  have hfh := le_fdivHi (a := max (max (a.l * b.l) (a.l * b.h)) (max (a.h * b.l) (a.h * b.h))) S_posZ
  exact ⟨by unfold ivMul; nlinarith [mul_pos hs hs], by unfold ivMul; nlinarith [mul_pos hs hs]⟩

lemma inIV_sq {a : IV} {x : ℝ} (hx : InIV a x) : InIV (ivSq a) (x ^ 2) := by
  rw [sq]
  have hs := S_posR
  unfold InIV ivSq
  split_ifs with h1 h2
  · have ha1 : (0 : ℝ) ≤ a.l := by exact_mod_cast h1
    have hfl := fdivLo_le (a := a.l * a.l) S_posZ
    have hfh := le_fdivHi (a := a.h * a.h) S_posZ
    have hp1 : ((a.l : ℝ) * a.l) ≤ ((S_val : ℝ) * x) * ((S_val : ℝ) * x) := mul_self_le_mul_self ha1 hx.1
    have hp2 : ((S_val : ℝ) * x) * ((S_val : ℝ) * x) ≤ (a.h : ℝ) * a.h :=
      mul_self_le_mul_self (le_trans ha1 hx.1) hx.2
    push_cast at hfl hfh
    exact ⟨le_of_mul_le_mul_left (by linarith) hs, le_of_mul_le_mul_left (by linarith) hs⟩
  · have ha2 : (a.h : ℝ) ≤ 0 := by exact_mod_cast h2
    have hfl := fdivLo_le (a := a.h * a.h) S_posZ
    have hfh := le_fdivHi (a := a.l * a.l) S_posZ
    have hp1 : (a.h : ℝ) * a.h ≤ ((S_val : ℝ) * x) * ((S_val : ℝ) * x) := by nlinarith [hx.2, ha2]
    have hp2 : ((S_val : ℝ) * x) * ((S_val : ℝ) * x) ≤ (a.l : ℝ) * a.l := by nlinarith [hx.1, hx.2, ha2]
    push_cast at hfl hfh
    exact ⟨le_of_mul_le_mul_left (by linarith) hs, le_of_mul_le_mul_left (by linarith) hs⟩
  · have hfh := le_fdivHi (a := max (a.l * a.l) (a.h * a.h)) S_posZ
    have hp2 : ((S_val : ℝ) * x) * ((S_val : ℝ) * x) ≤ ((max (a.l * a.l) (a.h * a.h) : ℤ) : ℝ) := by
      rcases le_total 0 ((S_val : ℝ) * x) with h0 | h0
      · have hle := mul_self_le_mul_self h0 hx.2
        have hm : (a.h : ℝ) * a.h ≤ ((max (a.l * a.l) (a.h * a.h) : ℤ) : ℝ) := by exact_mod_cast le_max_right (a.l*a.l) (a.h*a.h)
        linarith
      · have hle : ((S_val : ℝ) * x) * ((S_val : ℝ) * x) ≤ (a.l : ℝ) * a.l := by nlinarith [hx.1, h0]
        have hm : (a.l : ℝ) * a.l ≤ ((max (a.l * a.l) (a.h * a.h) : ℤ) : ℝ) := by exact_mod_cast le_max_left (a.l*a.l) (a.h*a.h)
        linarith
    push_cast at hfh hp2; dsimp only
    exact ⟨mul_nonneg hs.le (mul_self_nonneg x), le_of_mul_le_mul_left (by linarith) hs⟩

lemma inIV_divPos {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) (hb : 0 < b.l) :
    InIV (ivDivPos a b) (x / y) := by
  have hs := S_posR
  have hblZ : (0 : ℤ) < b.l := hb
  have hbhZ : (0 : ℤ) < b.h := lt_of_lt_of_le hb (by exact_mod_cast (le_trans hy.1 hy.2))
  have hblR : (0 : ℝ) < b.l := by exact_mod_cast hblZ
  have hypos : 0 < y := pos_of_mul_pos_right (lt_of_lt_of_le hblR hy.1) hs.le
  have hyne : y ≠ 0 := ne_of_gt hypos
  unfold ivDivPos
  set lo := min (min (fdivLo (a.l * S_val) b.l) (fdivLo (a.l * S_val) b.h))
                (min (fdivLo (a.h * S_val) b.l) (fdivLo (a.h * S_val) b.h))
  set hi := max (max (fdivHi (a.l * S_val) b.l) (fdivHi (a.l * S_val) b.h))
                (max (fdivHi (a.h * S_val) b.l) (fdivHi (a.h * S_val) b.h))
  have hll : (lo : ℝ) * (b.l : ℝ) ≤ (a.l : ℝ) * S_val := by
    have h1 : lo ≤ fdivLo (a.l * S_val) b.l := min_le_of_left_le (min_le_left _ _)
    have h2 : (lo : ℝ) * b.l ≤ (fdivLo (a.l * S_val) b.l : ℝ) * b.l :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hblR.le
    have h3 := fdivLo_le (a := a.l * S_val) hblZ; push_cast at h3; linarith
  have hlh : (lo : ℝ) * (b.h : ℝ) ≤ (a.l : ℝ) * S_val := by
    have h1 : lo ≤ fdivLo (a.l * S_val) b.h := min_le_of_left_le (min_le_right _ _)
    have hbhR : (0 : ℝ) ≤ b.h := by exact_mod_cast hbhZ.le
    have h2 : (lo : ℝ) * b.h ≤ (fdivLo (a.l * S_val) b.h : ℝ) * b.h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hbhR
    have h3 := fdivLo_le (a := a.l * S_val) hbhZ; push_cast at h3; linarith
  have hlo_v : (lo : ℝ) * ((S_val : ℝ) * y) ≤ (S_val : ℝ) * ((S_val : ℝ) * x) := by
    have hlv : (lo : ℝ) * ((S_val : ℝ) * y) ≤ max ((lo : ℝ) * b.l) ((lo : ℝ) * b.h) := by
      rcases le_total 0 (lo : ℝ) with h0 | h0
      · exact le_trans (mul_le_mul_of_nonneg_left hy.2 h0) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hy.1 h0) (le_max_left _ _)
    have hmax : max ((lo : ℝ) * b.l) ((lo : ℝ) * b.h) ≤ (a.l : ℝ) * S_val := max_le hll hlh
    have hx_s : (a.l : ℝ) * S_val ≤ (S_val : ℝ) * ((S_val : ℝ) * x) := by nlinarith [hx.1]
    linarith
  have hhi_rl : (a.h : ℝ) * S_val ≤ (hi : ℝ) * (b.l : ℝ) := by
    have h1 : fdivHi (a.h * S_val) b.l ≤ hi := le_max_of_le_right (le_max_left _ _)
    have h2 : (fdivHi (a.h * S_val) b.l : ℝ) * b.l ≤ (hi : ℝ) * b.l :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hblR.le
    have h3 := le_fdivHi (a := a.h * S_val) hblZ; push_cast at h3; linarith
  have hhi_rh : (a.h : ℝ) * S_val ≤ (hi : ℝ) * (b.h : ℝ) := by
    have h1 : fdivHi (a.h * S_val) b.h ≤ hi := le_max_of_le_right (le_max_right _ _)
    have hbhR : (0 : ℝ) ≤ b.h := by exact_mod_cast hbhZ.le
    have h2 : (fdivHi (a.h * S_val) b.h : ℝ) * b.h ≤ (hi : ℝ) * b.h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hbhR
    have h3 := le_fdivHi (a := a.h * S_val) hbhZ; push_cast at h3; linarith
  have hhi_v : (S_val : ℝ) * ((S_val : ℝ) * x) ≤ (hi : ℝ) * ((S_val : ℝ) * y) := by
    have hmin : min ((hi : ℝ) * b.l) ((hi : ℝ) * b.h) ≤ (hi : ℝ) * ((S_val : ℝ) * y) := by
      rcases le_total 0 (hi : ℝ) with h0 | h0
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h0)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 h0)
    have hax : (a.h : ℝ) * S_val ≤ min ((hi : ℝ) * b.l) ((hi : ℝ) * b.h) := le_min hhi_rl hhi_rh
    have hx_s : (S_val : ℝ) * ((S_val : ℝ) * x) ≤ (a.h : ℝ) * S_val := by nlinarith [hx.2]
    linarith
  have hsy : 0 < (S_val : ℝ) * y := mul_pos hs hypos
  refine ⟨?_, ?_⟩
  · have hmul : (lo : ℝ) * ((S_val : ℝ) * y) ≤ (S_val : ℝ) * (x / y) * ((S_val : ℝ) * y) := by
      calc (lo : ℝ) * ((S_val : ℝ) * y) ≤ (S_val : ℝ) * ((S_val : ℝ) * x) := hlo_v
        _ = (S_val : ℝ) * (x / y) * ((S_val : ℝ) * y) := by field_simp [hyne]
    exact le_of_mul_le_mul_right hmul hsy
  · have hmul : (S_val : ℝ) * (x / y) * ((S_val : ℝ) * y) ≤ (hi : ℝ) * ((S_val : ℝ) * y) := by
      calc (S_val : ℝ) * (x / y) * ((S_val : ℝ) * y) = (S_val : ℝ) * ((S_val : ℝ) * x) := by field_simp [hyne]
        _ ≤ (hi : ℝ) * ((S_val : ℝ) * y) := hhi_v
    exact le_of_mul_le_mul_right hmul hsy

lemma inIV_sqrt {a : IV} {x : ℝ} (hx : InIV a x) (hx0 : 0 ≤ x) : InIV (ivSqrt a) (Real.sqrt x) := by
  have hs := S_posR
  have hsq : (S_val : ℝ) * Real.sqrt x ≥ 0 := mul_nonneg hs.le (Real.sqrt_nonneg x)
  unfold InIV ivSqrt
  constructor <;> dsimp only
  · split_ifs with hl
    · simp; exact hsq
    · have hl0 : 0 < a.l := lt_of_not_ge hl
      have hsq_le : (ivSqrtLo (a.l.toNat * S_nat) : ℝ) ^ 2 ≤ ((S_val : ℝ) * Real.sqrt x) ^ 2 := by
        have hmr : ((ivSqrtLo (a.l.toNat * S_nat) : ℝ) ^ 2) ≤ ((a.l.toNat * S_nat : ℕ) : ℝ) := by
          exact_mod_cast ivSqrtLo_sq_le _
        have hto : ((a.l.toNat : ℕ) : ℝ) = (a.l : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hl0)
        have hcalc : ((a.l.toNat * S_nat : ℕ) : ℝ) = (a.l : ℝ) * (S_val : ℝ) := by push_cast; rw [hto, S_nat_eq]
        rw [hcalc] at hmr
        calc ((ivSqrtLo (a.l.toNat * S_nat) : ℝ) ^ 2)
            ≤ (a.l : ℝ) * (S_val : ℝ) := hmr
          _ ≤ ((S_val : ℝ) * x) * (S_val : ℝ) := mul_le_mul_of_nonneg_right hx.1 hs.le
          _ = ((S_val : ℝ) * Real.sqrt x) ^ 2 := by rw [mul_pow, Real.sq_sqrt hx0]; ring
      nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (ivSqrtLo (a.l.toNat * S_nat) : ℝ)), hsq,
        show ((ivSqrtLo (a.l.toNat * S_nat) : ℤ) : ℝ) = (ivSqrtLo (a.l.toNat * S_nat) : ℝ) by push_cast; rfl]
  · split_ifs with hh
    · have hh0 : (a.h : ℝ) ≤ 0 := by exact_mod_cast hh
      have hx0' : x ≤ 0 := by
        by_contra hxpos
        have hxgt : 0 < x := lt_of_not_ge hxpos
        linarith [mul_pos hs hxgt, hx.2]
      have hxeq : x = 0 := le_antisymm hx0' hx0
      simp [hxeq]
    · have hh0 : 0 < a.h := lt_of_not_ge hh
      have hlt_r : ((a.h.toNat * S_nat : ℕ) : ℝ) < ((ivSqrtHi (a.h.toNat * S_nat) : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast lt_ivSqrtHi_sq _
      have hto : ((a.h.toNat : ℕ) : ℝ) = (a.h : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hh0)
      have hcalc : ((a.h.toNat * S_nat : ℕ) : ℝ) = (a.h : ℝ) * (S_val : ℝ) := by push_cast; rw [hto, S_nat_eq]
      rw [hcalc] at hlt_r
      have hsq_lt : ((S_val : ℝ) * Real.sqrt x) ^ 2 < ((ivSqrtHi (a.h.toNat * S_nat) : ℤ) : ℝ) ^ 2 := by
        calc ((S_val : ℝ) * Real.sqrt x) ^ 2 = ((S_val : ℝ) * x) * (S_val : ℝ) := by rw [mul_pow, Real.sq_sqrt hx0]; ring
          _ ≤ (a.h : ℝ) * (S_val : ℝ) := mul_le_mul_of_nonneg_right hx.2 hs.le
          _ < ((ivSqrtHi (a.h.toNat * S_nat) : ℕ) : ℝ) ^ 2 := hlt_r
          _ = ((ivSqrtHi (a.h.toNat * S_nat) : ℤ) : ℝ) ^ 2 := by push_cast; rfl
      have hi_nn : (0 : ℝ) ≤ (ivSqrtHi (a.h.toNat * S_nat) : ℤ) := by positivity
      have hlt' : (S_val : ℝ) * Real.sqrt x < (ivSqrtHi (a.h.toNat * S_nat) : ℤ) := by
        by_contra hge
        have hge' : ((ivSqrtHi (a.h.toNat * S_nat) : ℤ) : ℝ) ≤ (S_val : ℝ) * Real.sqrt x := le_of_not_gt hge
        have : ((ivSqrtHi (a.h.toNat * S_nat) : ℤ) : ℝ) ^ 2 ≤ ((S_val : ℝ) * Real.sqrt x) ^ 2 := by nlinarith
        linarith
      exact hlt'.le

lemma inIV_pow {a : IV} {x : ℝ} (hx : InIV a x) (k : ℕ) : InIV (ivPow a k) (x ^ k) := by
  induction k with
  | zero => simpa [ivPow] using inIV_S
  | succ k ih => simpa [ivPow, pow_succ'] using inIV_mul hx ih

def sumIV : List IV → IV := List.foldl ivAdd ⟨0, 0⟩

lemma inIV_sumIV {xs : List IV} {rs : List ℝ} (h : List.Forall₂ InIV xs rs) :
    InIV (sumIV xs) rs.sum := by
  have go : ∀ (acc : IV) (accR : ℝ), InIV acc accR →
      ∀ (xs : List IV) (rs : List ℝ), List.Forall₂ InIV xs rs → InIV (xs.foldl ivAdd acc) (accR + rs.sum) := by
    intro acc accR ha xs rs h
    induction h generalizing acc accR with
    | nil => simpa using ha
    | cons hxy _ ih =>
      rw [List.foldl_cons, List.sum_cons, ← add_assoc]
      exact ih _ _ (inIV_add ha hxy)
  have h0 : InIV ⟨0, 0⟩ 0 := by simp [InIV]
  unfold sumIV
  simpa [zero_add] using go ⟨0, 0⟩ 0 h0 xs rs h

lemma forall₂_zipWith_mul {as bs : List IV} {xs ys : List ℝ}
    (ha : List.Forall₂ InIV as xs) (hb : List.Forall₂ InIV bs ys) :
    List.Forall₂ InIV (List.zipWith ivMul as bs) (List.zipWith (· * ·) xs ys) := by
  induction ha generalizing bs ys with
  | nil => simp
  | cons ha1 _ iha =>
    cases hb with
    | nil => simp
    | cons hb1 hb' => exact List.Forall₂.cons (inIV_mul ha1 hb1) (iha hb')

lemma forall₂_zipWith_add {as bs : List IV} {xs ys : List ℝ}
    (ha : List.Forall₂ InIV as xs) (hb : List.Forall₂ InIV bs ys) :
    List.Forall₂ InIV (List.zipWith ivAdd as bs) (List.zipWith (· + ·) xs ys) := by
  induction ha generalizing bs ys with
  | nil => simp
  | cons ha1 _ iha =>
    cases hb with
    | nil => simp
    | cons hb1 hb' => exact List.Forall₂.cons (inIV_add ha1 hb1) (iha hb')

/- Reference tables and antiprism normalization -/
def zcIV : IV := ivRat 963 800
def zhiIV : IV := ivRat 21 20
def m701cIV : IV := ivRat 79 200
def m701kIV : IV := ivRat 121 321
def scaleIV : IV := ivRat 3 4
def halfThreeIV : IV := ivRat 3 2

def refVns : List ℤ := [1, 33, 13, 8, 63, 31, 61, 3, 29, 7, 27]
def refVds : List ℤ := [3, 100, 40, 25, 200, 100, 200, 10, 100, 25, 100]
def refMdHis : List ℤ := [48, 2290656, 14316576, 36650400, 69292176, 112241856, 165499440, 229064928, 387119760, 586406256, 826924416]
def refTails : List ℕ := [43, 41, 38, 36, 34, 32, 31, 30, 28, 27, 27]
def refUppers : List (List ℤ) := [
    [53687091296, 50465865848, 47915729032, 45835354264, 44107301032, 42656071872, 41429237968, 40388002016, 39502217456, 38747635968, 38104301840, 37555552544, 37087351088, 36687808832, 36346824528, 36055799392, 35807405488, 35595393824, 35414433448, 35259975552, 35128138216, 35015608376, 34919558336, 34837574592, 34767597136, 34707867664, 34656885384, 34613369296, 34576225996, 34544522208, 34517461336, 34494363440, 34474648160, 34457820120, 34443456488, 34431196360, 34420731688, 34411799536, 34404175472, 34397667928],
    [53670289932, 50405342436, 47791477464, 45632384776, 43814967336, 42267110788, 40938916904, 39793450028, 38801922756, 37941073380, 37191656480, 36537513820, 35964958176, 35462334280, 35019686484, 34628495620, 34281464116, 33972337068, 33695751368, 33447107604, 33222460872, 33018427392, 32832104560, 32661002460, 32502985180, 32356220420, 32219136328, 32090384480, 31968808108, 31853414836, 31743353308, 31637893156, 31536407772, 31438359580, 31343287356, 31250795404, 31160544196, 31072242428],
    [53662639400, 50339337356, 47637606692, 45368582876, 43425597484, 41741541732, 40270273368, 38977639056, 37836904424, 36826319388, 35927746576, 35125832236, 34407463280, 33761382608, 33177897872, 32648649932, 32166422504, 31724982460, 31318944120, 30943653124, 30595086616, 30269767244, 29964688952, 29677252980, 29405212500, 29146624844, 28899810188, 28663315880, 28435885604, 28216432716, 28004017204, 27797825796, 27597154756, 27401395012, 27210019332],
    [53676102200, 50303236472, 47523076860, 45154080576, 43095872392, 41286237012, 39682714676, 38253899984, 36975109584, 35826126728, 34789959204, 33852103588, 33000070368, 32223050012, 31511660460, 30857745508, 30254208192, 29694869840, 29174349472, 28687959708, 28231616644, 27801761604, 27395293108, 27009507744, 26642048632, 26290860636, 25954151376, 25630357212, 25318113716, 25016229908, 24723665876, 24439513228, 24162978132],
    [53710738828, 50297238004, 47448283308, 44989497908, 42826630508, 40902215748, 39177374956, 37623391928, 36217611288, 34941353112, 33778792000, 32716307656, 31742072760, 30845765976, 30018355404, 29251925204, 28539531480, 27875079500, 27253217848, 26669246336, 26119035708, 25598957344, 25105821736, 24636824528, 24189499248, 23761675840, 23351444308, 22957122828, 22577229772, 22210459180, 21855659260],
    [53766612644, 50321550196, 47413644044, 44875497552, 42618781880, 40590608128, 38755550648, 37087500084, 35565785300, 34173248804, 32895238272, 31719036348, 30633505896, 29628845892, 28696407888, 27828548936, 27018508544, 26260303236, 25548634904, 24878810532, 24246671624, 23648531944, 23081122676, 22541543920, 22027221884, 21535871096, 21065460964, 20614186292, 20180441188],
    [53843789968, 50376391300, 47419599900, 44812785224, 42473309320, 40352658048, 38418705220, 36647843332, 35021321520, 33523472528, 32140807960, 30861520268, 29675179804, 28572529396, 27545330904, 26586242112, 25688713256, 24846897824, 24055574408, 23310077772, 22606237772, 21940325092, 21309003044, 20709284688, 20138494632, 19594235124, 19074355788, 18576926748],
    [53942339856, 50461989452, 47466614412, 44802109992, 42391269512, 40189725572, 38168473904, 36306281996, 34586235624, 32994107928, 31517549916, 30145657508, 28868714860, 27678023480, 26565775648, 25524952936, 24549240596, 23632953316, 22770969624, 21958673704, 21191903380, 20466903592, 19780284740, 19128985364, 18510238640, 17921542412, 17360632284],
    [54203848104, 50726419416, 47685788352, 44940087300, 42422093004, 40094952772, 37935285632, 35926146812, 34053968592, 32307186280, 30675594064, 29150021584, 27722153748, 26384416272, 25129893236, 23952261336, 22845734272, 21805013796, 20825246044, 19901982080, 19031142128, 18208983132, 17432069172, 16697244664, 16001609852],
    [54551747252, 51116864152, 48075333812, 45296308424, 42721236112, 40319606876, 38072708192, 35967143920, 33992139384, 32138388964, 30397546096, 28761983744, 27224670284, 25779095616, 24419220028, 23139434188, 21934525072, 20799645860, 19730288620, 18722259232, 17771654356, 16874840156, 16028432672, 15229279588],
    [54986692876, 51635506500, 48639789328, 45878377980, 43299954804, 40879059240, 38600571768, 36453782848, 34430032608, 32521747704, 30722037120, 29024513900, 27423209196, 25912524464, 24487199928, 23142290368, 21873144596, 20675387068, 19544901012, 18477812684, 17470476724, 16519462360, 15621540524, 14773671716]
  ]

def refEnergyIV (vn vd : ℤ) (k : ℕ) : IV :=
  let h := ivRat vn vd
  let r2 := ivSqrt (ivZ 2)
  let s34 := ivRat 3 4
  let omh := ivSub (ivZ 1) h
  let omh_r2 := ivDivPos omh r2
  let zA := ivMul s34 (ivAdd (ivZ 1) h)
  let zB := ivMul s34 (ivMul (ivZ 2) h)
  let zC := ivMul s34 (ivAdd omh omh_r2)
  let zD := ivMul s34 (ivSub omh omh_r2)
  sumIV [
    ivMul (ivZ 8) (ivPow zA k),
    ivMul (ivZ 4) (ivPow zB k),
    ivMul (ivZ 8) (ivPow zC k),
    ivMul (ivZ 8) (ivPow zD k)
  ]

def checkOneRef (idx : ℕ) : Bool :=
  let vn := refVns.getD idx 1
  let vd := refVds.getD idx 3
  let mdHi := refMdHis.getD idx 0
  let tail := refTails.getD idx 64
  let ups := refUppers.getD idx []
  let mdOk := idx == 0 || (ivMul (ivZ 48) (ivSq (ivSub (ivRat vn vd) (ivRat 1 3)))).h ≤ mdHi
  let upOk := (List.range (tail + 1)).drop 4 |>.all fun k =>
    (refEnergyIV vn vd k).h ≤ ups.getD (k - 4) (-1)
  let tailOk := 4 ≤ tail && (refEnergyIV vn vd tail).h < (ivPow zhiIV tail).l
  let vOk := 0 < vd && 27 * vd ≤ 100 * vn && 3 * vn ≤ vd
  let lenOk := ups.length == tail - 3
  mdOk && upOk && tailOk && vOk && lenOk

def checkAllRefs : Bool := (List.range 11).all checkOneRef
lemma allRefs_ok : checkAllRefs = true := by decide +kernel

lemma r2_pos_lo : 0 < (ivSqrt (ivZ 2)).l := by decide

lemma one_lt_r2 : (1 : ℝ) < Real.sqrt 2 := by
  have : (1 : ℝ) < 2 := by norm_num
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one this

lemma seven_fifths_lt_r2 : (7 : ℝ) / 5 < Real.sqrt 2 := by
  have h1 : ((7 : ℝ) / 5) ^ 2 < 2 := by norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

lemma inIV_r2 : InIV (ivSqrt (ivZ 2)) (Real.sqrt 2) := by
  convert inIV_sqrt (inIV_z 2) (by norm_num : (0 : ℝ) ≤ (2 : ℤ)) using 2

lemma rimRadius_sq {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : rimRadius h ^ 2 = 1 - h ^ 2 :=
  Real.sq_sqrt (by nlinarith)

lemma rimRadius_neg (h : ℝ) : rimRadius (-h) = rimRadius h := by
  unfold rimRadius; ring_nf

lemma sum_fin8_pairs (F : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j) =
      F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6 + F 0 7 +
      F 1 2 + F 1 3 + F 1 4 + F 1 5 + F 1 6 + F 1 7 +
      F 2 3 + F 2 4 + F 2 5 + F 2 6 + F 2 7 +
      F 3 4 + F 3 5 + F 3 6 + F 3 7 +
      F 4 5 + F 4 6 + F 4 7 +
      F 5 6 + F 5 7 +
      F 6 7 := by
  rw [Fin.sum_univ_eight]
  simp only [Finset.sum_filter, Fin.sum_univ_eight, Fin.lt_def,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

private lemma inner_polar {z1 a1 z2 a2 : ℝ} :
    ⟪polar z1 a1, polar z2 a2⟫ =
      Real.sqrt (1 - z1 ^ 2) * Real.sqrt (1 - z2 ^ 2) * Real.cos (a1 - a2) + z1 * z2 := by
  simp only [polar, xyz, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rw [Real.cos_sub]; ring

private lemma inner_xyz (x1 y1 z1 x2 y2 z2 : ℝ) :
    ⟪xyz x1 y1 z1, xyz x2 y2 z2⟫ = x1 * x2 + y1 * y2 + z1 * z2 := by
  simp only [xyz, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; ring

lemma antiprism_shiftSum {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 3) (k : ℕ) :
    (3 / 4 : ℝ) ^ k * shiftSum (antiprism v) k =
      8 * ((3 / 4 : ℝ) * (1 + v)) ^ k +
      4 * ((3 / 4 : ℝ) * (2 * v)) ^ k +
      8 * ((3 / 4 : ℝ) * (1 - v + (1 - v) / Real.sqrt 2)) ^ k +
      8 * ((3 / 4 : ℝ) * (1 - v - (1 - v) / Real.sqrt 2)) ^ k := by
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hinv_r2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have hr2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [div_eq_div_iff (by norm_num) hr2_ne]
    linarith
  have hc4 : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four, hinv_r2]
  have hc34 : Real.cos (3 * Real.pi / 4) = -(1 / Real.sqrt 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, hc4]
  have hc54 : Real.cos (5 * Real.pi / 4) = -(1 / Real.sqrt 2) := by
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi, hc4]
  have hc74 : Real.cos (7 * Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring, Real.cos_two_pi_sub, hc4]
  have hv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0.le
  have h1mv : 0 ≤ 1 - v := by linarith
  have hs_same : Real.sqrt (1 - Real.sqrt v ^ 2) * Real.sqrt (1 - Real.sqrt v ^ 2) = 1 - v := by
    rw [hv_sq, Real.mul_self_sqrt h1mv]
  have hs_opp : Real.sqrt (1 - Real.sqrt v ^ 2) * Real.sqrt (1 - (-Real.sqrt v) ^ 2) = 1 - v := by
    rw [neg_sq, hv_sq, Real.mul_self_sqrt h1mv]
  have hs_bot : Real.sqrt (1 - (-Real.sqrt v) ^ 2) * Real.sqrt (1 - (-Real.sqrt v) ^ 2) = 1 - v := by
    rw [neg_sq, hv_sq, Real.mul_self_sqrt h1mv]
  have hs_sq_pos : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv0.le
  have hs_neg_neg : (-Real.sqrt v) * (-Real.sqrt v) = v := by rw [neg_mul_neg, hs_sq_pos]
  have hs_pos_neg : Real.sqrt v * (-Real.sqrt v) = -v := by rw [mul_neg, hs_sq_pos]
  have hs_neg_pos : (-Real.sqrt v) * Real.sqrt v = -v := by rw [neg_mul, hs_sq_pos]
  unfold shiftSum Energy dot
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [sum_fin8_pairs]
  have hp0 : antiprism v 0 = polar (Real.sqrt v) 0 := by simp [antiprism]
  have hp1 : antiprism v 1 = polar (Real.sqrt v) (Real.pi / 2) := by simp [antiprism]
  have hp2 : antiprism v 2 = polar (Real.sqrt v) Real.pi := by simp [antiprism, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
  have hp3 : antiprism v 3 = polar (Real.sqrt v) (3 * Real.pi / 2) := by simp [antiprism, show (3 : ℝ) * (Real.pi / 2) = 3 * Real.pi / 2 by ring]
  have hp4 : antiprism v 4 = polar (-Real.sqrt v) (Real.pi / 4) := by simp [antiprism]
  have hp5 : antiprism v 5 = polar (-Real.sqrt v) (3 * Real.pi / 4) := by
    simp [antiprism]; congr 1; ring
  have hp6 : antiprism v 6 = polar (-Real.sqrt v) (5 * Real.pi / 4) := by
    simp [antiprism]; congr 1; ring
  have hp7 : antiprism v 7 = polar (-Real.sqrt v) (7 * Real.pi / 4) := by
    simp [antiprism]; congr 1; ring
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
  simp only [inner_polar, sub_zero, zero_sub, Real.cos_neg, Real.cos_zero]
  have hpi2 : Real.pi / 2 - Real.pi = -(Real.pi / 2) := by ring
  have hp32 : Real.pi - 3 * Real.pi / 2 = -(Real.pi / 2) := by ring
  have hp03 : 0 - 3 * Real.pi / 2 = -(3 * Real.pi / 2) := by ring
  have hp15 : Real.pi / 2 - 3 * Real.pi / 4 = -(Real.pi / 4) := by ring
  have hp16 : Real.pi / 2 - 5 * Real.pi / 4 = -(3 * Real.pi / 4) := by ring
  have hp17 : Real.pi / 2 - 7 * Real.pi / 4 = -(5 * Real.pi / 4) := by ring
  have hp24 : Real.pi - Real.pi / 4 = 3 * Real.pi / 4 := by ring
  have hp25 : Real.pi - 3 * Real.pi / 4 = Real.pi / 4 := by ring
  have hp26 : Real.pi - 5 * Real.pi / 4 = -(Real.pi / 4) := by ring
  have hp27 : Real.pi - 7 * Real.pi / 4 = -(3 * Real.pi / 4) := by ring
  have hp34 : 3 * Real.pi / 2 - Real.pi / 4 = 5 * Real.pi / 4 := by ring
  have hp35 : 3 * Real.pi / 2 - 3 * Real.pi / 4 = 3 * Real.pi / 4 := by ring
  have hp36 : 3 * Real.pi / 2 - 5 * Real.pi / 4 = Real.pi / 4 := by ring
  have hp37 : 3 * Real.pi / 2 - 7 * Real.pi / 4 = -(Real.pi / 4) := by ring
  have hp45 : Real.pi / 4 - 3 * Real.pi / 4 = -(Real.pi / 2) := by ring
  have hp46 : Real.pi / 4 - 5 * Real.pi / 4 = -Real.pi := by ring
  have hp47 : Real.pi / 4 - 7 * Real.pi / 4 = -(3 * Real.pi / 2) := by ring
  have hp56 : 3 * Real.pi / 4 - 5 * Real.pi / 4 = -(Real.pi / 2) := by ring
  have hp57 : 3 * Real.pi / 4 - 7 * Real.pi / 4 = -Real.pi := by ring
  have hp67 : 5 * Real.pi / 4 - 7 * Real.pi / 4 = -(Real.pi / 2) := by ring
  have hp13 : Real.pi / 2 - 3 * Real.pi / 2 = -Real.pi := by ring
  have hp14 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
  have hc_3p2 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  simp only [hpi2, hp32, hp13, hp14, hp15, hp16, hp17, hp24, hp25, hp26, hp27,
             hp34, hp35, hp36, hp37, hp45, hp46, hp47, hp56, hp57, hp67,
             Real.cos_neg, Real.cos_pi, Real.cos_pi_div_two, hc_3p2,
             hc4, hc34, hc54, hc74, hs_same, hs_opp, hs_bot, hs_sq_pos, hs_neg_neg, hs_pos_neg, hs_neg_pos]
  simp only [← mul_pow]
  have hb1 : (3 / 4 : ℝ) * (1 + ((1 - v) * (1 / Real.sqrt 2) + -v)) = (3 / 4 : ℝ) * (1 - v + (1 - v) / Real.sqrt 2) := by ring
  have hb2 : (3 / 4 : ℝ) * (1 + ((1 - v) * -(1 / Real.sqrt 2) + -v)) = (3 / 4 : ℝ) * (1 - v - (1 - v) / Real.sqrt 2) := by ring
  have hb3 : (3 / 4 : ℝ) * (1 + ((1 - v) * 0 + v)) = (3 / 4 : ℝ) * (1 + v) := by ring
  have hb4 : (3 / 4 : ℝ) * (1 + ((1 - v) * -1 + v)) = (3 / 4 : ℝ) * (2 * v) := by ring
  simp only [hb1, hb2, hb3, hb4]
  ring

lemma inIV_refEnergy {idx : ℕ} (hidx : idx < 11) (k : ℕ) :
    InIV (refEnergyIV (refVns.getD idx 1) (refVds.getD idx 3) k)
         ((3 / 4 : ℝ) ^ k * shiftSum (antiprism ((refVns.getD idx 1 : ℝ) / refVds.getD idx 3)) k) := by
  have hok : checkOneRef idx = true := by
    have := allRefs_ok
    unfold checkAllRefs at this
    rw [List.all_eq_true] at this
    exact this idx (List.mem_range.mpr hidx)
  unfold checkOneRef at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨hvd, hvlo⟩, hvhi⟩⟩, _⟩
  have hvdR : (0 : ℝ) < refVds.getD idx 3 := by exact_mod_cast hvd
  let v : ℝ := (refVns.getD idx 1 : ℝ) / refVds.getD idx 3
  have hv0 : 0 < v := by
    have : (27 : ℝ) * refVds.getD idx 3 ≤ 100 * refVns.getD idx 1 := by exact_mod_cast hvlo
    have hpos : 0 < (refVns.getD idx 1 : ℝ) := by linarith
    exact div_pos hpos hvdR
  have hv1 : v ≤ 1 / 3 := by
    have : 3 * (refVns.getD idx 1 : ℝ) ≤ refVds.getD idx 3 := by exact_mod_cast hvhi
    rw [div_le_div_iff₀ hvdR (by norm_num : (0 : ℝ) < 3)]; linarith
  rw [antiprism_shiftSum hv0 hv1 k]
  have hvIV : InIV (ivRat (refVns.getD idx 1) (refVds.getD idx 3)) v := inIV_rat _ _ hvd
  have h1 := inIV_mul (inIV_rat 3 4 (by decide)) (inIV_add (inIV_z 1) hvIV)
  have h2 := inIV_mul (inIV_rat 3 4 (by decide)) (inIV_mul (inIV_z 2) hvIV)
  have homh := inIV_sub (inIV_z 1) hvIV
  have hdiv := inIV_divPos homh inIV_r2 r2_pos_lo
  have h3 := inIV_mul (inIV_rat 3 4 (by decide)) (inIV_add homh hdiv)
  have h4 := inIV_mul (inIV_rat 3 4 (by decide)) (inIV_sub homh hdiv)
  have hsum_eq :
      8 * ((3 / 4 : ℝ) * (1 + v)) ^ k + 4 * ((3 / 4 : ℝ) * (2 * v)) ^ k +
        8 * ((3 / 4 : ℝ) * (1 - v + (1 - v) / Real.sqrt 2)) ^ k +
        8 * ((3 / 4 : ℝ) * (1 - v - (1 - v) / Real.sqrt 2)) ^ k =
      ([(8 : ℝ) * ((3 / 4 : ℝ) * (1 + v)) ^ k,
        (4 : ℝ) * ((3 / 4 : ℝ) * (2 * v)) ^ k,
        (8 : ℝ) * ((3 / 4 : ℝ) * (1 - v + (1 - v) / Real.sqrt 2)) ^ k,
        (8 : ℝ) * ((3 / 4 : ℝ) * (1 - v - (1 - v) / Real.sqrt 2)) ^ k]).sum := by
    simp; ring
  rw [hsum_eq]
  dsimp only [refEnergyIV]
  refine inIV_sumIV ?_
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)))
  · convert inIV_mul (inIV_z 8) (inIV_pow h1 k) using 1; try (push_cast; rfl)
  · convert inIV_mul (inIV_z 4) (inIV_pow h2 k) using 1; try (push_cast; rfl)
  · convert inIV_mul (inIV_z 8) (inIV_pow h3 k) using 1; try (push_cast; rfl)
  · convert inIV_mul (inIV_z 8) (inIV_pow h4 k) using 1; try (push_cast; rfl)

lemma antiprism_shell_le_one {v : ℝ} (hv0 : (27 : ℝ) / 100 ≤ v) (hv1 : v ≤ 1 / 3) :
    0 ≤ (3 / 4 : ℝ) * (1 + v) ∧ (3 / 4 : ℝ) * (1 + v) ≤ 1 ∧
    0 ≤ (3 / 4 : ℝ) * (2 * v) ∧ (3 / 4 : ℝ) * (2 * v) ≤ 1 ∧
    0 ≤ (3 / 4 : ℝ) * (1 - v + (1 - v) / Real.sqrt 2) ∧ (3 / 4 : ℝ) * (1 - v + (1 - v) / Real.sqrt 2) ≤ 1 ∧
    0 ≤ (3 / 4 : ℝ) * (1 - v - (1 - v) / Real.sqrt 2) ∧ (3 / 4 : ℝ) * (1 - v - (1 - v) / Real.sqrt 2) ≤ 1 := by
  have hr2 := one_lt_r2
  have h75 := seven_fifths_lt_r2
  have h1mv : 0 ≤ 1 - v := by linarith
  have hdiv_nn : 0 ≤ (1 - v) / Real.sqrt 2 := div_nonneg h1mv (by linarith)
  have hdiv_le : (1 - v) / Real.sqrt 2 ≤ 1 - v := div_le_self h1mv hr2.le
  have hdiv_57 : (1 - v) / Real.sqrt 2 ≤ 5 / 7 * (1 - v) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [h75, h1mv]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## Domain, exact edges, derivatives, MVT, and tree checker -/

def mMult : List IV := [1, 1, 1, 1, 2, 2, 2, 2, 4, 4, 4, 4].map ivZ
def mMultR : List ℝ := [1, 1, 1, 1, 2, 2, 2, 2, 4, 4, 4, 4]
def highEdges : List ℕ := [0, 4, 6, 8, 11]

noncomputable def zReal (e : ℕ) (x : Fin 4 → ℝ) : ℝ :=
  match e with
  | 0 => (3 / 2 : ℝ) * (x 0) ^ 2
  | 1 => (3 / 2 : ℝ) * (x 1) ^ 2
  | 2 => (3 / 2 : ℝ) * (x 2) ^ 2
  | 3 => (3 / 2 : ℝ) * (x 3) ^ 2
  | 4 => (3 / 4 : ℝ) * (1 - x 0 * x 1 + rimRadius (x 0) * rimRadius (x 1))
  | 5 => (3 / 4 : ℝ) * (1 - x 0 * x 1 - rimRadius (x 0) * rimRadius (x 1))
  | 6 => (3 / 4 : ℝ) * (1 - x 3 * x 2 + rimRadius (x 3) * rimRadius (x 2))
  | 7 => (3 / 4 : ℝ) * (1 - x 3 * x 2 - rimRadius (x 3) * rimRadius (x 2))
  | 8 => (3 / 4 : ℝ) * (1 + x 0 * x 2)
  | 9 => (3 / 4 : ℝ) * (1 - x 0 * x 3)
  | 10 => (3 / 4 : ℝ) * (1 - x 1 * x 2)
  | 11 => (3 / 4 : ℝ) * (1 + x 1 * x 3)
  | _ => 0

noncomputable def gReal (e : ℕ) (i : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  match e, i with
  | 0, 0 => 3 * x 0
  | 1, 1 => 3 * x 1
  | 2, 2 => 3 * x 2
  | 3, 3 => 3 * x 3
  | 4, 0 => (3 / 4 : ℝ) * (-x 1 - x 0 * rimRadius (x 1) / rimRadius (x 0))
  | 4, 1 => (3 / 4 : ℝ) * (-x 0 - x 1 * rimRadius (x 0) / rimRadius (x 1))
  | 5, 0 => (3 / 4 : ℝ) * (-x 1 + x 0 * rimRadius (x 1) / rimRadius (x 0))
  | 5, 1 => (3 / 4 : ℝ) * (-x 0 + x 1 * rimRadius (x 0) / rimRadius (x 1))
  | 6, 3 => (3 / 4 : ℝ) * (-x 2 - x 3 * rimRadius (x 2) / rimRadius (x 3))
  | 6, 2 => (3 / 4 : ℝ) * (-x 3 - x 2 * rimRadius (x 3) / rimRadius (x 2))
  | 7, 3 => (3 / 4 : ℝ) * (-x 2 + x 3 * rimRadius (x 2) / rimRadius (x 3))
  | 7, 2 => (3 / 4 : ℝ) * (-x 3 + x 2 * rimRadius (x 3) / rimRadius (x 2))
  | 8, 0 => (3 / 4 : ℝ) * x 2
  | 8, 2 => (3 / 4 : ℝ) * x 0
  | 9, 0 => -(3 / 4 : ℝ) * x 3
  | 9, 3 => -(3 / 4 : ℝ) * x 0
  | 10, 1 => -(3 / 4 : ℝ) * x 2
  | 10, 2 => -(3 / 4 : ℝ) * x 1
  | 11, 1 => (3 / 4 : ℝ) * x 3
  | 11, 3 => (3 / 4 : ℝ) * x 1
  | _, _ => 0

noncomputable def zListR (x : Fin 4 → ℝ) : List ℝ :=
  (List.range 12).map (fun e => zReal e x)

noncomputable def gColR (i : Fin 4) (x : Fin 4 → ℝ) : List ℝ :=
  (List.range 12).map (fun e => gReal e i x)

lemma zListR_len (x : Fin 4 → ℝ) : (zListR x).length = 12 := by simp [zListR]
lemma gColR_len (i : Fin 4) (x : Fin 4 → ℝ) : (gColR i x).length = 12 := by simp [gColR]
lemma mMult_inIV : List.Forall₂ InIV mMult mMultR := by
  unfold mMult mMultR
  repeat' apply List.Forall₂.cons
  all_goals first | exact inIV_z _ | exact List.Forall₂.nil

def Dom (x : Fin 4 → ℝ) : Prop :=
  0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 0 ∧ x 0 ≤ (896 : ℝ) / 1000 ∧
  MaxLe (signedHeights (x 0) (x 1) (x 2) (x 3)) (121 / 200) ∧
  (2 : ℝ) / 5 ≤ maxDot (signedHeights (x 0) (x 1) (x 2) (x 3))

lemma aMaxVal_lt : (aMaxVal : ℝ) / S_val < 9 / 10 := by
  unfold aMaxVal S_val; norm_num

lemma inDom_le_aMax {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ (896 : ℝ) / 1000) : InIV ⟨0, aMaxVal⟩ u := by
  have hs := S_posR
  have hup : (S_val : ℝ) * u ≤ aMaxVal := by
    have hmax : (S_val : ℝ) * ((896 : ℝ) / 1000) ≤ aMaxVal := by unfold aMaxVal S_val; norm_num
    exact le_trans (mul_le_mul_of_nonneg_left h1 hs.le) hmax
  exact ⟨by push_cast; exact mul_nonneg hs.le h0, hup⟩

lemma abs_lt_one_of_le_aMax {u : ℝ} (h : InIV ⟨0, aMaxVal⟩ u) : |u| < 1 := by
  have hs := S_posR
  have h0 : 0 ≤ u := nonneg_of_mul_nonneg_right (by simpa using h.1) hs
  have h1 : u < 9 / 10 := by
    have : (S_val : ℝ) * u ≤ aMaxVal := h.2
    have hlt : (aMaxVal : ℝ) / S_val < 9 / 10 := aMaxVal_lt
    have hu_le : u ≤ (aMaxVal : ℝ) / S_val := (le_div_iff₀ hs).mpr (by linarith)
    linarith
  rw [abs_of_nonneg h0]; linarith

lemma lat_bound {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hle : rimRadius u * rimRadius v - u * v ≤ 121 / 200) :
    79 / 200 + 121 / 321 * (u - v) ^ 2 ≤ u ^ 2 + v ^ 2 := by
  have hq : 0 ≤ (121 : ℝ) / 200 + u * v := by positivity
  have hr : 0 ≤ rimRadius u * rimRadius v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (rimRadius u * rimRadius v) ^ 2 ≤ ((121 : ℝ) / 200 + u * v) ^ 2 :=
    pow_le_pow_left₀ hr (by linarith) 2
  rw [mul_pow, rimRadius_sq hu0 hu1, rimRadius_sq hv0 hv1] at hsq
  nlinarith [show (u - v) ^ 2 = u ^ 2 - 2 * u * v + v ^ 2 by ring]

lemma signedHeights_dots (x : Fin 4 → ℝ) (hx0 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    let X := signedHeights (x 0) (x 1) (x 2) (x 3)
    (∀ k : ℕ, (3 / 4 : ℝ) ^ k * shiftSum X k =
      ((List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k))).sum)) ∧
    ⟪X 0, X 1⟫ = 2 * (x 0) ^ 2 - 1 ∧
    ⟪X 2, X 3⟫ = 2 * (x 1) ^ 2 - 1 ∧
    ⟪X 4, X 5⟫ = 2 * (x 2) ^ 2 - 1 ∧
    ⟪X 6, X 7⟫ = 2 * (x 3) ^ 2 - 1 ∧
    ⟪X 0, X 2⟫ = rimRadius (x 0) * rimRadius (x 1) - x 0 * x 1 ∧
    ⟪X 0, X 3⟫ = -rimRadius (x 0) * rimRadius (x 1) - x 0 * x 1 ∧
    ⟪X 4, X 6⟫ = rimRadius (x 2) * rimRadius (x 3) - x 2 * x 3 ∧
    ⟪X 4, X 7⟫ = -rimRadius (x 2) * rimRadius (x 3) - x 2 * x 3 ∧
    ⟪X 0, X 4⟫ = x 0 * x 2 ∧
    ⟪X 0, X 6⟫ = -(x 0 * x 3) ∧
    ⟪X 2, X 4⟫ = -(x 1 * x 2) ∧
    ⟪X 2, X 6⟫ = x 1 * x 3 := by
  have hr0 := rimRadius_sq (hx0 0).1 (hx0 0).2
  have hr1 := rimRadius_sq (hx0 1).1 (hx0 1).2
  have hr2 := rimRadius_sq (hx0 2).1 (hx0 2).2
  have hr3 := rimRadius_sq (hx0 3).1 (hx0 3).2
  have d01 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 0, signedHeights (x 0) (x 1) (x 2) (x 3) 1⟫ = 2 * (x 0) ^ 2 - 1 := by
    simp [signedHeights, fourHeights, inner_xyz]; nlinarith [hr0]
  have d23 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 2, signedHeights (x 0) (x 1) (x 2) (x 3) 3⟫ = 2 * (x 1) ^ 2 - 1 := by
    simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; nlinarith [hr1]
  have d45 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 4, signedHeights (x 0) (x 1) (x 2) (x 3) 5⟫ = 2 * (x 2) ^ 2 - 1 := by
    simp [signedHeights, fourHeights, inner_xyz]; nlinarith [hr2]
  have d67 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 6, signedHeights (x 0) (x 1) (x 2) (x 3) 7⟫ = 2 * (x 3) ^ 2 - 1 := by
    simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; nlinarith [hr3]
  have d02 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 0, signedHeights (x 0) (x 1) (x 2) (x 3) 2⟫ = rimRadius (x 0) * rimRadius (x 1) - x 0 * x 1 := by
    simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; ring
  have d03 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 0, signedHeights (x 0) (x 1) (x 2) (x 3) 3⟫ = -rimRadius (x 0) * rimRadius (x 1) - x 0 * x 1 := by
    simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; ring
  have d12 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 1, signedHeights (x 0) (x 1) (x 2) (x 3) 2⟫ = -rimRadius (x 0) * rimRadius (x 1) - x 0 * x 1 := by
    simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; ring
  have d13 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 1, signedHeights (x 0) (x 1) (x 2) (x 3) 3⟫ = rimRadius (x 0) * rimRadius (x 1) - x 0 * x 1 := by
    simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; ring
  have d46 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 4, signedHeights (x 0) (x 1) (x 2) (x 3) 6⟫ = rimRadius (x 2) * rimRadius (x 3) - x 2 * x 3 := by
    simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; ring
  have d47 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 4, signedHeights (x 0) (x 1) (x 2) (x 3) 7⟫ = -rimRadius (x 2) * rimRadius (x 3) - x 2 * x 3 := by
    simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; ring
  have d56 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 5, signedHeights (x 0) (x 1) (x 2) (x 3) 6⟫ = -rimRadius (x 2) * rimRadius (x 3) - x 2 * x 3 := by
    simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; ring
  have d57 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 5, signedHeights (x 0) (x 1) (x 2) (x 3) 7⟫ = rimRadius (x 2) * rimRadius (x 3) - x 2 * x 3 := by
    simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; ring
  have d04 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 0, signedHeights (x 0) (x 1) (x 2) (x 3) 4⟫ = x 0 * x 2 := by
    simp [signedHeights, fourHeights, inner_xyz]
  have d06 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 0, signedHeights (x 0) (x 1) (x 2) (x 3) 6⟫ = -(x 0 * x 3) := by
    simp [signedHeights, fourHeights, inner_xyz]
  have d24 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 2, signedHeights (x 0) (x 1) (x 2) (x 3) 4⟫ = -(x 1 * x 2) := by
    simp [signedHeights, fourHeights, inner_xyz]
  have d26 : ⟪signedHeights (x 0) (x 1) (x 2) (x 3) 2, signedHeights (x 0) (x 1) (x 2) (x 3) 6⟫ = x 1 * x 3 := by
    simp [signedHeights, fourHeights, inner_xyz]
  refine ⟨fun k => ?_, d01, d23, d45, d67, d02, d03, d46, d47, d04, d06, d24, d26⟩
  unfold shiftSum Energy dot
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [sum_fin8_pairs]
  have hrest :
      (⟪signedHeights (x 0) (x 1) (x 2) (x 3) 0, signedHeights (x 0) (x 1) (x 2) (x 3) 5⟫ = x 0 * x 2) ∧
      (⟪signedHeights (x 0) (x 1) (x 2) (x 3) 1, signedHeights (x 0) (x 1) (x 2) (x 3) 4⟫ = x 0 * x 2) ∧
      (⟪signedHeights (x 0) (x 1) (x 2) (x 3) 1, signedHeights (x 0) (x 1) (x 2) (x 3) 5⟫ = x 0 * x 2) ∧
      (⟪signedHeights (x 0) (x 1) (x 2) (x 3) 0, signedHeights (x 0) (x 1) (x 2) (x 3) 7⟫ = -(x 0 * x 3)) ∧
      (⟪signedHeights (x 0) (x 1) (x 2) (x 3) 1, signedHeights (x 0) (x 1) (x 2) (x 3) 6⟫ = -(x 0 * x 3)) ∧
      (⟪signedHeights (x 0) (x 1) (x 2) (x 3) 1, signedHeights (x 0) (x 1) (x 2) (x 3) 7⟫ = -(x 0 * x 3)) ∧
      (⟪signedHeights (x 0) (x 1) (x 2) (x 3) 2, signedHeights (x 0) (x 1) (x 2) (x 3) 5⟫ = -(x 1 * x 2)) ∧
      (⟪signedHeights (x 0) (x 1) (x 2) (x 3) 3, signedHeights (x 0) (x 1) (x 2) (x 3) 4⟫ = -(x 1 * x 2)) ∧
      (⟪signedHeights (x 0) (x 1) (x 2) (x 3) 3, signedHeights (x 0) (x 1) (x 2) (x 3) 5⟫ = -(x 1 * x 2)) ∧
      (⟪signedHeights (x 0) (x 1) (x 2) (x 3) 2, signedHeights (x 0) (x 1) (x 2) (x 3) 7⟫ = x 1 * x 3) ∧
      (⟪signedHeights (x 0) (x 1) (x 2) (x 3) 3, signedHeights (x 0) (x 1) (x 2) (x 3) 6⟫ = x 1 * x 3) ∧
      (⟪signedHeights (x 0) (x 1) (x 2) (x 3) 3, signedHeights (x 0) (x 1) (x 2) (x 3) 7⟫ = x 1 * x 3) := by
    simp [signedHeights, fourHeights, inner_xyz] <;> ring
  rw [d01, d23, d45, d67, d02, d03, d12, d13, d46, d47, d56, d57, d04, d06, d24, d26,
      hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1,
      hrest.2.2.2.2.1, hrest.2.2.2.2.2.1, hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1,
      hrest.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1,
      hrest.2.2.2.2.2.2.2.2.2.2.2]
  simp only [mMultR, zListR, show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] by decide,
    List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.sum_cons, List.sum_nil, zReal, rimRadius_neg]
  simp only [← mul_pow]
  have e0 : (3 / 4 : ℝ) * (1 + (2 * (x 0) ^ 2 - 1)) = 3 / 2 * (x 0) ^ 2 := by ring
  have e1 : (3 / 4 : ℝ) * (1 + (2 * (x 1) ^ 2 - 1)) = 3 / 2 * (x 1) ^ 2 := by ring
  have e2 : (3 / 4 : ℝ) * (1 + (2 * (x 2) ^ 2 - 1)) = 3 / 2 * (x 2) ^ 2 := by ring
  have e3 : (3 / 4 : ℝ) * (1 + (2 * (x 3) ^ 2 - 1)) = 3 / 2 * (x 3) ^ 2 := by ring
  have e4 : (3 / 4 : ℝ) * (1 + (rimRadius (x 0) * rimRadius (x 1) - x 0 * x 1)) =
      3 / 4 * (1 - x 0 * x 1 + rimRadius (x 0) * rimRadius (x 1)) := by ring
  have e5 : (3 / 4 : ℝ) * (1 + (-rimRadius (x 0) * rimRadius (x 1) - x 0 * x 1)) =
      3 / 4 * (1 - x 0 * x 1 - rimRadius (x 0) * rimRadius (x 1)) := by ring
  have e6 : (3 / 4 : ℝ) * (1 + (rimRadius (x 2) * rimRadius (x 3) - x 2 * x 3)) =
      3 / 4 * (1 - x 3 * x 2 + rimRadius (x 3) * rimRadius (x 2)) := by ring
  have e7 : (3 / 4 : ℝ) * (1 + (-rimRadius (x 2) * rimRadius (x 3) - x 2 * x 3)) =
      3 / 4 * (1 - x 3 * x 2 - rimRadius (x 3) * rimRadius (x 2)) := by ring
  have e9 : (3 / 4 : ℝ) * (1 + -(x 0 * x 3)) = 3 / 4 * (1 - x 0 * x 3) := by ring
  have e10 : (3 / 4 : ℝ) * (1 + -(x 1 * x 2)) = 3 / 4 * (1 - x 1 * x 2) := by ring
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e9, e10]
  ring

private lemma unit_prod_nn {u v : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) :
    0 ≤ (3 / 4 : ℝ) * (1 + u * v) := mul_nonneg (by norm_num) (by linarith [mul_nonneg hu0 hv0])

private lemma unit_cross_nn {u v : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ (3 / 4 : ℝ) * (1 - u * v) := by
  have huv : u * v ≤ 1 := by
    calc u * v ≤ 1 * v := mul_le_mul_of_nonneg_right hu1 hv0
      _ = v := one_mul v
      _ ≤ 1 := hv1
  linarith

private lemma signedHeights_all_pairs_lt (x : Fin 4 → ℝ)
    (hsq0 : 2 * x 0 ^ 2 - 1 < 2 / 5) (hsq1 : 2 * x 1 ^ 2 - 1 < 2 / 5)
    (hsq2 : 2 * x 2 ^ 2 - 1 < 2 / 5) (hsq3 : 2 * x 3 ^ 2 - 1 < 2 / 5)
    (hr01p : rimRadius (x 0) * rimRadius (x 1) - x 0 * x 1 < 2 / 5)
    (hr01m : -(rimRadius (x 0) * rimRadius (x 1)) - x 0 * x 1 < 2 / 5)
    (hr23p : rimRadius (x 2) * rimRadius (x 3) - x 2 * x 3 < 2 / 5)
    (hr23m : -(rimRadius (x 2) * rimRadius (x 3)) - x 2 * x 3 < 2 / 5)
    (hx02 : x 0 * x 2 < 2 / 5) (hx03 : -(x 0 * x 3) < 2 / 5)
    (hx12 : -(x 1 * x 2) < 2 / 5) (hx13 : x 1 * x 3 < 2 / 5)
    (hr0 : rimRadius (x 0) ^ 2 = 1 - x 0 ^ 2) (hr1 : rimRadius (x 1) ^ 2 = 1 - x 1 ^ 2)
    (hr2 : rimRadius (x 2) ^ 2 = 1 - x 2 ^ 2) (hr3 : rimRadius (x 3) ^ 2 = 1 - x 3 ^ 2) :
    ∀ i j : Fin 8, i < j →
      ⟪signedHeights (x 0) (x 1) (x 2) (x 3) i, signedHeights (x 0) (x 1) (x 2) (x 3) j⟫ < 2 / 5 := by
  intro i j hij
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  have hlt : i < j := hij
  interval_cases i <;> interval_cases j <;> try omega
  all_goals simp only [
    show ∀ h, (⟨0, h⟩ : Fin 8) = 0 from fun _ => rfl,
    show ∀ h, (⟨1, h⟩ : Fin 8) = 1 from fun _ => rfl,
    show ∀ h, (⟨2, h⟩ : Fin 8) = 2 from fun _ => rfl,
    show ∀ h, (⟨3, h⟩ : Fin 8) = 3 from fun _ => rfl,
    show ∀ h, (⟨4, h⟩ : Fin 8) = 4 from fun _ => rfl,
    show ∀ h, (⟨5, h⟩ : Fin 8) = 5 from fun _ => rfl,
    show ∀ h, (⟨6, h⟩ : Fin 8) = 6 from fun _ => rfl,
    show ∀ h, (⟨7, h⟩ : Fin 8) = 7 from fun _ => rfl]
  · simp [signedHeights, fourHeights, inner_xyz]; nlinarith [hr0, hsq0]
  · simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; linarith only [hr01p]
  · simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; linarith only [hr01m]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx02]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx02]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx03]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx03]
  · simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; linarith only [hr01m]
  · simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; linarith only [hr01p]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx02]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx02]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx03]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx03]
  · simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; nlinarith [hr1, hsq1]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx12]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx12]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx13]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx13]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx12]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx12]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx13]
  · simp [signedHeights, fourHeights, inner_xyz]; linarith only [hx13]
  · simp [signedHeights, fourHeights, inner_xyz]; nlinarith [hr2, hsq2]
  · simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; linarith only [hr23p]
  · simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; linarith only [hr23m]
  · simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; linarith only [hr23m]
  · simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; linarith only [hr23p]
  · simp [signedHeights, fourHeights, inner_xyz, rimRadius_neg]; nlinarith [hr3, hsq3]

private lemma maxDot_lt_of_all {X : Fin 8 → EuclideanSpace ℝ (Fin 3)} {b : ℝ}
    (h : ∀ i j : Fin 8, i < j → ⟪X i, X j⟫ < b) : maxDot X < b := by
  unfold maxDot InnerValues
  have hfin : {t : ℝ | ∃ i j : Fin 8, i < j ∧ t = ⟪X i, X j⟫}.Finite := by
    refine (Set.finite_univ.image fun p : Fin 8 × Fin 8 => ⟪X p.1, X p.2⟫).subset ?_
    rintro t ⟨i, j, _, rfl⟩
    exact Set.mem_image_of_mem _ (Set.mem_univ (i, j))
  have hne : {t : ℝ | ∃ i j : Fin 8, i < j ∧ t = ⟪X i, X j⟫}.Nonempty :=
    ⟨_, ⟨0, 1, by decide, rfl⟩⟩
  rw [hfin.csSup_lt_iff hne]
  rintro t ⟨i, j, hij, rfl⟩
  exact h i j hij

lemma dom_edges {x : Fin 4 → ℝ} (hx : Dom x) :
    (∀ e : ℕ, e < 12 → 0 ≤ zReal e x ∧ zReal e x ≤ 963 / 800) ∧
    (∃ h ∈ highEdges, (21 : ℝ) / 20 ≤ zReal h x) ∧
    (79 / 200 + 121 / 321 * (x 0 - x 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2) ∧
    (79 / 200 + 121 / 321 * (x 3 - x 2) ^ 2 ≤ x 3 ^ 2 + x 2 ^ 2) := by
  rcases hx with ⟨hb0, hba, hc0, hcd, hda, ha, hMax, hDot⟩
  have hx00 : 0 ≤ x 0 ∧ x 0 ≤ 1 := ⟨by linarith only [hb0, hba], by linarith only [ha]⟩
  have hx01 : 0 ≤ x 1 ∧ x 1 ≤ 1 := ⟨hb0, by linarith only [hba, ha]⟩
  have hx02 : 0 ≤ x 2 ∧ x 2 ≤ 1 := ⟨hc0, by linarith only [hcd, hda, ha]⟩
  have hx03 : 0 ≤ x 3 ∧ x 3 ≤ 1 := ⟨by linarith only [hc0, hcd], by linarith only [hda, ha]⟩
  have hle1 : ∀ i : Fin 4, 0 ≤ x i ∧ x i ≤ 1 := fun i => by
    fin_cases i
    · exact hx00
    · exact hx01
    · exact hx02
    · exact hx03
  have hd := signedHeights_dots x hle1
  have hr0 := rimRadius_sq hx00.1 hx00.2
  have hr1 := rimRadius_sq hx01.1 hx01.2
  have hr2 := rimRadius_sq hx02.1 hx02.2
  have hr3 := rimRadius_sq hx03.1 hx03.2
  have h_cs : ∀ {u v : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      -1 ≤ rimRadius u * rimRadius v - u * v ∧ -1 ≤ -rimRadius u * rimRadius v - u * v := by
    intro u v hu0 hu1 hv0 hv1
    have h1 : (rimRadius u * rimRadius v + u * v) ^ 2 ≤ 1 := by
      have hdiff : 1 - (rimRadius u * rimRadius v + u * v) ^ 2 = (u * rimRadius v - v * rimRadius u) ^ 2 := by
        simp only [add_sq, sub_sq, mul_pow, rimRadius_sq hu0 hu1, rimRadius_sq hv0 hv1]; ring
      nlinarith [sq_nonneg (u * rimRadius v - v * rimRadius u)]
    have hdiff2 : (rimRadius u * rimRadius v - u * v) ^ 2 ≤ 1 := by
      have hdiff : 1 - (rimRadius u * rimRadius v - u * v) ^ 2 = (u * rimRadius v + v * rimRadius u) ^ 2 := by
        simp only [sub_sq, add_sq, mul_pow, rimRadius_sq hu0 hu1, rimRadius_sq hv0 hv1]; ring
      nlinarith [sq_nonneg (u * rimRadius v + v * rimRadius u)]
    exact ⟨by nlinarith [hdiff2], by nlinarith [h1]⟩
  have t0_le : 2 * (x 0) ^ 2 - 1 ≤ 121 / 200 := by rw [← hd.2.1]; exact hMax 0 1 (by decide)
  have t1_le : 2 * (x 1) ^ 2 - 1 ≤ 121 / 200 := by rw [← hd.2.2.1]; exact hMax 2 3 (by decide)
  have t2_le : 2 * (x 2) ^ 2 - 1 ≤ 121 / 200 := by rw [← hd.2.2.2.1]; exact hMax 4 5 (by decide)
  have t3_le : 2 * (x 3) ^ 2 - 1 ≤ 121 / 200 := by rw [← hd.2.2.2.2.1]; exact hMax 6 7 (by decide)
  have t4_le : rimRadius (x 0) * rimRadius (x 1) - x 0 * x 1 ≤ 121 / 200 := by
    rw [← hd.2.2.2.2.2.1]; exact hMax 0 2 (by decide)
  have t5_le : -rimRadius (x 0) * rimRadius (x 1) - x 0 * x 1 ≤ 121 / 200 := by
    rw [← hd.2.2.2.2.2.2.1]; exact hMax 0 3 (by decide)
  have t6_le : rimRadius (x 2) * rimRadius (x 3) - x 2 * x 3 ≤ 121 / 200 := by
    rw [← hd.2.2.2.2.2.2.2.1]; exact hMax 4 6 (by decide)
  have t7_le : -rimRadius (x 2) * rimRadius (x 3) - x 2 * x 3 ≤ 121 / 200 := by
    rw [← hd.2.2.2.2.2.2.2.2.1]; exact hMax 4 7 (by decide)
  have t8_le : x 0 * x 2 ≤ 121 / 200 := by rw [← hd.2.2.2.2.2.2.2.2.2.1]; exact hMax 0 4 (by decide)
  have t9_le : -(x 0 * x 3) ≤ 121 / 200 := by rw [← hd.2.2.2.2.2.2.2.2.2.2.1]; exact hMax 0 6 (by decide)
  have t10_le : -(x 1 * x 2) ≤ 121 / 200 := by rw [← hd.2.2.2.2.2.2.2.2.2.2.2.1]; exact hMax 2 4 (by decide)
  have t11_le : x 1 * x 3 ≤ 121 / 200 := by rw [← hd.2.2.2.2.2.2.2.2.2.2.2.2]; exact hMax 2 6 (by decide)
  have hbounds : ∀ e : ℕ, e < 12 → 0 ≤ zReal e x ∧ zReal e x ≤ 963 / 800 := by
    intro e he
    have hcs01 := h_cs hx00.1 hx00.2 hx01.1 hx01.2
    have hcs23 := h_cs hx02.1 hx02.2 hx03.1 hx03.2
    interval_cases e <;> simp only [zReal]
    · exact ⟨by positivity, by linarith only [t0_le]⟩
    · exact ⟨by positivity, by linarith only [t1_le]⟩
    · exact ⟨by positivity, by linarith only [t2_le]⟩
    · exact ⟨by positivity, by linarith only [t3_le]⟩
    · exact ⟨by linarith only [hcs01.1], by linarith only [t4_le]⟩
    · exact ⟨by linarith only [hcs01.2], by linarith only [t5_le]⟩
    · exact ⟨by linarith only [hcs23.1], by linarith only [t6_le]⟩
    · exact ⟨by linarith only [hcs23.2], by linarith only [t7_le]⟩
    · exact ⟨unit_prod_nn hx00.1 hx02.1, by linarith only [t8_le]⟩
    · exact ⟨unit_cross_nn hx00.1 hx00.2 hx03.1 hx03.2, by linarith only [t9_le]⟩
    · exact ⟨unit_cross_nn hx01.1 hx01.2 hx02.1 hx02.2, by linarith only [t10_le]⟩
    · exact ⟨unit_prod_nn hx01.1 hx03.1, by linarith only [t11_le]⟩
  have hmax_ex : ∃ h ∈ highEdges, (21 : ℝ) / 20 ≤ zReal h x := by
    by_contra hno
    have hlt_all : ∀ e ∈ highEdges, zReal e x < 21 / 20 := fun e he =>
      lt_of_not_ge fun hge => hno ⟨e, he, hge⟩
    have h0 := hlt_all 0 (by simp [highEdges]); have h4 := hlt_all 4 (by simp [highEdges])
    have h6 := hlt_all 6 (by simp [highEdges]); have h8 := hlt_all 8 (by simp [highEdges])
    have h11 := hlt_all 11 (by simp [highEdges])
    simp only [zReal] at h0 h4 h6 h8 h11
    have b00 : 2 * x 0 ^ 2 - 1 < 2 / 5 := by linarith only [h0]
    have b01 : 2 * x 1 ^ 2 - 1 < 2 / 5 := by
      have hsq : x 1 ^ 2 ≤ x 0 ^ 2 := pow_le_pow_left₀ hx01.1 hba 2
      linarith only [b00, hsq]
    have b02 : 2 * x 2 ^ 2 - 1 < 2 / 5 := by
      have hsq : x 2 ^ 2 ≤ x 0 ^ 2 := pow_le_pow_left₀ hx02.1 (le_trans hcd hda) 2
      linarith only [b00, hsq]
    have b03 : 2 * x 3 ^ 2 - 1 < 2 / 5 := by
      have hsq : x 3 ^ 2 ≤ x 0 ^ 2 := pow_le_pow_left₀ hx03.1 hda 2
      linarith only [b00, hsq]
    have b04 : rimRadius (x 0) * rimRadius (x 1) - x 0 * x 1 < 2 / 5 := by linarith only [h4]
    have b05 : -(rimRadius (x 0) * rimRadius (x 1)) - x 0 * x 1 < 2 / 5 := by
      have hr : 0 ≤ rimRadius (x 0) * rimRadius (x 1) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hx : 0 ≤ x 0 * x 1 := mul_nonneg hx00.1 hx01.1
      linarith only [hr, hx]
    have b06 : rimRadius (x 2) * rimRadius (x 3) - x 2 * x 3 < 2 / 5 := by linarith only [h6]
    have b07 : -(rimRadius (x 2) * rimRadius (x 3)) - x 2 * x 3 < 2 / 5 := by
      have hr : 0 ≤ rimRadius (x 2) * rimRadius (x 3) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hx : 0 ≤ x 2 * x 3 := mul_nonneg hx02.1 hx03.1
      linarith only [hr, hx]
    have b08 : x 0 * x 2 < 2 / 5 := by linarith only [h8]
    have b09 : -(x 0 * x 3) < 2 / 5 := by
      have hx : 0 ≤ x 0 * x 3 := mul_nonneg hx00.1 hx03.1
      linarith only [hx]
    have b10 : -(x 1 * x 2) < 2 / 5 := by
      have hx : 0 ≤ x 1 * x 2 := mul_nonneg hx01.1 hx02.1
      linarith only [hx]
    have b11 : x 1 * x 3 < 2 / 5 := by linarith only [h11]
    have hpair_lt : ∀ i j : Fin 8, i < j → ⟪signedHeights (x 0) (x 1) (x 2) (x 3) i, signedHeights (x 0) (x 1) (x 2) (x 3) j⟫ < 2 / 5 :=
      signedHeights_all_pairs_lt x b00 b01 b02 b03 b04 b05 b06 b07 b08 b09 b10 b11 hr0 hr1 hr2 hr3
    exact absurd (lt_of_le_of_lt hDot (maxDot_lt_of_all hpair_lt)) (lt_irrefl _)
  exact ⟨hbounds, hmax_ex,
    lat_bound hx00.1 hx00.2 hx01.1 hx01.2 t4_le,
    lat_bound hx03.1 hx03.2 hx02.1 hx02.2 (by rw [mul_comm (rimRadius (x 3)), mul_comm (x 3)]; exact t6_le)⟩

lemma moment_signedHeights (hM701 : M701) {x : Fin 4 → ℝ} (hx : Dom x) :
    let X := signedHeights (x 0) (x 1) (x 2) (x 3)
    moment X 1 + 4 + (moment X 2 - 20 / 3) =
      2 * (x 0 - x 1 + x 2 - x 3) ^ 2 +
      3 * ((x 0 ^ 2 + x 1 ^ 2) + (x 2 ^ 2 + x 3 ^ 2) - 4 / 3) ^ 2 +
      ((x 0 ^ 2 + x 1 ^ 2) - (x 2 ^ 2 + x 3 ^ 2)) ^ 2 := by
  rcases hx with ⟨hb0, hba, hc0, hcd, hda, ha, _, _⟩
  have h1 := hM701.1 (x 0) (-x 1) (x 2) (-x 3)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  change moment (signedHeights (x 0) (x 1) (x 2) (x 3)) 1 + 4 = _ ∧
         moment (signedHeights (x 0) (x 1) (x 2) (x 3)) 2 = _ at h1
  dsimp only
  rw [h1.1, h1.2]
  ring

lemma rimRadius_hasDerivAt {u : ℝ} (hu : |u| < 1) :
    HasDerivAt rimRadius (-u / rimRadius u) u := by
  have hpos : 0 < 1 - u ^ 2 := by nlinarith [abs_lt.mp hu]
  have hsq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * u) u := by
    have h1 := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u).neg
    convert h1 using 1
    ring
  have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp u hsq
  have hsq_pos : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  show HasDerivAt (Real.sqrt ∘ fun t : ℝ => 1 - t ^ 2) (-u / rimRadius u) u
  convert h2 using 1
  unfold rimRadius
  field_simp [hsq_pos]

lemma hasDerivAt_proj (i j : Fin 4) (y : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => Function.update y i t j) (if j = i then 1 else 0) (y i) := by
  by_cases hji : j = i
  · subst hji
    convert hasDerivAt_id (y j) using 1
    · ext t; simp [Function.update_self]
    · simp
  · simp [hji, Function.update_of_ne]
    exact hasDerivAt_const _ _

private lemma hasDerivAt_rimCoord (i j : Fin 4) (y : Fin 4 → ℝ) (hj : |y j| < 1) :
    HasDerivAt (fun t => rimRadius (Function.update y i t j))
      (if j = i then -y j / rimRadius (y j) else 0) (y i) := by
  by_cases hji : j = i
  · subst hji
    have hd := (rimRadius_hasDerivAt hj).comp (y j) (hasDerivAt_id (y j))
    convert hd using 1
    · ext t; simp [Function.update_self]
    · simp
  · simp [hji, Function.update_of_ne]
    exact hasDerivAt_const _ _

private lemma hasDerivAt_rimPair (a b : Fin 4) (hab : a ≠ b) (s : ℝ) (i : Fin 4) (y : Fin 4 → ℝ)
    (hy : ∀ q, |y q| < 1) :
    HasDerivAt (fun t => (3 / 4 : ℝ) * (1 - Function.update y i t a * Function.update y i t b +
        s * rimRadius (Function.update y i t a) * rimRadius (Function.update y i t b)))
      (if i = a then (3 / 4 : ℝ) * (-y b - s * y a * rimRadius (y b) / rimRadius (y a))
       else if i = b then (3 / 4 : ℝ) * (-y a - s * y b * rimRadius (y a) / rimRadius (y b))
       else 0) (y i) := by
  have da := hasDerivAt_proj i a y
  have db := hasDerivAt_proj i b y
  have dra := hasDerivAt_rimCoord i a y (hy a)
  have drb := hasDerivAt_rimCoord i b y (hy b)
  have hp1 := da.mul db
  have hp2 := (dra.const_mul s).mul drb
  have hsum := ((hasDerivAt_const (y i) (1 : ℝ)).sub hp1).add hp2
  convert hsum.const_mul (3 / 4 : ℝ) using 1
  by_cases hia : i = a <;> by_cases hib : i = b
  · exfalso; exact hab (hia.symm.trans hib)
  · subst hia
    have hab' : b ≠ i := hab.symm
    simp only [ite_true, hab, hab', ite_false, Function.update_of_ne hab', Function.update_self]
    ring
  · subst hib
    simp only [hia, hab, ite_false, ite_true, Function.update_of_ne hab, Function.update_self]
    ring
  · have hia' : a ≠ i := Ne.symm hia
    have hib' : b ≠ i := Ne.symm hib
    simp only [hia, hib, hia', hib', ite_false, Function.update_of_ne hia', Function.update_of_ne hib']
    ring

private lemma hasDerivAt_crossPair (a b : Fin 4) (hab : a ≠ b) (s : ℝ) (i : Fin 4) (y : Fin 4 → ℝ) :
    HasDerivAt (fun t => (3 / 4 : ℝ) * (1 + s * Function.update y i t a * Function.update y i t b))
      (if i = a then (3 / 4 : ℝ) * (s * y b) else if i = b then (3 / 4 : ℝ) * (s * y a) else 0) (y i) := by
  have da := hasDerivAt_proj i a y
  have db := hasDerivAt_proj i b y
  have hsum := (hasDerivAt_const (y i) (1 : ℝ)).add ((da.const_mul s).mul db)
  convert hsum.const_mul (3 / 4 : ℝ) using 1
  by_cases hia : i = a <;> by_cases hib : i = b
  · exfalso; exact hab (hia.symm.trans hib)
  · subst hia; simp only [ite_true, hab, hab.symm, ite_false, Function.update_of_ne hab.symm, Function.update_self]; ring
  · subst hib; simp only [hia, hab, ite_false, ite_true, Function.update_of_ne hab, Function.update_self]; ring
  · simp only [hia, hib, Ne.symm hia, Ne.symm hib, ite_false, Function.update_of_ne (Ne.symm hia), Function.update_of_ne (Ne.symm hib)]; ring

lemma hasDerivAt_zReal (e : ℕ) (he : e < 12) (i : Fin 4) (y : Fin 4 → ℝ) (hy : ∀ q, |y q| < 1) :
    HasDerivAt (fun t => zReal e (Function.update y i t)) (gReal e i y) (y i) := by
  have hdiag : ∀ k : Fin 4, HasDerivAt (fun t => (3 / 2 : ℝ) * Function.update y i t k ^ 2)
      (if i = k then 3 * y k else 0) (y i) := by
    intro k
    have dp := hasDerivAt_proj i k y
    convert ((dp.pow 2).const_mul (3 / 2 : ℝ)) using 1
    by_cases hik : i = k
    · subst hik; simp [Function.update_self]; ring
    · simp [hik, Ne.symm hik]
  interval_cases e
  · fin_cases i <;> convert hdiag 0 using 1 <;> simp [zReal, gReal] <;> try ring
  · fin_cases i <;> convert hdiag 1 using 1 <;> simp [zReal, gReal] <;> try ring
  · fin_cases i <;> convert hdiag 2 using 1 <;> simp [zReal, gReal] <;> try ring
  · fin_cases i <;> convert hdiag 3 using 1 <;> simp [zReal, gReal] <;> try ring
  · convert hasDerivAt_rimPair 0 1 (by decide) 1 i y hy using 1
    · ext t; simp [zReal]
    · fin_cases i <;> simp [gReal] <;> ring
  · convert hasDerivAt_rimPair 0 1 (by decide) (-1) i y hy using 1
    · ext t; simp [zReal]; ring
    · fin_cases i <;> simp [gReal] <;> ring
  · convert hasDerivAt_rimPair 3 2 (by decide) 1 i y hy using 1
    · ext t; simp [zReal]
    · fin_cases i <;> simp [gReal] <;> ring
  · convert hasDerivAt_rimPair 3 2 (by decide) (-1) i y hy using 1
    · ext t; simp [zReal]; ring
    · fin_cases i <;> simp [gReal] <;> ring
  · convert hasDerivAt_crossPair 0 2 (by decide) 1 i y using 1
    · ext t; simp [zReal]
    · fin_cases i <;> simp [gReal] <;> ring
  · convert hasDerivAt_crossPair 0 3 (by decide) (-1) i y using 1
    · ext t; simp [zReal]; ring
    · fin_cases i <;> simp [gReal] <;> ring
  · convert hasDerivAt_crossPair 1 2 (by decide) (-1) i y using 1
    · ext t; simp [zReal]; ring
    · fin_cases i <;> simp [gReal] <;> ring
  · convert hasDerivAt_crossPair 1 3 (by decide) 1 i y using 1
    · ext t; simp [zReal]
    · fin_cases i <;> simp [gReal] <;> ring

lemma axis_mvt {f f' : ℝ → ℝ} {l u m x G : ℝ}
    (hl : l ≤ m) (hu : m ≤ u) (hx : x ∈ Set.Icc l u)
    (hd : ∀ t ∈ Set.Icc l u, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Set.Icc l u, |f' t| ≤ G) :
    |f x - f m| ≤ G * |x - m| := by
  rcases lt_trichotomy m x with hlt | rfl | hgt
  · have hd_on : ContinuousOn f (Set.Icc m x) := fun t ht =>
      (hd t ⟨le_trans hl ht.1, le_trans ht.2 hx.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := _root_.exists_hasDerivAt_eq_slope f f' hlt hd_on
      (fun t ht => hd t ⟨le_trans hl (le_of_lt ht.1), le_trans (le_of_lt ht.2) hx.2⟩)
    have hc_in : c ∈ Set.Icc l u := ⟨le_trans hl hc.1.le, le_trans hc.2.le hx.2⟩
    have hdiff : f x - f m = f' c * (x - m) := by
      have hne : x - m ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [hslope]; field_simp [hne]
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb c hc_in) (abs_nonneg _)
  · simp
  · have hd_on : ContinuousOn f (Set.Icc x m) := fun t ht =>
      (hd t ⟨le_trans hx.1 ht.1, le_trans ht.2 hu⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := _root_.exists_hasDerivAt_eq_slope f f' hgt hd_on
      (fun t ht => hd t ⟨le_trans hx.1 (le_of_lt ht.1), le_trans (le_of_lt ht.2) hu⟩)
    have hc_in : c ∈ Set.Icc l u := ⟨le_trans hx.1 hc.1.le, le_trans hc.2.le hu⟩
    have hdiff : f x - f m = f' c * (x - m) := by
      have hne : m - x ≠ 0 := sub_ne_zero.mpr hgt.ne'
      have heq : f m - f x = f' c * (m - x) := by rw [hslope]; field_simp [hne]
      linarith
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb c hc_in) (abs_nonneg _)

lemma pow_tangent {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) (k : ℕ) (hk : 1 ≤ k) :
    (1 - (k : ℝ)) * u ^ k + (k : ℝ) * u ^ (k - 1) * z ≤ z ^ k := by
  have husq : u * u ^ (k - 1) = u ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ k) ((k : ℝ) * t ^ (k - 1)) t :=
    fun t => hasDerivAt_pow k t
  rcases lt_trichotomy u z with hlt | rfl | hgt
  · have hd_on : ContinuousOn (fun s : ℝ => s ^ k) (Set.Icc u z) :=
      (continuous_pow k).continuousOn
    obtain ⟨c, hc, hslope⟩ := _root_.exists_hasDerivAt_eq_slope (fun s : ℝ => s ^ k)
      (fun t => (k : ℝ) * t ^ (k - 1)) hlt hd_on (fun t _ => hp t)
    have hdiff : z ^ k - u ^ k = (k : ℝ) * c ^ (k - 1) * (z - u) := by
      have hne : z - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [hslope]; field_simp [hne]
    have hpow_le : u ^ (k - 1) ≤ c ^ (k - 1) := pow_le_pow_left₀ hu hc.1.le (k - 1)
    have hm : (k : ℝ) * u ^ (k - 1) * (z - u) ≤ (k : ℝ) * c ^ (k - 1) * (z - u) := by
      gcongr
    have hrel : (1 - (k : ℝ)) * u ^ k + (k : ℝ) * u ^ (k - 1) * z =
        u ^ k + (k : ℝ) * u ^ (k - 1) * (z - u) := by
      calc (1 - (k : ℝ)) * u ^ k + (k : ℝ) * u ^ (k - 1) * z
          = u ^ k - (k : ℝ) * (u * u ^ (k - 1)) + (k : ℝ) * u ^ (k - 1) * z := by rw [husq]; ring
        _ = u ^ k + (k : ℝ) * u ^ (k - 1) * (z - u) := by ring
    linarith [hdiff, hm, hrel]
  · calc (1 - (k : ℝ)) * u ^ k + (k : ℝ) * u ^ (k - 1) * u
        = (1 - (k : ℝ)) * u ^ k + (k : ℝ) * (u * u ^ (k - 1)) := by ring
      _ = u ^ k := by rw [husq]; ring
      _ ≤ u ^ k := le_rfl
  · have hd_on : ContinuousOn (fun s : ℝ => s ^ k) (Set.Icc z u) :=
      (continuous_pow k).continuousOn
    obtain ⟨c, hc, hslope⟩ := _root_.exists_hasDerivAt_eq_slope (fun s : ℝ => s ^ k)
      (fun t => (k : ℝ) * t ^ (k - 1)) hgt hd_on (fun t _ => hp t)
    have hdiff : u ^ k - z ^ k = (k : ℝ) * c ^ (k - 1) * (u - z) := by
      have hne : u - z ≠ 0 := sub_ne_zero.mpr hgt.ne'
      rw [hslope]; field_simp [hne]
    have hpow_le : c ^ (k - 1) ≤ u ^ (k - 1) := pow_le_pow_left₀ (le_trans hz hc.1.le) hc.2.le (k - 1)
    have hm : (k : ℝ) * c ^ (k - 1) * (u - z) ≤ (k : ℝ) * u ^ (k - 1) * (u - z) := by
      gcongr
    have hrel : (1 - (k : ℝ)) * u ^ k + (k : ℝ) * u ^ (k - 1) * z =
        u ^ k - (k : ℝ) * u ^ (k - 1) * (u - z) := by
      calc (1 - (k : ℝ)) * u ^ k + (k : ℝ) * u ^ (k - 1) * z
          = u ^ k - (k : ℝ) * (u * u ^ (k - 1)) + (k : ℝ) * u ^ (k - 1) * z := by rw [husq]; ring
        _ = u ^ k - (k : ℝ) * u ^ (k - 1) * (u - z) := by ring
    linarith [hdiff, hm, hrel]

structure Box4 where
  b0 : IV
  b1 : IV
  b2 : IV
  b3 : IV
  deriving DecidableEq, Repr

def Box4.get (B : Box4) : Fin 4 → IV
  | 0 => B.b0
  | 1 => B.b1
  | 2 => B.b2
  | 3 => B.b3

def InBox4 (B : Box4) (x : Fin 4 → ℝ) : Prop :=
  InIV B.b0 (x 0) ∧ InIV B.b1 (x 1) ∧ InIV B.b2 (x 2) ∧ InIV B.b3 (x 3)

lemma inBox4_get {B : Box4} {x : Fin 4 → ℝ} (hx : InBox4 B x) (i : Fin 4) :
    InIV (B.get i) (x i) := by
  fin_cases i
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2.1
  · exact hx.2.2.2

def startBox4 : Box4 := ⟨⟨0, aMaxVal⟩, ⟨0, aMaxVal⟩, ⟨0, aMaxVal⟩, ⟨0, aMaxVal⟩⟩

def clamp4 (B : Box4) : Box4 :=
  let b1h := min B.b1.h B.b0.h
  let b3h := min B.b3.h B.b0.h
  let b2h := min B.b2.h b3h
  let b0l := max B.b0.l (max B.b1.l B.b3.l)
  let b3l := max B.b3.l B.b2.l
  ⟨⟨b0l, B.b0.h⟩, ⟨B.b1.l, b1h⟩, ⟨B.b2.l, b2h⟩, ⟨b3l, b3h⟩⟩

lemma inBox4_clamp4 {B : Box4} {x : Fin 4 → ℝ} (hx : InBox4 B x) (hdom : Dom x) :
    InBox4 (clamp4 B) x := by
  rcases hdom with ⟨hb0, hba, hc0, hcd, hda, ha, _, _⟩
  have hs := S_posR
  have hbaS : (S_val : ℝ) * x 1 ≤ (S_val : ℝ) * x 0 := mul_le_mul_of_nonneg_left hba hs.le
  have hdaS : (S_val : ℝ) * x 3 ≤ (S_val : ℝ) * x 0 := mul_le_mul_of_nonneg_left hda hs.le
  have hcdS : (S_val : ℝ) * x 2 ≤ (S_val : ℝ) * x 3 := mul_le_mul_of_nonneg_left hcd hs.le
  unfold clamp4 InBox4 InIV at *
  dsimp only
  push_cast
  refine ⟨⟨max_le hx.1.1 (max_le (le_trans hx.2.1.1 hbaS) (le_trans hx.2.2.2.1 hdaS)), hx.1.2⟩,
          ⟨hx.2.1.1, le_min hx.2.1.2 (le_trans hbaS hx.1.2)⟩,
          ⟨hx.2.2.1.1, le_min hx.2.2.1.2 (le_trans hcdS (le_min hx.2.2.2.2 (le_trans hdaS hx.1.2)))⟩,
          ⟨max_le hx.2.2.2.1 (le_trans hx.2.2.1.1 hcdS), le_min hx.2.2.2.2 (le_trans hdaS hx.1.2)⟩⟩

def boxNonEmpty (B : Box4) : Bool :=
  B.b0.l ≤ B.b0.h && B.b1.l ≤ B.b1.h && B.b2.l ≤ B.b2.h && B.b3.l ≤ B.b3.h

def boxInRange (B : Box4) : Bool :=
  0 ≤ B.b0.l && B.b0.h ≤ aMaxVal &&
  0 ≤ B.b1.l && B.b1.h ≤ aMaxVal &&
  0 ≤ B.b2.l && B.b2.h ≤ aMaxVal &&
  0 ≤ B.b3.l && B.b3.h ≤ aMaxVal

lemma inBox4_nonEmpty {B : Box4} {x : Fin 4 → ℝ} (hx : InBox4 B x) : boxNonEmpty B = true := by
  unfold boxNonEmpty
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨by exact_mod_cast le_trans hx.1.1 hx.1.2, by exact_mod_cast le_trans hx.2.1.1 hx.2.1.2⟩,
          by exact_mod_cast le_trans hx.2.2.1.1 hx.2.2.1.2⟩,
          by exact_mod_cast le_trans hx.2.2.2.1 hx.2.2.2.2⟩

lemma abs_lt_one_of_range {B : Box4} (hr : boxInRange B = true) {y : Fin 4 → ℝ} (hy : InBox4 B y) :
    ∀ q : Fin 4, |y q| < 1 := by
  unfold boxInRange at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with ⟨⟨⟨⟨⟨⟨⟨h0l, h0h⟩, h1l⟩, h1h⟩, h2l⟩, h2h⟩, h3l⟩, h3h⟩
  intro q; fin_cases q
  · exact abs_lt_one_of_le_aMax (inIV_mono ⟨h0l, h0h⟩ hy.1)
  · exact abs_lt_one_of_le_aMax (inIV_mono ⟨h1l, h1h⟩ hy.2.1)
  · exact abs_lt_one_of_le_aMax (inIV_mono ⟨h2l, h2h⟩ hy.2.2.1)
  · exact abs_lt_one_of_le_aMax (inIV_mono ⟨h3l, h3h⟩ hy.2.2.2)

def getZIV (B : Box4) : List IV :=
  let s0 := ivSq B.b0; let s1 := ivSq B.b1; let s2 := ivSq B.b2; let s3 := ivSq B.b3
  let r0 := ivSqrt (ivSub (ivZ 1) s0)
  let r1 := ivSqrt (ivSub (ivZ 1) s1)
  let r2 := ivSqrt (ivSub (ivZ 1) s2)
  let r3 := ivSqrt (ivSub (ivZ 1) s3)
  let z0 := ivMul halfThreeIV s0
  let z1 := ivMul halfThreeIV s1
  let z2 := ivMul halfThreeIV s2
  let z3 := ivMul halfThreeIV s3
  let p01 := ivSub (ivZ 1) (ivMul B.b0 B.b1); let rr01 := ivMul r0 r1
  let z4 := ivMul scaleIV (ivAdd p01 rr01)
  let z5 := ivMul scaleIV (ivSub p01 rr01)
  let p32 := ivSub (ivZ 1) (ivMul B.b3 B.b2); let rr32 := ivMul r3 r2
  let z6 := ivMul scaleIV (ivAdd p32 rr32)
  let z7 := ivMul scaleIV (ivSub p32 rr32)
  let z8 := ivMul scaleIV (ivAdd (ivZ 1) (ivMul B.b0 B.b2))
  let z9 := ivMul scaleIV (ivSub (ivZ 1) (ivMul B.b0 B.b3))
  let z10 := ivMul scaleIV (ivSub (ivZ 1) (ivMul B.b1 B.b2))
  let z11 := ivMul scaleIV (ivAdd (ivZ 1) (ivMul B.b1 B.b3))
  [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11]

lemma inIV_getZIV {B : Box4} {x : Fin 4 → ℝ} (hr : boxInRange B = true) (hx : InBox4 B x) :
    List.Forall₂ InIV (getZIV B) (zListR x) := by
  have hlt := abs_lt_one_of_range hr hx
  have hp : ∀ i : Fin 4, 0 ≤ 1 - (x i) ^ 2 := fun i => by
    have := abs_lt.mp (hlt i); nlinarith
  have hs0 := inIV_sq hx.1; have hs1 := inIV_sq hx.2.1
  have hs2 := inIV_sq hx.2.2.1; have hs3 := inIV_sq hx.2.2.2
  have hr0 := inIV_sqrt (inIV_sub (inIV_z 1) hs0) (hp 0)
  have hr1 := inIV_sqrt (inIV_sub (inIV_z 1) hs1) (hp 1)
  have hr2 := inIV_sqrt (inIV_sub (inIV_z 1) hs2) (hp 2)
  have hr3 := inIV_sqrt (inIV_sub (inIV_z 1) hs3) (hp 3)
  have h32 : InIV halfThreeIV (3 / 2 : ℝ) := inIV_rat 3 2 (by decide)
  have h34 : InIV scaleIV (3 / 4 : ℝ) := inIV_rat 3 4 (by decide)
  unfold getZIV zListR
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, zReal]
  repeat' apply List.Forall₂.cons
  · exact inIV_mul h32 hs0
  · exact inIV_mul h32 hs1
  · exact inIV_mul h32 hs2
  · exact inIV_mul h32 hs3
  · exact inIV_mul h34 (inIV_add (inIV_sub (inIV_z 1) (inIV_mul hx.1 hx.2.1)) (inIV_mul hr0 hr1))
  · exact inIV_mul h34 (inIV_sub (inIV_sub (inIV_z 1) (inIV_mul hx.1 hx.2.1)) (inIV_mul hr0 hr1))
  · exact inIV_mul h34 (inIV_add (inIV_sub (inIV_z 1) (inIV_mul hx.2.2.2 hx.2.2.1)) (inIV_mul hr3 hr2))
  · exact inIV_mul h34 (inIV_sub (inIV_sub (inIV_z 1) (inIV_mul hx.2.2.2 hx.2.2.1)) (inIV_mul hr3 hr2))
  · exact inIV_mul h34 (inIV_add (inIV_z 1) (inIV_mul hx.1 hx.2.2.1))
  · exact inIV_mul h34 (inIV_sub (inIV_z 1) (inIV_mul hx.1 hx.2.2.2))
  · exact inIV_mul h34 (inIV_sub (inIV_z 1) (inIV_mul hx.2.1 hx.2.2.1))
  · exact inIV_mul h34 (inIV_add (inIV_z 1) (inIV_mul hx.2.1 hx.2.2.2))
  · exact List.Forall₂.nil

def getGCols (B : Box4) : List IV × List IV × List IV × List IV :=
  let r0 := ivSqrt (ivSub (ivZ 1) (ivSq B.b0))
  let r1 := ivSqrt (ivSub (ivZ 1) (ivSq B.b1))
  let r2 := ivSqrt (ivSub (ivZ 1) (ivSq B.b2))
  let r3 := ivSqrt (ivSub (ivZ 1) (ivSq B.b3))
  let z0 := ivC 0
  let s3 := ivZ 3
  let g40 := ivMul scaleIV (ivSub (ivNeg B.b1) (ivDivPos (ivMul B.b0 r1) r0))
  let g41 := ivMul scaleIV (ivSub (ivNeg B.b0) (ivDivPos (ivMul B.b1 r0) r1))
  let g50 := ivMul scaleIV (ivAdd (ivNeg B.b1) (ivDivPos (ivMul B.b0 r1) r0))
  let g51 := ivMul scaleIV (ivAdd (ivNeg B.b0) (ivDivPos (ivMul B.b1 r0) r1))
  let g63 := ivMul scaleIV (ivSub (ivNeg B.b2) (ivDivPos (ivMul B.b3 r2) r3))
  let g62 := ivMul scaleIV (ivSub (ivNeg B.b3) (ivDivPos (ivMul B.b2 r3) r2))
  let g73 := ivMul scaleIV (ivAdd (ivNeg B.b2) (ivDivPos (ivMul B.b3 r2) r3))
  let g72 := ivMul scaleIV (ivAdd (ivNeg B.b3) (ivDivPos (ivMul B.b2 r3) r2))
  let g80 := ivMul scaleIV B.b2
  let g82 := ivMul scaleIV B.b0
  let g90 := ivNeg (ivMul scaleIV B.b3)
  let g93 := ivNeg (ivMul scaleIV B.b0)
  let g101 := ivNeg (ivMul scaleIV B.b2)
  let g102 := ivNeg (ivMul scaleIV B.b1)
  let g111 := ivMul scaleIV B.b3
  let g113 := ivMul scaleIV B.b1
  let c0 := [ivMul s3 B.b0, z0, z0, z0, g40, g50, z0, z0, g80, g90, z0, z0]
  let c1 := [z0, ivMul s3 B.b1, z0, z0, g41, g51, z0, z0, z0, z0, g101, g111]
  let c2 := [z0, z0, ivMul s3 B.b2, z0, z0, z0, g62, g72, g82, z0, g102, z0]
  let c3 := [z0, z0, z0, ivMul s3 B.b3, z0, z0, g63, g73, z0, g93, z0, g113]
  (c0, c1, c2, c3)

def getGColsSafe (B : Box4) : Bool :=
  let r0 := ivSqrt (ivSub (ivZ 1) (ivSq B.b0))
  let r1 := ivSqrt (ivSub (ivZ 1) (ivSq B.b1))
  let r2 := ivSqrt (ivSub (ivZ 1) (ivSq B.b2))
  let r3 := ivSqrt (ivSub (ivZ 1) (ivSq B.b3))
  0 < r0.l && 0 < r1.l && 0 < r2.l && 0 < r3.l

lemma inIV_getGCols {B : Box4} {x : Fin 4 → ℝ} (hr : boxInRange B = true)
    (hsafe : getGColsSafe B = true) (hx : InBox4 B x) :
    List.Forall₂ InIV (getGCols B).1 (gColR 0 x) ∧
    List.Forall₂ InIV (getGCols B).2.1 (gColR 1 x) ∧
    List.Forall₂ InIV (getGCols B).2.2.1 (gColR 2 x) ∧
    List.Forall₂ InIV (getGCols B).2.2.2 (gColR 3 x) := by
  have hlt := abs_lt_one_of_range hr hx
  have hp : ∀ i : Fin 4, 0 ≤ 1 - (x i) ^ 2 := fun i => by
    have := abs_lt.mp (hlt i); nlinarith
  have hr0 := inIV_sqrt (inIV_sub (inIV_z 1) (inIV_sq hx.1)) (hp 0)
  have hr1 := inIV_sqrt (inIV_sub (inIV_z 1) (inIV_sq hx.2.1)) (hp 1)
  have hr2 := inIV_sqrt (inIV_sub (inIV_z 1) (inIV_sq hx.2.2.1)) (hp 2)
  have hr3 := inIV_sqrt (inIV_sub (inIV_z 1) (inIV_sq hx.2.2.2)) (hp 3)
  unfold getGColsSafe at hsafe
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe
  rcases hsafe with ⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩
  have h34 : InIV scaleIV (3 / 4 : ℝ) := inIV_rat 3 4 (by decide)
  have hz : InIV (ivC 0) 0 := inIV_c 0 0 (by ring)
  unfold getGCols gColR
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] by decide];
     simp only [List.map_cons, List.map_nil, gReal, rimRadius];
     repeat' apply List.Forall₂.cons)
  · convert inIV_mul (inIV_z 3) hx.1 using 1
  · exact hz
  · exact hz
  · exact hz
  · convert inIV_mul h34 (inIV_sub (inIV_neg hx.2.1) (inIV_divPos (inIV_mul hx.1 hr1) hr0 hl0)) using 1; try ring
  · convert inIV_mul h34 (inIV_add (inIV_neg hx.2.1) (inIV_divPos (inIV_mul hx.1 hr1) hr0 hl0)) using 1; try ring
  · exact hz
  · exact hz
  · convert inIV_mul h34 hx.2.2.1 using 1; try ring
  · convert inIV_neg (inIV_mul h34 hx.2.2.2) using 1; try ring
  · exact hz
  · exact hz
  · exact List.Forall₂.nil
  · exact hz
  · convert inIV_mul (inIV_z 3) hx.2.1 using 1
  · exact hz
  · exact hz
  · convert inIV_mul h34 (inIV_sub (inIV_neg hx.1) (inIV_divPos (inIV_mul hx.2.1 hr0) hr1 hl1)) using 1; try ring
  · convert inIV_mul h34 (inIV_add (inIV_neg hx.1) (inIV_divPos (inIV_mul hx.2.1 hr0) hr1 hl1)) using 1; try ring
  · exact hz
  · exact hz
  · exact hz
  · exact hz
  · convert inIV_neg (inIV_mul h34 hx.2.2.1) using 1; try ring
  · convert inIV_mul h34 hx.2.2.2 using 1; try ring
  · exact List.Forall₂.nil
  · exact hz
  · exact hz
  · convert inIV_mul (inIV_z 3) hx.2.2.1 using 1
  · exact hz
  · exact hz
  · exact hz
  · convert inIV_mul h34 (inIV_sub (inIV_neg hx.2.2.2) (inIV_divPos (inIV_mul hx.2.2.1 hr3) hr2 hl2)) using 1; try ring
  · convert inIV_mul h34 (inIV_add (inIV_neg hx.2.2.2) (inIV_divPos (inIV_mul hx.2.2.1 hr3) hr2 hl2)) using 1; try ring
  · convert inIV_mul h34 hx.1 using 1; try ring
  · exact hz
  · convert inIV_neg (inIV_mul h34 hx.2.1) using 1; try ring
  · exact hz
  · exact List.Forall₂.nil
  · exact hz
  · exact hz
  · exact hz
  · convert inIV_mul (inIV_z 3) hx.2.2.2 using 1
  · exact hz
  · exact hz
  · convert inIV_mul h34 (inIV_sub (inIV_neg hx.2.2.1) (inIV_divPos (inIV_mul hx.2.2.2 hr2) hr3 hl3)) using 1; try ring
  · convert inIV_mul h34 (inIV_add (inIV_neg hx.2.2.1) (inIV_divPos (inIV_mul hx.2.2.2 hr2) hr3 hl3)) using 1; try ring
  · exact hz
  · convert inIV_neg (inIV_mul h34 hx.1) using 1; try ring
  · exact hz
  · exact inIV_mul h34 hx.2.1
  · exact List.Forall₂.nil

def m701Violated (u v : IV) : Bool :=
  let diff := ivSub u v
  let minD := if diff.l ≤ 0 && 0 ≤ diff.h then ivC 0 else ivSq diff
  let lhs := ivAdd m701cIV (ivMul m701kIV minD)
  let rhs := ivAdd (ivSq u) (ivSq v)
  rhs.h < lhs.l

lemma m701Violated_false {u v : IV} {ur vr : ℝ} (hu : InIV u ur) (hv : InIV v vr)
    (hlat : 79 / 200 + 121 / 321 * (ur - vr) ^ 2 ≤ ur ^ 2 + vr ^ 2)
    (hviol : m701Violated u v = true) : False := by
  unfold m701Violated at hviol
  dsimp only at hviol
  have hdiff := inIV_sub hu hv
  have hmin_iv : InIV (if (ivSub u v).l ≤ 0 && 0 ≤ (ivSub u v).h then ivC 0 else ivSq (ivSub u v))
      (if (ivSub u v).l ≤ 0 && 0 ≤ (ivSub u v).h then 0 else (ur - vr) ^ 2) := by
    split_ifs
    · exact inIV_c 0 0 (by ring)
    · exact inIV_sq hdiff
  have hlhs := inIV_add (inIV_rat 79 200 (by decide)) (inIV_mul (inIV_rat 121 321 (by decide)) hmin_iv)
  push_cast at hlhs
  have hrhs := inIV_add (inIV_sq hu) (inIV_sq hv)
  have hcm : 79 / 200 + 121 / 321 * (if (ivSub u v).l ≤ 0 && 0 ≤ (ivSub u v).h then 0 else (ur - vr) ^ 2) ≤
      79 / 200 + 121 / 321 * (ur - vr) ^ 2 := by
    split_ifs
    · have : 0 ≤ (ur - vr) ^ 2 := sq_nonneg _; linarith
    · exact le_rfl
  have hlt : ((ivAdd (ivSq u) (ivSq v)).h : ℝ) <
      ((ivAdd m701cIV (ivMul m701kIV (if (ivSub u v).l ≤ 0 && 0 ≤ (ivSub u v).h then ivC 0 else ivSq (ivSub u v)))).l : ℝ) := by
    exact_mod_cast (decide_eq_true_eq.mp hviol)
  have hlhs1 : ((ivAdd m701cIV (ivMul m701kIV (if (ivSub u v).l ≤ 0 && 0 ≤ (ivSub u v).h then ivC 0 else ivSq (ivSub u v)))).l : ℝ) ≤
      (S_val : ℝ) * (79 / 200 + 121 / 321 * (if (ivSub u v).l ≤ 0 && 0 ≤ (ivSub u v).h then 0 else (ur - vr) ^ 2)) := by
    simpa [mul_add, m701cIV, m701kIV] using hlhs.1
  have hs_le : (S_val : ℝ) * (79 / 200 + 121 / 321 * (if (ivSub u v).l ≤ 0 && 0 ≤ (ivSub u v).h then 0 else (ur - vr) ^ 2)) ≤
      (S_val : ℝ) * (ur ^ 2 + vr ^ 2) :=
    mul_le_mul_of_nonneg_left (le_trans hcm hlat) S_posR.le
  linarith [hlhs1, hrhs.2, hs_le, hlt]

private lemma list_getD_eq_getElem {α : Type*} : ∀ (l : List α) (d : α) (i : ℕ) (h : i < l.length), l.getD i d = l[i]'h
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, d, n + 1, h => list_getD_eq_getElem xs d n (Nat.lt_of_succ_lt_succ h)

private lemma list_forall2_getElem {α β : Type*} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs →
      ∀ (i : ℕ) (ha : i < as.length) (hb : i < bs.length), R (as[i]'ha) (bs[i]'hb)
  | _ :: _, _ :: _, .cons hab _, 0, _, _ => hab
  | _ :: _, _ :: _, .cons _ hrest, i + 1, ha, hb =>
    list_forall2_getElem hrest i (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)

def checkBad (B : Box4) : Bool :=
  let B' := clamp4 B
  if !boxNonEmpty B' then true
  else if !boxInRange B' then false
  else
    if m701Violated B'.b0 B'.b1 || m701Violated B'.b3 B'.b2 then true
    else
      let z := getZIV B'
      (z.any fun zi => zcIV.h < zi.l) || !(highEdges.any fun h => zhiIV.l ≤ (z.getD h ⟨0, 0⟩).h)

lemma checkBad_sound {B : Box4} (hbad : checkBad B = true) {x : Fin 4 → ℝ} (hx : InBox4 B x) (hdom : Dom x) : False := by
  have hx' := inBox4_clamp4 hx hdom
  unfold checkBad at hbad
  dsimp only at hbad
  by_cases hne : boxNonEmpty (clamp4 B) = true
  · simp only [hne, Bool.not_true, Bool.false_eq_true, ite_false] at hbad
    by_cases hr : boxInRange (clamp4 B) = true
    · simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false] at hbad
      by_cases hm : (m701Violated (clamp4 B).b0 (clamp4 B).b1 || m701Violated (clamp4 B).b3 (clamp4 B).b2) = true
      · simp only [Bool.or_eq_true] at hm
        have hedge := dom_edges hdom
        rcases hm with h01 | h32
        · exact m701Violated_false hx'.1 hx'.2.1 hedge.2.2.1 h01
        · exact m701Violated_false hx'.2.2.2 hx'.2.2.1 hedge.2.2.2 h32
      · have hmf : (m701Violated (clamp4 B).b0 (clamp4 B).b1 || m701Violated (clamp4 B).b3 (clamp4 B).b2) = false :=
          Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ite_false] at hbad
        have hzIV := inIV_getZIV hr hx'
        have hedge := dom_edges hdom
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.any_eq_false, decide_eq_true_eq] at hbad
        rcases hbad with ⟨zi, hzi_mem, hzi_gt⟩ | hno_high
        · rcases List.mem_iff_getElem.mp hzi_mem with ⟨idx, hidx_lt, rfl⟩
          have hidx_z : idx < (zListR x).length := by rw [← hzIV.length_eq]; exact hidx_lt
          have hget := list_forall2_getElem hzIV idx hidx_lt hidx_z
          have hz_val : (zListR x)[idx]'hidx_z = zReal idx x := by simp [zListR]
          rw [hz_val] at hget
          have hz_bnd := hedge.1 idx (by simpa [zListR] using hidx_z)
          have hzc := inIV_rat 963 800 (by decide)
          push_cast at hzc
          have hzc2 : (S_val : ℝ) * (963 / 800) ≤ (zcIV.h : ℝ) := by simpa [zcIV] using hzc.2
          have hlt : (zcIV.h : ℝ) < ((getZIV (clamp4 B))[idx]'hidx_lt).l := by exact_mod_cast hzi_gt
          have hm1 : (S_val : ℝ) * zReal idx x ≤ (S_val : ℝ) * (963 / 800) :=
            mul_le_mul_of_nonneg_left hz_bnd.2 S_posR.le
          linarith [hget.1, hzc2, hm1, hlt]
        · obtain ⟨h, hh_mem, hh_ge⟩ := hedge.2.1
          have hno := hno_high h hh_mem
          have hh_lt12 : h < 12 := by
            simp only [highEdges, List.mem_cons, List.not_mem_nil, or_false] at hh_mem
            rcases hh_mem with rfl | rfl | rfl | rfl | rfl <;> omega
          have hget : InIV ((getZIV (clamp4 B)).getD h ⟨0, 0⟩) (zReal h x) := by
            have hlen : h < (getZIV (clamp4 B)).length := by rw [hzIV.length_eq, zListR_len]; exact hh_lt12
            rw [list_getD_eq_getElem _ _ h hlen]
            have hg := list_forall2_getElem hzIV h hlen (by rw [zListR_len]; exact hh_lt12)
            simpa [zListR] using hg
          have hzhi := inIV_rat 21 20 (by decide)
          push_cast at hzhi
          have hzhi1 : (zhiIV.l : ℝ) ≤ (S_val : ℝ) * (21 / 20) := by simpa [zhiIV] using hzhi.1
          have hlt_int : ((getZIV (clamp4 B)).getD h ⟨0, 0⟩).h < zhiIV.l := by
            simp only [not_le] at hno; exact hno
          have hlt : (((getZIV (clamp4 B)).getD h ⟨0, 0⟩).h : ℝ) < zhiIV.l := by exact_mod_cast hlt_int
          have hm1 : (S_val : ℝ) * (21 / 20) ≤ (S_val : ℝ) * zReal h x :=
            mul_le_mul_of_nonneg_left hh_ge S_posR.le
          linarith [hget.2, hzhi1, hm1, hlt]
    · have hrf : boxInRange (clamp4 B) = false := Bool.eq_false_iff.mpr hr
      simp only [hrf, Bool.not_false, ite_true] at hbad
      exact Bool.false_ne_true hbad
  · exact absurd (inBox4_nonEmpty hx') hne

def mid4 (B : Box4) : Box4 × Box4 :=
  let m0 := B.b0.l + (B.b0.h - B.b0.l) / 2
  let m1 := B.b1.l + (B.b1.h - B.b1.l) / 2
  let m2 := B.b2.l + (B.b2.h - B.b2.l) / 2
  let m3 := B.b3.l + (B.b3.h - B.b3.l) / 2
  let r0 := max (m0 - B.b0.l) (B.b0.h - m0)
  let r1 := max (m1 - B.b1.l) (B.b1.h - m1)
  let r2 := max (m2 - B.b2.l) (B.b2.h - m2)
  let r3 := max (m3 - B.b3.l) (B.b3.h - m3)
  (⟨⟨m0, m0⟩, ⟨m1, m1⟩, ⟨m2, m2⟩, ⟨m3, m3⟩⟩, ⟨⟨0, r0⟩, ⟨0, r1⟩, ⟨0, r2⟩, ⟨0, r3⟩⟩)

lemma mid4_props {B : Box4} {x : Fin 4 → ℝ} (hx : InBox4 B x) :
    let mr := mid4 B
    let m := fun i : Fin 4 => ((mr.1.get i).l : ℝ) / S_val
    InBox4 mr.1 m ∧ InBox4 B m ∧
    (∀ i : Fin 4, InIV (mr.2.get i) |x i - m i|) := by
  intro mr m
  have hs := S_posR
  have hcoord : ∀ (b : IV) (xr : ℝ), InIV b xr →
      let midZ := b.l + (b.h - b.l) / 2
      let radZ := max (midZ - b.l) (b.h - midZ)
      let mrR : ℝ := (midZ : ℝ) / S_val
      InIV ⟨midZ, midZ⟩ mrR ∧ InIV b mrR ∧ InIV ⟨0, radZ⟩ |xr - mrR| := by
    intro b xr hxr midZ radZ mrR
    have hle : b.l ≤ b.h := by exact_mod_cast le_trans hxr.1 hxr.2
    have hm_lo : b.l ≤ midZ := by dsimp [midZ]; omega
    have hm_hi : midZ ≤ b.h := by dsimp [midZ]; omega
    have hmr_eq : (S_val : ℝ) * mrR = (midZ : ℝ) := by dsimp [mrR]; field_simp [hs.ne']
    have hnn_r : (0 : ℝ) ≤ (S_val : ℝ) * |xr - mrR| := mul_nonneg hs.le (abs_nonneg (xr - mrR))
    have hm_loR : (b.l : ℝ) ≤ (midZ : ℝ) := by exact_mod_cast hm_lo
    have hm_hiR : (midZ : ℝ) ≤ (b.h : ℝ) := by exact_mod_cast hm_hi
    refine ⟨⟨le_of_eq hmr_eq.symm, le_of_eq hmr_eq⟩,
            ⟨by rw [hmr_eq]; exact hm_loR, by rw [hmr_eq]; exact hm_hiR⟩,
            ⟨hnn_r, ?_⟩⟩
    have hrad_eq : (S_val : ℝ) * |xr - mrR| = |(S_val : ℝ) * xr - (midZ : ℝ)| := by
      calc (S_val : ℝ) * |xr - mrR|
          = |(S_val : ℝ)| * |xr - mrR| := by rw [abs_of_pos hs]
        _ = |(S_val : ℝ) * (xr - mrR)| := (abs_mul _ _).symm
        _ = |(S_val : ℝ) * xr - (midZ : ℝ)| := by rw [mul_sub, hmr_eq]
    rw [hrad_eq]
    have hrad1 : (midZ - b.l : ℝ) ≤ radZ := by exact_mod_cast le_max_left _ _
    have hrad2 : (b.h - midZ : ℝ) ≤ radZ := by exact_mod_cast le_max_right _ _
    exact abs_le.mpr ⟨by linarith [hxr.1], by linarith [hxr.2]⟩
  have c0 := hcoord B.b0 (x 0) hx.1
  have c1 := hcoord B.b1 (x 1) hx.2.1
  have c2 := hcoord B.b2 (x 2) hx.2.2.1
  have c3 := hcoord B.b3 (x 3) hx.2.2.2
  refine ⟨⟨c0.1, c1.1, c2.1, c3.1⟩, ⟨c0.2.1, c1.2.1, c2.2.1, c3.2.1⟩, fun i => ?_⟩
  fin_cases i <;> [exact c0.2.2; exact c1.2.2; exact c2.2.2; exact c3.2.2]

lemma mid4_boxInRange {B : Box4} {x : Fin 4 → ℝ} (hr : boxInRange B = true) (hx : InBox4 B x) :
    boxInRange (mid4 B).1 = true := by
  unfold boxInRange at hr ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
  rcases hr with ⟨⟨⟨⟨⟨⟨⟨h0l, h0h⟩, h1l⟩, h1h⟩, h2l⟩, h2h⟩, h3l⟩, h3h⟩
  have hle0 : B.b0.l ≤ B.b0.h := by exact_mod_cast le_trans hx.1.1 hx.1.2
  have hle1 : B.b1.l ≤ B.b1.h := by exact_mod_cast le_trans hx.2.1.1 hx.2.1.2
  have hle2 : B.b2.l ≤ B.b2.h := by exact_mod_cast le_trans hx.2.2.1.1 hx.2.2.1.2
  have hle3 : B.b3.l ≤ B.b3.h := by exact_mod_cast le_trans hx.2.2.2.1 hx.2.2.2.2
  dsimp only [mid4]
  refine ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩

lemma box_mvt {B : Box4} (hr : boxInRange B = true) {x m : Fin 4 → ℝ}
    (hx : InBox4 B x) (hm : InBox4 B m) (coef : ℕ → ℝ) (G : Fin 4 → ℝ)
    (hG : ∀ (i : Fin 4) (y : Fin 4 → ℝ), InBox4 B y →
      |∑ e ∈ Finset.range 12, coef e * gReal e i y| ≤ G i) :
    |(∑ e ∈ Finset.range 12, coef e * zReal e x) - (∑ e ∈ Finset.range 12, coef e * zReal e m)| ≤
      ∑ i : Fin 4, G i * |x i - m i| := by
  have hs := S_posR
  let lo := fun i : Fin 4 => ((B.get i).l : ℝ) / S_val
  let hi := fun i : Fin 4 => ((B.get i).h : ℝ) / S_val
  have mem_iff : ∀ (i : Fin 4) (t : ℝ), t ∈ Set.Icc (lo i) (hi i) ↔ InIV (B.get i) t := by
    intro i t; dsimp [lo, hi, InIV]; rw [Set.mem_Icc, div_le_iff₀ hs, le_div_iff₀ hs]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  let Φ : (Fin 4 → ℝ) → ℝ := fun y => ∑ e ∈ Finset.range 12, coef e * zReal e y
  let y1 := Function.update m 0 (x 0)
  let y2 := Function.update y1 1 (x 1)
  let y3 := Function.update y2 2 (x 2)
  let y4 := Function.update y3 3 (x 3)
  have hy4 : y4 = x := by ext q; fin_cases q <;> simp [y1, y2, y3, y4]
  have step_mvt : ∀ (i : Fin 4) (base : Fin 4 → ℝ), InBox4 B base →
      |Φ (Function.update base i (x i)) - Φ base| ≤ G i * |x i - base i| := by
    intro i base hbase
    have hbi := (mem_iff i (base i)).mpr (inBox4_get hbase i)
    have hxi := (mem_iff i (x i)).mpr (inBox4_get hx i)
    have hd : ∀ t ∈ Set.Icc (lo i) (hi i),
        HasDerivAt (fun s => Φ (Function.update base i s))
          (∑ e ∈ Finset.range 12, coef e * gReal e i (Function.update base i t)) t := by
      intro t ht
      have hupd : InBox4 B (Function.update base i t) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · by_cases h : (0 : Fin 4) = i
          · subst h; rw [Function.update_self]; exact (mem_iff 0 t).mp ht
          · rw [Function.update_of_ne h]; exact hbase.1
        · by_cases h : (1 : Fin 4) = i
          · subst h; rw [Function.update_self]; exact (mem_iff 1 t).mp ht
          · rw [Function.update_of_ne h]; exact hbase.2.1
        · by_cases h : (2 : Fin 4) = i
          · subst h; rw [Function.update_self]; exact (mem_iff 2 t).mp ht
          · rw [Function.update_of_ne h]; exact hbase.2.2.1
        · by_cases h : (3 : Fin 4) = i
          · subst h; rw [Function.update_self]; exact (mem_iff 3 t).mp ht
          · rw [Function.update_of_ne h]; exact hbase.2.2.2
      have habs := abs_lt_one_of_range hr hupd
      have hderiv_y : HasDerivAt
          (fun s => ∑ e ∈ Finset.range 12, coef e * zReal e (Function.update (Function.update base i t) i s))
          (∑ e ∈ Finset.range 12, coef e * gReal e i (Function.update base i t))
          ((Function.update base i t) i) :=
        HasDerivAt.sum fun e he =>
          (hasDerivAt_zReal e (Finset.mem_range.mp he) i (Function.update base i t) habs).const_mul (coef e)
      rw [Function.update_self] at hderiv_y
      convert hderiv_y using 1
      ext s
      simp only [Φ, Function.update_idem]
    have hb : ∀ t ∈ Set.Icc (lo i) (hi i),
        |∑ e ∈ Finset.range 12, coef e * gReal e i (Function.update base i t)| ≤ G i := by
      intro t ht
      apply hG
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases h : (0 : Fin 4) = i
        · subst h; rw [Function.update_self]; exact (mem_iff 0 t).mp ht
        · rw [Function.update_of_ne h]; exact hbase.1
      · by_cases h : (1 : Fin 4) = i
        · subst h; rw [Function.update_self]; exact (mem_iff 1 t).mp ht
        · rw [Function.update_of_ne h]; exact hbase.2.1
      · by_cases h : (2 : Fin 4) = i
        · subst h; rw [Function.update_self]; exact (mem_iff 2 t).mp ht
        · rw [Function.update_of_ne h]; exact hbase.2.2.1
      · by_cases h : (3 : Fin 4) = i
        · subst h; rw [Function.update_self]; exact (mem_iff 3 t).mp ht
        · rw [Function.update_of_ne h]; exact hbase.2.2.2
    have hax := axis_mvt hbi.1 hbi.2 hxi hd hb
    simpa [Function.update_idem] using hax
  have hy1_in : InBox4 B y1 := ⟨hx.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  have hy2_in : InBox4 B y2 := ⟨hx.1, hx.2.1, hm.2.2.1, hm.2.2.2⟩
  have hy3_in : InBox4 B y3 := ⟨hx.1, hx.2.1, hx.2.2.1, hm.2.2.2⟩
  have s0 := step_mvt 0 m hm
  have s1 := step_mvt 1 y1 hy1_in
  have s2 := step_mvt 2 y2 hy2_in
  have s3 := step_mvt 3 y3 hy3_in
  have e1 : y1 1 = m 1 := by simp [y1]
  have e2 : y2 2 = m 2 := by simp [y2, y1]
  have e3 : y3 3 = m 3 := by simp [y3, y2, y1]
  rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
  have htri : |Φ x - Φ m| ≤ |Φ y1 - Φ m| + |Φ y2 - Φ y1| + |Φ y3 - Φ y2| + |Φ y4 - Φ y3| := by
    rw [← hy4]
    have h41 : |Φ y4 - Φ m| ≤ |Φ y4 - Φ y3| + |Φ y3 - Φ m| := by
      have := abs_add_le (Φ y4 - Φ y3) (Φ y3 - Φ m)
      simpa [sub_add_sub_cancel] using this
    have h31 : |Φ y3 - Φ m| ≤ |Φ y3 - Φ y2| + |Φ y2 - Φ m| := by
      have := abs_add_le (Φ y3 - Φ y2) (Φ y2 - Φ m)
      simpa [sub_add_sub_cancel] using this
    have h21 : |Φ y2 - Φ m| ≤ |Φ y2 - Φ y1| + |Φ y1 - Φ m| := by
      have := abs_add_le (Φ y2 - Φ y1) (Φ y1 - Φ m)
      simpa [sub_add_sub_cancel] using this
    linarith [h41, h31, h21]
  have hs0 : |Φ y1 - Φ m| ≤ G 0 * |x 0 - m 0| := s0
  have hs1 : |Φ y2 - Φ y1| ≤ G 1 * |x 1 - m 1| := by simpa [e1] using s1
  have hs2 : |Φ y3 - Φ y2| ≤ G 2 * |x 2 - m 2| := by simpa [e2] using s2
  have hs3 : |Φ y4 - Φ y3| ≤ G 3 * |x 3 - m 3| := by simpa [e3] using s3
  rw [Fin.sum_univ_four]
  exact le_trans htri (by linarith [hs0, hs1, hs2, hs3])

def clampList0Zc (xs : List IV) : List IV :=
  xs.map fun zi => ⟨max 0 zi.l, min zcIV.h zi.h⟩

def clampMidZ (zi : IV) : IV :=
  let m := min zcIV.h (max 0 ((zi.l + zi.h) / 2))
  ⟨m, m⟩

def clampMidList (xs : List IV) : List IV := xs.map clampMidZ

def setHighFrom (h : ℕ) : ℕ → List IV → List IV
  | _, [] => []
  | idx, r :: rs => (if idx == h then ⟨max zhiIV.l r.l, r.h⟩ else r) :: setHighFrom h (idx + 1) rs

def setHighSingle (high : List ℕ) (range : List IV) : List IV :=
  match high with
  | [h] => setHighFrom h 0 range
  | _ => range

def mdIV (B : Box4) : IV :=
  let u := ivAdd (ivSq B.b0) (ivSq B.b1)
  let v := ivAdd (ivSq B.b2) (ivSq B.b3)
  let d := ivSub (ivAdd B.b0 B.b2) (ivAdd B.b1 B.b3)
  let t1 := ivMul (ivZ 2) (ivSq d)
  let t2 := ivMul (ivZ 3) (ivSq (ivSub (ivAdd u v) (ivRat 4 3)))
  let t3 := ivSq (ivSub u v)
  ivAdd t1 (ivAdd t2 t3)

def tangOkStep (k : ℕ) (target : ℤ) (etaList : List (ℕ × ℤ))
    (high : List ℕ) (Cz u upow : List IV) (dg0 dg1 dg2 dg3 : List IV) (radii : Box4) : Bool :=
  let covered := high.all fun h => etaList.any fun p => p.1 == h && 0 ≤ p.2
  if !covered then false
  else
    let kZ : ℤ := k
    let alpha := (List.zipWith (fun m up => ivMul (ivMul m (ivZ kZ)) up) mMult upow)
    let conList := List.zipWith3 (fun m up ui => ivMul (ivMul m (ivZ (1 - kZ))) (ivMul up ui)) mMult upow u
    let con := sumIV conList
    let baseL := ivAdd con (sumIV (List.zipWith ivMul alpha Cz))
    let bg0 := sumIV (List.zipWith ivMul alpha dg0)
    let bg1 := sumIV (List.zipWith ivMul alpha dg1)
    let bg2 := sumIV (List.zipWith ivMul alpha dg2)
    let bg3 := sumIV (List.zipWith ivMul alpha dg3)
    etaList.all fun (h, etaRaw) =>
      0 ≤ etaRaw && h < 12 &&
      let eta := ivC etaRaw
      let ch := Cz.getD h ⟨0, 0⟩
      let g0 := ivSub bg0 (ivMul eta (dg0.getD h ⟨0, 0⟩))
      let g1 := ivSub bg1 (ivMul eta (dg1.getD h ⟨0, 0⟩))
      let g2 := ivSub bg2 (ivMul eta (dg2.getD h ⟨0, 0⟩))
      let g3 := ivSub bg3 (ivMul eta (dg3.getD h ⟨0, 0⟩))
      let radPen := ivAdd (ivAdd (ivMul (ivAbs g0) radii.b0) (ivMul (ivAbs g1) radii.b1))
                          (ivAdd (ivMul (ivAbs g2) radii.b2) (ivMul (ivAbs g3) radii.b3))
      let L := ivSub (ivAdd baseL (ivMul eta (ivSub zhiIV ch))) radPen
      target < L.l

def checkPassSteps (k rem : ℕ) (ups : List ℤ) (steps : List (ℕ × List (ℕ × ℤ)))
    (high : List ℕ) (range pp Cz u upow : List IV)
    (dg0 dg1 dg2 dg3 : List IV) (radii : Box4) (needTang : Bool) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    let pp' := List.zipWith ivMul pp range
    let upow' := if needTang then List.zipWith ivMul upow u else []
    if k < 4 then
      checkPassSteps (k + 1) rem' ups steps high range pp' Cz u upow' dg0 dg1 dg2 dg3 radii needTang
    else
      let target := ups.getD (k - 4) (-1)
      let nat := sumIV (List.zipWith ivMul mMult pp')
      match steps with
      | (sk, etaList) :: rest =>
        if sk == k then
          (target < nat.l || tangOkStep k target etaList high Cz u upow dg0 dg1 dg2 dg3 radii) &&
          checkPassSteps (k + 1) rem' ups rest high range pp' Cz u upow' dg0 dg1 dg2 dg3 radii needTang
        else
          (target < nat.l) &&
          checkPassSteps (k + 1) rem' ups steps high range pp' Cz u upow' dg0 dg1 dg2 dg3 radii needTang
      | [] =>
        (target < nat.l) &&
        checkPassSteps (k + 1) rem' ups [] high range pp' Cz u upow' dg0 dg1 dg2 dg3 radii needTang

def checkPass (B : Box4) (refIdx : ℕ) (steps : List (ℕ × List (ℕ × ℤ))) : Bool :=
  let B' := clamp4 B
  if !(refIdx < 11 && boxNonEmpty B' && boxInRange B') then false
  else
    let z := getZIV B'
    if z.any (fun zi => zcIV.h < zi.l) then false
    else
      let high := highEdges.filter fun h => zhiIV.l ≤ (z.getD h ⟨0, 0⟩).h
      if high.isEmpty then false
      else
        let md := mdIV B'
        let mdHi := refMdHis.getD refIdx 0
        if !(refIdx == 0 || mdHi ≤ md.l) then false
        else
          let range := setHighSingle high (clampList0Zc z)
          let tail := refTails.getD refIdx 64
          let ups := refUppers.getD refIdx []
          let needTang := !steps.isEmpty
          let (M, radii) := mid4 B'
          if needTang then
            if !getGColsSafe B' then false
            else
              let Cz := getZIV M
              let (dg0, dg1, dg2, dg3) := getGCols B'
              let u := clampMidList Cz
              checkPassSteps 2 (tail - 2) ups steps high range range Cz u u dg0 dg1 dg2 dg3 radii true
          else
            checkPassSteps 2 (tail - 2) ups [] high range range [] [] [] [] [] [] [] radii false

inductive BoxTree where
  | bad
  | pass (refIdx : ℕ) (steps : List (ℕ × List (ℕ × ℤ)))
  | split (ax : Fin 4) (mid : ℤ) (l r : BoxTree)
  deriving Repr

def splitLo (B : Box4) (ax : Fin 4) (mid : ℤ) : Box4 :=
  match ax with
  | 0 => { B with b0 := ⟨B.b0.l, min B.b0.h mid⟩ }
  | 1 => { B with b1 := ⟨B.b1.l, min B.b1.h mid⟩ }
  | 2 => { B with b2 := ⟨B.b2.l, min B.b2.h mid⟩ }
  | 3 => { B with b3 := ⟨B.b3.l, min B.b3.h mid⟩ }

def splitHi (B : Box4) (ax : Fin 4) (mid : ℤ) : Box4 :=
  match ax with
  | 0 => { B with b0 := ⟨max B.b0.l mid, B.b0.h⟩ }
  | 1 => { B with b1 := ⟨max B.b1.l mid, B.b1.h⟩ }
  | 2 => { B with b2 := ⟨max B.b2.l mid, B.b2.h⟩ }
  | 3 => { B with b3 := ⟨max B.b3.l mid, B.b3.h⟩ }

lemma inBox4_split {B : Box4} {x : Fin 4 → ℝ} (hx : InBox4 B x) (ax : Fin 4) (mid : ℤ) :
    InBox4 (splitLo B ax mid) x ∨ InBox4 (splitHi B ax mid) x := by
  rcases le_total ((S_val : ℝ) * x ax) (mid : ℝ) with hle | hge
  · left; fin_cases ax <;> simp only [splitLo, InBox4, InIV] at * <;> push_cast
    · exact ⟨⟨hx.1.1, le_min hx.1.2 hle⟩, hx.2.1, hx.2.2.1, hx.2.2.2⟩
    · exact ⟨hx.1, ⟨hx.2.1.1, le_min hx.2.1.2 hle⟩, hx.2.2.1, hx.2.2.2⟩
    · exact ⟨hx.1, hx.2.1, ⟨hx.2.2.1.1, le_min hx.2.2.1.2 hle⟩, hx.2.2.2⟩
    · exact ⟨hx.1, hx.2.1, hx.2.2.1, ⟨hx.2.2.2.1, le_min hx.2.2.2.2 hle⟩⟩
  · right; fin_cases ax <;> simp only [splitHi, InBox4, InIV] at * <;> push_cast
    · exact ⟨⟨max_le hx.1.1 hge, hx.1.2⟩, hx.2.1, hx.2.2.1, hx.2.2.2⟩
    · exact ⟨hx.1, ⟨max_le hx.2.1.1 hge, hx.2.1.2⟩, hx.2.2.1, hx.2.2.2⟩
    · exact ⟨hx.1, hx.2.1, ⟨max_le hx.2.2.1.1 hge, hx.2.2.1.2⟩, hx.2.2.2⟩
    · exact ⟨hx.1, hx.2.1, hx.2.2.1, ⟨max_le hx.2.2.2.1 hge, hx.2.2.2.2⟩⟩

def checkTree (B : Box4) : BoxTree → Bool
  | .bad => checkBad B
  | .pass refIdx steps => checkPass B refIdx steps
  | .split ax mid l r => checkTree (splitLo B ax mid) l && checkTree (splitHi B ax mid) r

/-! ## Complete soundness proof for checkTree -/

lemma list_getD_cons_zero {α : Type*} (a : α) (as : List α) (d : α) :
    (a :: as).getD 0 d = a := rfl

lemma list_getD_cons_succ {α : Type*} (a : α) (as : List α) (n : ℕ) (d : α) :
    (a :: as).getD (n + 1) d = as.getD n d := rfl

lemma forall₂_zipWith {α β : Type*} (R : α → β → Prop)
    (f : α → α → α) (g : β → β → β) :
    ∀ {a1 a2 : List α} {b1 b2 : List β},
      List.Forall₂ R a1 b1 → List.Forall₂ R a2 b2 →
      (∀ {x1 x2 y1 y2}, R x1 y1 → R x2 y2 → R (f x1 x2) (g y1 y2)) →
      List.Forall₂ R (List.zipWith f a1 a2) (List.zipWith g b1 b2) := by
  intro a1 a2 b1 b2 h1 h2 hstep
  induction h1 generalizing a2 b2 with
  | nil => simp
  | cons hx1 _ ih =>
    cases h2 with
    | nil => simp
    | cons hx2 hb2 => exact List.Forall₂.cons (hstep hx1 hx2) (ih hb2)

lemma forall₂_zipWith_inIV {a1 a2 : List IV} {b1 b2 : List ℝ}
    (h1 : List.Forall₂ InIV a1 b1) (h2 : List.Forall₂ InIV a2 b2)
    (f : IV → IV → IV) (g : ℝ → ℝ → ℝ)
    (hf : ∀ {x1 x2 y1 y2}, InIV x1 y1 → InIV x2 y2 → InIV (f x1 x2) (g y1 y2)) :
    List.Forall₂ InIV (List.zipWith f a1 a2) (List.zipWith g b1 b2) := by
  induction h1 generalizing a2 b2 with
  | nil => simp [List.zipWith]
  | cons hx1 _ ih =>
    cases h2 with
    | nil => simp [List.zipWith]
    | cons hx2 hb2 => exact List.Forall₂.cons (hf hx1 hx2) (ih hb2)

lemma forall₂_zipWith3_inIV {a1 a2 a3 : List IV} {b1 b2 b3 : List ℝ}
    (h1 : List.Forall₂ InIV a1 b1) (h2 : List.Forall₂ InIV a2 b2) (h3 : List.Forall₂ InIV a3 b3)
    (f : IV → IV → IV → IV) (g : ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ {x1 x2 x3 y1 y2 y3}, InIV x1 y1 → InIV x2 y2 → InIV x3 y3 → InIV (f x1 x2 x3) (g y1 y2 y3)) :
    List.Forall₂ InIV (List.zipWith3 f a1 a2 a3) (List.zipWith3 g b1 b2 b3) := by
  induction h1 generalizing a2 a3 b2 b3 with
  | nil => simp [List.zipWith3]
  | cons hx1 _ ih =>
    cases h2 with
    | nil => simp [List.zipWith3]
    | cons hx2 hb2 =>
      cases h3 with
      | nil => simp [List.zipWith3]
      | cons hx3 hb3 => exact List.Forall₂.cons (hf hx1 hx2 hx3) (ih hb2 hb3)

private lemma list_length_zipWith3 {α β γ δ : Type*} (f : α → β → γ → δ) :
    ∀ (as : List α) (bs : List β) (cs : List γ),
      (List.zipWith3 f as bs cs).length = min as.length (min bs.length cs.length)
  | [], _, _ => by simp [List.zipWith3]
  | _ :: _, [], _ => by simp [List.zipWith3]
  | _ :: _, _ :: _, [] => by simp [List.zipWith3]
  | _ :: as, _ :: bs, _ :: cs => by simp [List.zipWith3, list_length_zipWith3 f as bs cs]

private lemma list_getElem_zipWith3 {α β γ δ : Type*} (f : α → β → γ → δ) :
    ∀ (as : List α) (bs : List β) (cs : List γ) (i : ℕ)
      (ha : i < as.length) (hb : i < bs.length) (hc : i < cs.length)
      (hz : i < (List.zipWith3 f as bs cs).length),
      (List.zipWith3 f as bs cs)[i]'hz = f (as[i]'ha) (bs[i]'hb) (cs[i]'hc)
  | _ :: _, _ :: _, _ :: _, 0, _, _, _, _ => rfl
  | _ :: as, _ :: bs, _ :: cs, i + 1, ha, hb, hc, hz =>
    list_getElem_zipWith3 f as bs cs i (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
      (Nat.lt_of_succ_lt_succ hc) (by simpa [List.zipWith3] using hz)

lemma zipWith_sum_eq (as bs : List ℝ) (h : as.length = bs.length) :
    (List.zipWith (· * ·) as bs).sum =
      ∑ e ∈ Finset.range as.length, as.getD e 0 * bs.getD e 0 := by
  induction as generalizing bs with
  | nil => simp [List.zipWith]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have ih' := ih bs (by simpa using h)
      rw [List.zipWith_cons_cons, List.sum_cons, ih', List.length_cons, Finset.sum_range_succ']
      simp only [list_getD_cons_zero, list_getD_cons_succ]
      ring

lemma zipWith_mul_pow (rs : List ℝ) (j : ℕ) :
    List.zipWith (· * ·) (rs.map (· ^ j)) rs = rs.map (· ^ (j + 1)) := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp [ih, pow_succ]

lemma inIV_clampList0Zc : ∀ {zs : List IV} {rs : List ℝ},
    List.Forall₂ InIV zs rs → (∀ r ∈ rs, 0 ≤ r ∧ r ≤ 963 / 800) →
    (∀ zi ∈ zs, ¬ zcIV.h < zi.l) →
    List.Forall₂ InIV (clampList0Zc zs) rs := by
  intro zs rs h
  induction h with
  | nil => intros; exact List.Forall₂.nil
  | @cons zi r zs rs hzr _ ih =>
    intro hr hno
    have hr0 := hr r (by simp)
    have hzc := inIV_rat 963 800 (by decide)
    push_cast at hzc
    have hzc2 : (S_val : ℝ) * (963 / 800) ≤ (zcIV.h : ℝ) := by simpa [zcIV] using hzc.2
    have hle_zc : (S_val : ℝ) * r ≤ (zcIV.h : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hr0.2 S_posR.le) hzc2
    have hnn : (0 : ℝ) ≤ (S_val : ℝ) * r := mul_nonneg S_posR.le hr0.1
    refine List.Forall₂.cons ?_ (ih (fun t ht => hr t (by simp [ht])) (fun z ht => hno z (by simp [ht])))
    unfold InIV
    dsimp only
    push_cast
    exact ⟨max_le hnn hzr.1, le_min hle_zc hzr.2⟩

lemma inIV_setHighFrom (h : ℕ) : ∀ (idx : ℕ) {zs : List IV} {rs : List ℝ},
    List.Forall₂ InIV zs rs →
    (idx ≤ h → h - idx < rs.length → (21 : ℝ) / 20 ≤ rs.getD (h - idx) 0) →
    List.Forall₂ InIV (setHighFrom h idx zs) rs := by
  intro idx zs rs hall hge
  induction hall generalizing idx with
  | nil => simp [setHighFrom]
  | @cons z r zs rs hzr _ ih =>
    unfold setHighFrom
    by_cases heq : idx = h
    · subst heq
      have hge' : (21 : ℝ) / 20 ≤ r := by
        simpa using hge le_rfl (by simp)
      have hzhi := inIV_rat 21 20 (by decide)
      push_cast at hzhi
      have hzhi1 : (zhiIV.l : ℝ) ≤ (S_val : ℝ) * (21 / 20) := by simpa [zhiIV] using hzhi.1
      have hlo : (zhiIV.l : ℝ) ≤ (S_val : ℝ) * r :=
        le_trans hzhi1 (mul_le_mul_of_nonneg_left hge' S_posR.le)
      have hhead : InIV (if idx == idx then ⟨max zhiIV.l z.l, z.h⟩ else z) r := by
        simp only [beq_self_eq_true, ite_true, InIV]
        push_cast
        exact ⟨max_le hlo hzr.1, hzr.2⟩
      exact List.Forall₂.cons hhead (ih (idx + 1) (fun hle => by omega))
    · have hbeq : (idx == h) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ite_false]
      refine List.Forall₂.cons hzr (ih (idx + 1) (fun hle hlt => ?_))
      have hlt' : h - idx < (r :: rs).length := by simp at hlt ⊢; omega
      have hge0 := hge (Nat.le_of_succ_le hle) hlt'
      have hsub : h - idx = (h - (idx + 1)) + 1 := by omega
      rw [hsub, list_getD_cons_succ] at hge0
      exact hge0

noncomputable def clampMidVal (zi : IV) : ℝ := ((clampMidZ zi).l : ℝ) / S_val

lemma zcIV_h_nonneg : (0 : ℤ) ≤ zcIV.h := by decide

lemma clampMidVal_nonneg (zi : IV) : 0 ≤ clampMidVal zi := by
  unfold clampMidVal clampMidZ
  dsimp only
  apply div_nonneg _ S_posR.le
  exact_mod_cast le_min zcIV_h_nonneg (le_max_left 0 _)

lemma inIV_clampMidList (zs : List IV) :
    List.Forall₂ InIV (clampMidList zs) (zs.map clampMidVal) := by
  induction zs with
  | nil => simp [clampMidList]
  | cons zi zs ih =>
    refine List.Forall₂.cons ?_ ih
    unfold clampMidZ clampMidVal InIV
    dsimp only
    have hs : (S_val : ℝ) ≠ 0 := S_posR.ne'
    have heq : (S_val : ℝ) * ((min zcIV.h (max 0 ((zi.l + zi.h) / 2)) : ℤ) / S_val) =
        (min zcIV.h (max 0 ((zi.l + zi.h) / 2)) : ℤ) := by field_simp [hs]
    exact ⟨le_of_eq heq.symm, le_of_eq heq⟩

lemma inIV_mdIV {B : Box4} {x : Fin 4 → ℝ} (hx : InBox4 B x) :
    InIV (mdIV B)
      (2 * (x 0 - x 1 + x 2 - x 3) ^ 2 +
       3 * ((x 0 ^ 2 + x 1 ^ 2) + (x 2 ^ 2 + x 3 ^ 2) - 4 / 3) ^ 2 +
       ((x 0 ^ 2 + x 1 ^ 2) - (x 2 ^ 2 + x 3 ^ 2)) ^ 2) := by
  have hu := inIV_add (inIV_sq hx.1) (inIV_sq hx.2.1)
  have hv := inIV_add (inIV_sq hx.2.2.1) (inIV_sq hx.2.2.2)
  have hd := inIV_sub (inIV_add hx.1 hx.2.2.1) (inIV_add hx.2.1 hx.2.2.2)
  have ht1 := inIV_mul (inIV_z 2) (inIV_sq hd)
  have ht2 := inIV_mul (inIV_z 3) (inIV_sq (inIV_sub (inIV_add hu hv) (inIV_rat 4 3 (by decide))))
  have ht3 := inIV_sq (inIV_sub hu hv)
  have hall := inIV_add ht1 (inIV_add ht2 ht3)
  unfold mdIV
  convert hall using 1
  push_cast; ring

lemma tangOkStep_sound {B : Box4} (hr : boxInRange B = true) (hsafe : getGColsSafe B = true)
    {x m : Fin 4 → ℝ} (hx : InBox4 B x) (hm : InBox4 B m)
    {k : ℕ} (hk : 4 ≤ k) {target : ℤ} {etaList : List (ℕ × ℤ)} {high : List ℕ}
    {Cz u upow dg0 dg1 dg2 dg3 : List IV} {radii : Box4} {uR : List ℝ}
    (hCz : List.Forall₂ InIV Cz (zListR m))
    (hu_nn : ∀ r ∈ uR, 0 ≤ r) (hu_len : uR.length = 12)
    (huIV : List.Forall₂ InIV u uR)
    (hupIV : List.Forall₂ InIV upow (uR.map (· ^ (k - 1))))
    (hdg : (dg0, dg1, dg2, dg3) = getGCols B)
    (hrad : ∀ i : Fin 4, InIV (radii.get i) |x i - m i|)
    (hz_nn : ∀ e < 12, 0 ≤ zReal e x)
    {h0 : ℕ} (hh0_lt : h0 < 12) (hh0_mem : h0 ∈ high) (hh0_ge : (21 : ℝ) / 20 ≤ zReal h0 x)
    (htang : tangOkStep k target etaList high Cz u upow dg0 dg1 dg2 dg3 radii = true) :
    (target : ℝ) < (S_val : ℝ) * ((List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k))).sum) := by
  unfold tangOkStep at htang
  dsimp only at htang
  by_cases hcov : (high.all fun h => etaList.any fun p => p.1 == h && 0 ≤ p.2) = true
  · have hnc : (!(high.all fun h => etaList.any fun p => p.1 == h && 0 ≤ p.2)) = false := by
      simp [hcov]
    simp only [hnc, Bool.false_eq_true, ite_false] at htang
    rw [List.all_eq_true] at hcov
    have hh0_cov := hcov h0 hh0_mem
    rw [List.any_eq_true] at hh0_cov
    rcases hh0_cov with ⟨⟨hp1, hetaRaw⟩, hp_mem, hp_cond⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp_cond
    rcases hp_cond with ⟨rfl, heta_nn⟩
    rw [List.all_eq_true] at htang
    have hstep := htang (hp1, hetaRaw) hp_mem
    dsimp only at hstep
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
    rcases hstep with ⟨⟨_, _⟩, htarget⟩
    set kZ : ℤ := (k : ℤ)
    let alphaR : List ℝ := List.zipWith (fun m up => m * (k : ℝ) * up) mMultR (uR.map (· ^ (k - 1)))
    let alpha := List.zipWith (fun m up => ivMul (ivMul m (ivZ kZ)) up) mMult upow
    have halpha : List.Forall₂ InIV alpha alphaR :=
      forall₂_zipWith_inIV mMult_inIV hupIV _ _ fun hx1 hx2 => by
        convert inIV_mul (inIV_mul hx1 (inIV_z kZ)) hx2 using 1
    have halpha_len : alphaR.length = 12 := by
      rw [← halpha.length_eq]
      have hl1 : mMult.length = 12 := rfl
      have hl2 : upow.length = 12 := by rw [hupIV.length_eq, List.length_map, hu_len]
      simp [alpha, List.length_zipWith, hl1, hl2]
    let conListR : List ℝ := List.zipWith3 (fun m up ui => m * (1 - (k : ℝ)) * (up * ui))
      mMultR (uR.map (· ^ (k - 1))) uR
    have hconList : List.Forall₂ InIV
        (List.zipWith3 (fun m up ui => ivMul (ivMul m (ivZ (1 - kZ))) (ivMul up ui)) mMult upow u)
        conListR :=
      forall₂_zipWith3_inIV mMult_inIV hupIV huIV _ _ fun hx1 hx2 hx3 => by
        convert inIV_mul (inIV_mul hx1 (inIV_z (1 - kZ))) (inIV_mul hx2 hx3) using 1
        dsimp [kZ]; push_cast; ring
    have hcon := inIV_sumIV hconList
    have hbaseL : InIV (ivAdd (sumIV (List.zipWith3 (fun m up ui => ivMul (ivMul m (ivZ (1 - kZ))) (ivMul up ui)) mMult upow u))
        (sumIV (List.zipWith ivMul alpha Cz))) (conListR.sum + (List.zipWith (· * ·) alphaR (zListR m)).sum) :=
      inIV_add hcon (inIV_sumIV (forall₂_zipWith_mul halpha hCz))
    let etaR : ℝ := (hetaRaw : ℝ) / S_val
    have heta_nnR : 0 ≤ etaR := div_nonneg (by exact_mod_cast heta_nn) S_posR.le
    have hetaIV : InIV (ivC hetaRaw) etaR := inIV_c hetaRaw etaR (by dsimp [etaR]; field_simp [S_posR.ne'])
    have hch : InIV (Cz.getD hp1 ⟨0, 0⟩) (zReal hp1 m) := by
      have hlen : hp1 < Cz.length := by rw [hCz.length_eq, zListR_len]; exact hh0_lt
      rw [list_getD_eq_getElem _ _ hp1 hlen]
      simpa [zListR] using list_forall2_getElem hCz hp1 hlen (by rw [zListR_len]; exact hh0_lt)
    let coef : ℕ → ℝ := fun e => alphaR.getD e 0 - (if e = hp1 then etaR else 0)
    have hsum_coef : ∀ (f : ℕ → ℝ),
        (∑ e ∈ Finset.range 12, coef e * f e) =
          (∑ e ∈ Finset.range 12, alphaR.getD e 0 * f e) - etaR * f hp1 := by
      intro f
      have : (∑ e ∈ Finset.range 12, coef e * f e) =
          (∑ e ∈ Finset.range 12, alphaR.getD e 0 * f e) -
            (∑ e ∈ Finset.range 12, (if e = hp1 then etaR * f e else 0)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp [coef]; split_ifs <;> ring
      rw [this, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hh0_lt)]
    have hGCol_bound : ∀ (dg : List IV) (gcolR : List ℝ), List.Forall₂ InIV dg gcolR →
        gcolR.length = 12 → ∀ (f : ℕ → ℝ), (∀ e < 12, gcolR.getD e 0 = f e) →
        InIV (ivSub (sumIV (List.zipWith ivMul alpha dg)) (ivMul (ivC hetaRaw) (dg.getD hp1 ⟨0, 0⟩)))
          (∑ e ∈ Finset.range 12, coef e * f e) := by
      intro dg gcolR hdg_y hg_len f hf
      have hbg := inIV_sumIV (forall₂_zipWith_mul halpha hdg_y)
      have hsum_bg : (List.zipWith (· * ·) alphaR gcolR).sum =
          ∑ e ∈ Finset.range 12, alphaR.getD e 0 * f e := by
        rw [zipWith_sum_eq alphaR gcolR (by rw [halpha_len, hg_len]), halpha_len]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [hf e (Finset.mem_range.mp he)]
      have hdh : InIV (dg.getD hp1 ⟨0, 0⟩) (f hp1) := by
        have hlen : hp1 < dg.length := by rw [hdg_y.length_eq, hg_len]; exact hh0_lt
        rw [list_getD_eq_getElem _ _ hp1 hlen, ← hf hp1 hh0_lt]
        have hg := list_forall2_getElem hdg_y hp1 hlen (by rw [hg_len]; exact hh0_lt)
        rw [list_getD_eq_getElem gcolR 0 hp1 (by omega)]
        exact hg
      rw [hsum_bg] at hbg
      have hsub := inIV_sub hbg (inIV_mul hetaIV hdh)
      rwa [← hsum_coef f] at hsub
    let eta := ivC hetaRaw
    let g0IV := ivSub (sumIV (List.zipWith ivMul alpha dg0)) (ivMul eta (dg0.getD hp1 ⟨0, 0⟩))
    let g1IV := ivSub (sumIV (List.zipWith ivMul alpha dg1)) (ivMul eta (dg1.getD hp1 ⟨0, 0⟩))
    let g2IV := ivSub (sumIV (List.zipWith ivMul alpha dg2)) (ivMul eta (dg2.getD hp1 ⟨0, 0⟩))
    let g3IV := ivSub (sumIV (List.zipWith ivMul alpha dg3)) (ivMul eta (dg3.getD hp1 ⟨0, 0⟩))
    have hgcol_map : ∀ (i : Fin 4) (y : Fin 4 → ℝ) (e : ℕ), e < 12 → (gColR i y).getD e 0 = gReal e i y := by
      intro i y e he
      have hl : e < (gColR i y).length := by rw [gColR_len]; exact he
      rw [list_getD_eq_getElem _ _ e hl]
      simp [gColR]
    have hg0_in : ∀ y, InBox4 B y → InIV g0IV (∑ e ∈ Finset.range 12, coef e * gReal e 0 y) := fun y hy => by
      have hgc := (inIV_getGCols hr hsafe hy).1
      rw [← hdg] at hgc
      exact hGCol_bound dg0 (gColR 0 y) hgc (gColR_len 0 y) (gReal · 0 y) (hgcol_map 0 y)
    have hg1_in : ∀ y, InBox4 B y → InIV g1IV (∑ e ∈ Finset.range 12, coef e * gReal e 1 y) := fun y hy => by
      have hgc := (inIV_getGCols hr hsafe hy).2.1
      rw [← hdg] at hgc
      exact hGCol_bound dg1 (gColR 1 y) hgc (gColR_len 1 y) (gReal · 1 y) (hgcol_map 1 y)
    have hg2_in : ∀ y, InBox4 B y → InIV g2IV (∑ e ∈ Finset.range 12, coef e * gReal e 2 y) := fun y hy => by
      have hgc := (inIV_getGCols hr hsafe hy).2.2.1
      rw [← hdg] at hgc
      exact hGCol_bound dg2 (gColR 2 y) hgc (gColR_len 2 y) (gReal · 2 y) (hgcol_map 2 y)
    have hg3_in : ∀ y, InBox4 B y → InIV g3IV (∑ e ∈ Finset.range 12, coef e * gReal e 3 y) := fun y hy => by
      have hgc := (inIV_getGCols hr hsafe hy).2.2.2
      rw [← hdg] at hgc
      exact hGCol_bound dg3 (gColR 3 y) hgc (gColR_len 3 y) (gReal · 3 y) (hgcol_map 3 y)
    let G : Fin 4 → ℝ
      | 0 => ((ivAbs g0IV).h : ℝ) / S_val
      | 1 => ((ivAbs g1IV).h : ℝ) / S_val
      | 2 => ((ivAbs g2IV).h : ℝ) / S_val
      | 3 => ((ivAbs g3IV).h : ℝ) / S_val
    have hG_mvt : ∀ (i : Fin 4) (y : Fin 4 → ℝ), InBox4 B y →
        |∑ e ∈ Finset.range 12, coef e * gReal e i y| ≤ G i := by
      intro i y hy
      fin_cases i
      · have ha := inIV_abs (hg0_in y hy)
        dsimp [G]; rw [le_div_iff₀ S_posR, mul_comm]; exact ha.2
      · have ha := inIV_abs (hg1_in y hy)
        dsimp [G]; rw [le_div_iff₀ S_posR, mul_comm]; exact ha.2
      · have ha := inIV_abs (hg2_in y hy)
        dsimp [G]; rw [le_div_iff₀ S_posR, mul_comm]; exact ha.2
      · have ha := inIV_abs (hg3_in y hy)
        dsimp [G]; rw [le_div_iff₀ S_posR, mul_comm]; exact ha.2
    have hmvt := box_mvt hr hx hm coef G hG_mvt
    have hG_iv : ∀ (gi : IV) (yval : ℝ), InIV gi yval →
        InIV (ivAbs gi) (((ivAbs gi).h : ℝ) / S_val) := by
      intro gi yval hgi
      have ha := inIV_abs hgi
      have hle : ((ivAbs gi).l : ℝ) ≤ ((ivAbs gi).h : ℝ) := le_trans ha.1 ha.2
      have heq : (S_val : ℝ) * (((ivAbs gi).h : ℝ) / S_val) = ((ivAbs gi).h : ℝ) := by
        field_simp [S_posR.ne']
      exact ⟨by linarith, le_of_eq heq⟩
    have hG0_iv := hG_iv g0IV _ (hg0_in m hm)
    have hG1_iv := hG_iv g1IV _ (hg1_in m hm)
    have hG2_iv := hG_iv g2IV _ (hg2_in m hm)
    have hG3_iv := hG_iv g3IV _ (hg3_in m hm)
    have hradPen := inIV_add
      (inIV_add (inIV_mul hG0_iv (hrad 0)) (inIV_mul hG1_iv (hrad 1)))
      (inIV_add (inIV_mul hG2_iv (hrad 2)) (inIV_mul hG3_iv (hrad 3)))
    have h21_rat := inIV_rat 21 20 (by decide)
    push_cast at h21_rat
    have h21_rat' : InIV zhiIV ((21 : ℝ) / 20) := by simpa [zhiIV] using h21_rat
    have hL_iv := inIV_sub (inIV_add hbaseL (inIV_mul hetaIV (inIV_sub h21_rat' hch))) hradPen
    have hL_lt : (target : ℝ) < ((ivSub (ivAdd (ivAdd (sumIV (List.zipWith3 (fun m up ui => ivMul (ivMul m (ivZ (1 - kZ))) (ivMul up ui)) mMult upow u))
        (sumIV (List.zipWith ivMul alpha Cz))) (ivMul eta (ivSub zhiIV (Cz.getD hp1 ⟨0, 0⟩))))
        (ivAdd (ivAdd (ivMul (ivAbs g0IV) radii.b0) (ivMul (ivAbs g1IV) radii.b1))
               (ivAdd (ivMul (ivAbs g2IV) radii.b2) (ivMul (ivAbs g3IV) radii.b3)))).l : ℝ) := by
      exact_mod_cast htarget
    have hsum_alpha_m : (List.zipWith (· * ·) alphaR (zListR m)).sum =
        ∑ e ∈ Finset.range 12, alphaR.getD e 0 * zReal e m := by
      rw [zipWith_sum_eq alphaR (zListR m) (by rw [halpha_len, zListR_len]), halpha_len]
      refine Finset.sum_congr rfl fun e he => ?_
      have hl : e < (zListR m).length := by rw [zListR_len]; exact Finset.mem_range.mp he
      rw [list_getD_eq_getElem _ _ e hl]; simp [zListR]
    have hsum_alpha_x : (List.zipWith (· * ·) alphaR (zListR x)).sum =
        ∑ e ∈ Finset.range 12, alphaR.getD e 0 * zReal e x := by
      rw [zipWith_sum_eq alphaR (zListR x) (by rw [halpha_len, zListR_len]), halpha_len]
      refine Finset.sum_congr rfl fun e he => ?_
      have hl : e < (zListR x).length := by rw [zListR_len]; exact Finset.mem_range.mp he
      rw [list_getD_eq_getElem _ _ e hl]; simp [zListR]
    have hmvt_lo : (∑ e ∈ Finset.range 12, coef e * zReal e m) - (∑ i : Fin 4, G i * |x i - m i|) ≤
        ∑ e ∈ Finset.range 12, coef e * zReal e x := by
      have := (abs_le.mp hmvt).1
      linarith
    have hmvt_expanded : (conListR.sum + (List.zipWith (· * ·) alphaR (zListR m)).sum +
        etaR * ((21 : ℝ) / 20 - zReal hp1 m)) -
        (G 0 * |x 0 - m 0| + G 1 * |x 1 - m 1| + (G 2 * |x 2 - m 2| + G 3 * |x 3 - m 3|)) ≤
        conListR.sum + (List.zipWith (· * ·) alphaR (zListR x)).sum := by
      have hf4 : (∑ i : Fin 4, G i * |x i - m i|) =
          G 0 * |x 0 - m 0| + G 1 * |x 1 - m 1| + (G 2 * |x 2 - m 2| + G 3 * |x 3 - m 3|) := by
        rw [Fin.sum_univ_four]; ring
      have hc_m := hsum_coef (fun e => zReal e m)
      have hc_x := hsum_coef (fun e => zReal e x)
      have heta_drop : 0 ≤ etaR * (zReal hp1 x - 21 / 20) :=
        mul_nonneg heta_nnR (sub_nonneg.mpr hh0_ge)
      rw [hsum_alpha_m, hsum_alpha_x]
      linarith [hmvt_lo, hf4, hc_m, hc_x, heta_drop]
    have hpow_sum : conListR.sum + (List.zipWith (· * ·) alphaR (zListR x)).sum ≤
        (List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k))).sum := by
      have hc_len : conListR.length = 12 := by
        have h1 : mMultR.length = 12 := rfl
        have h2 : (uR.map (· ^ (k - 1))).length = 12 := by rw [List.length_map, hu_len]
        dsimp [conListR]
        rw [list_length_zipWith3, h1, h2, hu_len]
        simp
      have hl_sum_eq : ∀ (xs : List ℝ), xs.length = 12 → xs.sum = ∑ e ∈ Finset.range 12, xs.getD e 0 := by
        intro xs hx_len
        have := zipWith_sum_eq (List.replicate 12 (1 : ℝ)) xs (by simp [hx_len])
        have hz_id : List.zipWith (· * ·) (List.replicate 12 (1 : ℝ)) xs = xs := by
          clear this
          suffices ∀ n (ys : List ℝ), ys.length = n → List.zipWith (· * ·) (List.replicate n (1 : ℝ)) ys = ys from
            this 12 xs hx_len
          intro n ys hn
          induction n generalizing ys with
          | zero => cases ys with | nil => rfl | cons => simp at hn
          | succ n ih =>
            cases ys with
            | nil => simp at hn
            | cons y ys => simp [List.replicate_succ, List.zipWith_cons_cons, ih ys (by simpa using hn)]
        rw [hz_id] at this
        rw [this, List.length_replicate]
        refine Finset.sum_congr rfl fun e he => ?_
        have hl : e < 12 := Finset.mem_range.mp he
        have hd1 : (List.replicate 12 (1 : ℝ)).getD e 0 = 1 := by
          clear this hz_id
          suffices ∀ n i (hi : i < n), (List.replicate n (1 : ℝ)).getD i 0 = 1 from this 12 e hl
          intro n i hi
          induction n generalizing i with
          | zero => omega
          | succ n ih =>
            cases i with
            | zero => rfl
            | succ i => exact ih i (by omega)
        rw [hd1, one_mul]
      have hzw_len : (List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k))).length = 12 := by
        have hm1 : mMultR.length = 12 := rfl
        simp [List.length_zipWith, hm1, zListR_len]
      rw [hl_sum_eq conListR hc_len, zipWith_sum_eq alphaR (zListR x) (by rw [halpha_len, zListR_len]),
          halpha_len, hl_sum_eq _ hzw_len, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      have he12 : e < 12 := Finset.mem_range.mp he
      have hm_nn : 0 ≤ mMultR.getD e 0 := by
        interval_cases e <;> norm_num [mMultR]
      have hget_u : uR.getD e 0 ∈ uR := by
        have hl : e < uR.length := by rw [hu_len]; exact he12
        rw [list_getD_eq_getElem _ _ e hl]
        exact List.getElem_mem _
      have hu_nn_e : 0 ≤ uR.getD e 0 := hu_nn _ hget_u
      have hup_e : (uR.map (· ^ (k - 1))).getD e 0 = (uR.getD e 0) ^ (k - 1) := by
        have hl1 : e < (uR.map (· ^ (k - 1))).length := by rw [List.length_map, hu_len]; exact he12
        have hl2 : e < uR.length := by rw [hu_len]; exact he12
        rw [list_getD_eq_getElem _ _ e hl1, list_getD_eq_getElem _ _ e hl2, List.getElem_map]
      have halp_e : alphaR.getD e 0 = mMultR.getD e 0 * (k : ℝ) * (uR.getD e 0) ^ (k - 1) := by
        dsimp [alphaR]
        have hl1 : e < mMultR.length := by change e < 12; exact he12
        have hl2 : e < (uR.map (· ^ (k - 1))).length := by rw [List.length_map, hu_len]; exact he12
        have hlz : e < (List.zipWith (fun m up => m * (k : ℝ) * up) mMultR (uR.map (· ^ (k - 1)))).length := by
          simp [List.length_zipWith, hl1, List.length_map, hu_len, he12]
        rw [list_getD_eq_getElem _ _ e hlz, List.getElem_zipWith, ← list_getD_eq_getElem mMultR 0 e hl1,
            ← list_getD_eq_getElem (uR.map (· ^ (k - 1))) 0 e hl2, hup_e]
      have hcon_e : conListR.getD e 0 = mMultR.getD e 0 * (1 - (k : ℝ)) * (uR.getD e 0) ^ k := by
        dsimp [conListR]
        have hl1 : e < mMultR.length := by change e < 12; exact he12
        have hl2 : e < (uR.map (· ^ (k - 1))).length := by rw [List.length_map, hu_len]; exact he12
        have hl3 : e < uR.length := by rw [hu_len]; exact he12
        have hlz : e < conListR.length := by rw [hc_len]; exact he12
        rw [list_getD_eq_getElem _ _ e hlz]
        rw [list_getElem_zipWith3 _ mMultR (uR.map (· ^ (k - 1))) uR e hl1 hl2 hl3 hlz]
        rw [← list_getD_eq_getElem mMultR 0 e hl1, ← list_getD_eq_getElem (uR.map (· ^ (k - 1))) 0 e hl2,
            ← list_getD_eq_getElem uR 0 e hl3, hup_e]
        have hk1 : 1 ≤ k := by omega
        rw [← pow_succ, Nat.sub_add_cancel hk1]
      have hz_e : (zListR x).getD e 0 = zReal e x := by
        have hl : e < (zListR x).length := by rw [zListR_len]; exact he12
        rw [list_getD_eq_getElem _ _ e hl]; simp [zListR]
      have hzw_e : (List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k))).getD e 0 =
          mMultR.getD e 0 * (zReal e x) ^ k := by
        have hl : e < (List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k))).length := by rw [hzw_len]; exact he12
        have hl1 : e < mMultR.length := by change e < 12; exact he12
        have hl2 : e < ((zListR x).map (· ^ k)).length := by rw [List.length_map, zListR_len]; exact he12
        have hz_e' : (zListR x)[e]'(by rw [zListR_len]; exact he12) = zReal e x := by simp [zListR]
        rw [list_getD_eq_getElem _ _ e hl, List.getElem_zipWith, ← list_getD_eq_getElem mMultR 0 e hl1,
            List.getElem_map, hz_e']
      rw [hcon_e, halp_e, hz_e, hzw_e]
      have hpt := pow_tangent hu_nn_e (hz_nn e he12) k (by omega)
      calc mMultR.getD e 0 * (1 - (k : ℝ)) * (uR.getD e 0) ^ k +
            mMultR.getD e 0 * (k : ℝ) * (uR.getD e 0) ^ (k - 1) * zReal e x
          = mMultR.getD e 0 * ((1 - (k : ℝ)) * (uR.getD e 0) ^ k + (k : ℝ) * (uR.getD e 0) ^ (k - 1) * zReal e x) := by ring
        _ ≤ mMultR.getD e 0 * (zReal e x) ^ k := mul_le_mul_of_nonneg_left hpt hm_nn
    have hfinal := le_trans hmvt_expanded hpow_sum
    have hmul_s := mul_le_mul_of_nonneg_left hfinal S_posR.le
    dsimp only [eta] at hL_lt
    simp only [Box4.get] at hL_iv
    linarith [hL_iv.1, hL_lt]
  · have hcf : (high.all fun h => etaList.any fun p => p.1 == h && 0 ≤ p.2) = false := Bool.eq_false_iff.mpr hcov
    have hnc : (!(high.all fun h => etaList.any fun p => p.1 == h && 0 ≤ p.2)) = true := by simp [hcf]
    simp only [hnc, ite_true] at htang
    exact absurd htang Bool.false_ne_true

def TangHyp (B : Box4) (x m : Fin 4 → ℝ) (Cz u upow dg0 dg1 dg2 dg3 : List IV)
    (radii : Box4) (uR : List ℝ) (k : ℕ) (steps : List (ℕ × List (ℕ × ℤ))) (needTang : Bool) : Prop :=
  (needTang = false → steps = []) ∧
  (needTang = true →
    boxInRange B = true ∧ getGColsSafe B = true ∧ InBox4 B x ∧ InBox4 B m ∧
    (∀ i : Fin 4, InIV (radii.get i) |x i - m i|) ∧
    uR.length = 12 ∧ (∀ r ∈ uR, 0 ≤ r) ∧
    List.Forall₂ InIV Cz (zListR m) ∧
    List.Forall₂ InIV u uR ∧
    List.Forall₂ InIV upow (uR.map (· ^ (k - 1))) ∧
    (dg0, dg1, dg2, dg3) = getGCols B)

lemma checkPassSteps_sound :
    ∀ (rem k : ℕ) (hk : 2 ≤ k) (ups : List ℤ) (steps : List (ℕ × List (ℕ × ℤ)))
      (high : List ℕ) (range pp Cz u upow dg0 dg1 dg2 dg3 : List IV) (radii : Box4)
      (needTang : Bool) (B : Box4) (x m : Fin 4 → ℝ) (uR : List ℝ)
      (hrange : List.Forall₂ InIV range (zListR x))
      (hpp : List.Forall₂ InIV pp ((zListR x).map (· ^ (k - 1))))
      (hz_nn : ∀ e < 12, 0 ≤ zReal e x)
      {h0 : ℕ} (hh0_lt : h0 < 12) (hh0_mem : h0 ∈ high) (hh0_ge : (21 : ℝ) / 20 ≤ zReal h0 x)
      (htangH : TangHyp B x m Cz u upow dg0 dg1 dg2 dg3 radii uR k steps needTang)
      (hchk : checkPassSteps k rem ups steps high range pp Cz u upow dg0 dg1 dg2 dg3 radii needTang = true),
      ∀ k' : ℕ, k ≤ k' → k' < k + rem → 4 ≤ k' →
        ((ups.getD (k' - 4) (-1) : ℤ) : ℝ) <
          (S_val : ℝ) * ((List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k'))).sum) := by
  intro rem
  induction rem with
  | zero => intro k hk ups steps high range pp Cz u upow dg0 dg1 dg2 dg3 radii needTang B x m uR hrange hpp hz_nn h0 hh0_lt hh0_mem hh0_ge htangH hchk k' h1 h2; omega
  | succ rem ih =>
    intro k hk ups steps high range pp Cz u upow dg0 dg1 dg2 dg3 radii needTang B x m uR hrange hpp hz_nn h0 hh0_lt hh0_mem hh0_ge htangH hchk k' hk'1 hk'2 hk'4
    unfold checkPassSteps at hchk
    dsimp only at hchk
    have hpp' : List.Forall₂ InIV (List.zipWith ivMul pp range) ((zListR x).map (· ^ k)) := by
      have hzw := forall₂_zipWith_mul hpp hrange
      have hmap : List.zipWith (· * ·) ((zListR x).map (· ^ (k - 1))) (zListR x) = (zListR x).map (· ^ k) := by
        rw [zipWith_mul_pow, Nat.sub_add_cancel (by omega)]
      rwa [hmap] at hzw
    have htangH_next : ∀ steps_next, (needTang = false → steps_next = []) →
        TangHyp B x m Cz u (if needTang then List.zipWith ivMul upow u else []) dg0 dg1 dg2 dg3 radii uR (k + 1) steps_next needTang := by
      intro steps_next hsn
      refine ⟨hsn, fun hnt => ?_⟩
      rcases htangH.2 hnt with ⟨hbr, hgs, hbx, hbm, hrad, hulen, hunn, hCz, huIV, hupIV, hdg⟩
      refine ⟨hbr, hgs, hbx, hbm, hrad, hulen, hunn, hCz, huIV, ?_, hdg⟩
      rw [hnt]
      simp only [ite_true]
      have hzw := forall₂_zipWith_mul hupIV huIV
      have hmap : List.zipWith (· * ·) (uR.map (· ^ (k - 1))) uR = uR.map (· ^ k) := by
        rw [zipWith_mul_pow, Nat.sub_add_cancel (by omega)]
      simpa [Nat.add_sub_cancel, hmap] using hzw
    by_cases hk4 : k < 4
    · simp only [hk4, ite_true] at hchk
      have hk'_ge : k + 1 ≤ k' := by omega
      exact ih (k + 1) (by omega) ups steps high range _ Cz u _ dg0 dg1 dg2 dg3 radii needTang B x m uR
        hrange hpp' hz_nn hh0_lt hh0_mem hh0_ge (htangH_next steps htangH.1) hchk k' hk'_ge (by omega) hk'4
    · simp only [hk4, ite_false] at hchk
      have hnat_iv := inIV_sumIV (forall₂_zipWith_mul mMult_inIV hpp')
      have hstep_ok : ∀ (target : ℤ) (b : Bool), b = true →
          (b = true → (target : ℝ) < (S_val : ℝ) * ((List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k))).sum)) →
          (target : ℝ) < (S_val : ℝ) * ((List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k))).sum) :=
        fun _ _ hb hf => hf hb
      cases steps with
      | nil =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        by_cases heq : k' = k
        · subst heq
          have hlt : ((ups.getD (k' - 4) (-1) : ℤ) : ℝ) < (sumIV (List.zipWith ivMul mMult (List.zipWith ivMul pp range))).l := by
            exact_mod_cast hchk.1
          linarith [hnat_iv.1]
        · exact ih (k + 1) (by omega) ups [] high range _ Cz u _ dg0 dg1 dg2 dg3 radii needTang B x m uR
            hrange hpp' hz_nn hh0_lt hh0_mem hh0_ge (htangH_next [] (fun _ => rfl)) hchk.2 k' (by omega) (by omega) hk'4
      | cons hd rest =>
        rcases hd with ⟨sk, etaList⟩
        by_cases hsk : sk = k
        · have hbeq : (sk == k) = true := beq_iff_eq.mpr hsk
          simp only [hbeq, ite_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
          by_cases heq : k' = k
          · subst heq
            rcases hchk.1 with hnat_lt | htang_ok
            · have hlt : ((ups.getD (k' - 4) (-1) : ℤ) : ℝ) < (sumIV (List.zipWith ivMul mMult (List.zipWith ivMul pp range))).l := by
                exact_mod_cast hnat_lt
              linarith [hnat_iv.1]
            · have hnt : needTang = true := by
                cases needTang
                · have hnil := htangH.1 rfl; cases hnil
                · rfl
              rcases htangH.2 hnt with ⟨hbr, hgs, hbx, hbm, hrad, hulen, hunn, hCz, huIV, hupIV, hdg⟩
              exact tangOkStep_sound hbr hgs hbx hbm (by omega) hCz hunn hulen huIV hupIV hdg hrad hz_nn hh0_lt hh0_mem hh0_ge htang_ok
          · have hnext_nt : needTang = false → rest = [] := fun hf => by
              have hnil := htangH.1 hf; cases hnil
            exact ih (k + 1) (by omega) ups rest high range _ Cz u _ dg0 dg1 dg2 dg3 radii needTang B x m uR
              hrange hpp' hz_nn hh0_lt hh0_mem hh0_ge (htangH_next rest hnext_nt) hchk.2 k' (by omega) (by omega) hk'4
        · have hbeq : (sk == k) = false := beq_false_of_ne hsk
          simp only [hbeq, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hchk
          by_cases heq : k' = k
          · subst heq
            have hlt : ((ups.getD (k' - 4) (-1) : ℤ) : ℝ) < (sumIV (List.zipWith ivMul mMult (List.zipWith ivMul pp range))).l := by
              exact_mod_cast hchk.1
            linarith [hnat_iv.1]
          · exact ih (k + 1) (by omega) ups ((sk, etaList) :: rest) high range _ Cz u _ dg0 dg1 dg2 dg3 radii needTang B x m uR
              hrange hpp' hz_nn hh0_lt hh0_mem hh0_ge (htangH_next ((sk, etaList) :: rest) htangH.1) hchk.2 k' (by omega) (by omega) hk'4

lemma heightTable_ref (idx : ℕ) (hidx : idx < 11) :
    ((refVns.getD idx 1 : ℝ) / refVds.getD idx 3) ∈ heightTable := by
  interval_cases idx <;> simp only [refVns, refVds, heightTable, list_getD_cons_zero, list_getD_cons_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
  · left; norm_num
  · right; left; norm_num
  · right; right; left; norm_num
  · right; right; right; left; norm_num
  · right; right; right; right; left; norm_num
  · right; right; right; right; right; left; norm_num
  · right; right; right; right; right; right; left; norm_num
  · right; right; right; right; right; right; right; left; norm_num
  · right; right; right; right; right; right; right; right; left; norm_num
  · right; right; right; right; right; right; right; right; right; left; norm_num
  · right; right; right; right; right; right; right; right; right; right; norm_num

lemma checkPass_sound (hM701 : M701) {B : Box4} {refIdx : ℕ} {steps : List (ℕ × List (ℕ × ℤ))}
    (hpass : checkPass B refIdx steps = true) {x : Fin 4 → ℝ} (hx : InBox4 B x) (hdom : Dom x) :
    let X := signedHeights (x 0) (x 1) (x 2) (x 3)
    ∃ v ∈ heightTable,
      48 * (v - 1 / 3) ^ 2 ≤ moment X 1 + 4 + (moment X 2 - 20 / 3) ∧
      ∀ k : ℕ, 4 ≤ k → shiftSum (antiprism v) k < shiftSum X k := by
  have hx' := inBox4_clamp4 hx hdom
  set B' := clamp4 B
  unfold checkPass at hpass
  dsimp only at hpass
  by_cases hpre : (refIdx < 11 && boxNonEmpty B' && boxInRange B') = true
  · have hpre' := hpre
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre'
    rcases hpre' with ⟨⟨href_lt, _⟩, hbr⟩
    have hpre_neg : (!(decide (refIdx < 11) && boxNonEmpty B' && boxInRange B')) = false := by
      rw [hpre]; rfl
    rw [hpre_neg] at hpass
    simp only [Bool.false_eq_true, ite_false] at hpass
    by_cases hzc : ((getZIV B').any fun zi => zcIV.h < zi.l) = true
    · rw [hzc] at hpass; simp only [ite_true] at hpass; exact absurd hpass Bool.false_ne_true
    · have hzcf : ((getZIV B').any fun zi => zcIV.h < zi.l) = false := Bool.eq_false_iff.mpr hzc
      rw [hzcf] at hpass
      simp only [Bool.false_eq_true, ite_false] at hpass
      set high := highEdges.filter fun h => zhiIV.l ≤ ((getZIV B').getD h ⟨0, 0⟩).h
      by_cases hempty : high.isEmpty = true
      · rw [hempty] at hpass; simp only [ite_true] at hpass; exact absurd hpass Bool.false_ne_true
      · have hemf : high.isEmpty = false := Bool.eq_false_iff.mpr hempty
        rw [hemf] at hpass
        simp only [Bool.false_eq_true, ite_false] at hpass
        by_cases hmd : (refIdx == 0 || refMdHis.getD refIdx 0 ≤ (mdIV B').l) = true
        · have hmd_neg : (!(refIdx == 0 || refMdHis.getD refIdx 0 ≤ (mdIV B').l)) = false := by
            rw [hmd]; rfl
          rw [hmd_neg] at hpass
          simp only [Bool.false_eq_true, ite_false] at hpass
          have hedge := dom_edges hdom
          have hzIV := inIV_getZIV hbr hx'
          obtain ⟨h0, hh0_he, hh0_ge⟩ := hedge.2.1
          have hh0_lt12 : h0 < 12 := by
            simp only [highEdges, List.mem_cons, List.not_mem_nil, or_false] at hh0_he
            rcases hh0_he with rfl | rfl | rfl | rfl | rfl <;> omega
          have hh0_mem : h0 ∈ high := by
            rw [List.mem_filter]
            refine ⟨hh0_he, decide_eq_true ?_⟩
            have hlen : h0 < (getZIV B').length := by rw [hzIV.length_eq, zListR_len]; exact hh0_lt12
            rw [list_getD_eq_getElem _ _ h0 hlen]
            have hg := list_forall2_getElem hzIV h0 hlen (by rw [zListR_len]; exact hh0_lt12)
            have hzval : (zListR x)[h0]'(by rw [zListR_len]; exact hh0_lt12) = zReal h0 x := by simp [zListR]
            rw [hzval] at hg
            have hzhi := inIV_rat 21 20 (by decide)
            push_cast at hzhi
            have hzhi1 : (zhiIV.l : ℝ) ≤ (S_val : ℝ) * (21 / 20) := by simpa [zhiIV] using hzhi.1
            have hsm := mul_le_mul_of_nonneg_left hh0_ge S_posR.le
            have hle : (zhiIV.l : ℝ) ≤ (((getZIV B')[h0]).h : ℝ) := le_trans hzhi1 (le_trans hsm hg.2)
            exact_mod_cast hle
          have hno_over : ∀ zi ∈ getZIV B', ¬ zcIV.h < zi.l := by
            intro zi hzi hgt
            rw [List.any_eq_false] at hzcf
            have hf := hzcf zi hzi
            simp only [decide_eq_true_eq] at hf
            exact hf hgt
          have hclamp := inIV_clampList0Zc hzIV (fun r hr => by
            rcases List.mem_iff_getElem.mp hr with ⟨idx, hidx_lt, rfl⟩
            have hi : idx < 12 := by simpa [zListR] using hidx_lt
            simpa [zListR] using hedge.1 idx hi) hno_over
          have hrange : List.Forall₂ InIV (setHighSingle high (clampList0Zc (getZIV B'))) (zListR x) := by
            unfold setHighSingle
            cases hcase : high with
            | nil => simp [hcase] at hempty
            | cons ha rest =>
              cases rest with
              | nil =>
                refine inIV_setHighFrom ha 0 hclamp fun _ hlt => ?_
                have ha_mem : ha ∈ high := by rw [hcase]; simp
                have heq : h0 = ha := by rw [hcase] at hh0_mem; simpa using hh0_mem
                subst heq
                have hl : h0 < (zListR x).length := by rw [zListR_len]; exact hh0_lt12
                rw [Nat.sub_zero, list_getD_eq_getElem _ _ h0 hl]
                simpa [zListR] using hh0_ge
              | cons _ _ => exact hclamp
          have href_ok : checkOneRef refIdx = true := by
            have := allRefs_ok
            unfold checkAllRefs at this
            rw [List.all_eq_true] at this
            exact this refIdx (List.mem_range.mpr href_lt)
          have href_ok' := href_ok
          unfold checkOneRef at href_ok'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at href_ok'
          rcases href_ok' with ⟨⟨⟨⟨hmdOk, hupOk⟩, htailOk⟩, ⟨⟨hvd, hvlo⟩, hvhi⟩⟩, hlenOk⟩
          set tail := refTails.getD refIdx 64
          set ups := refUppers.getD refIdx []
          set vn := refVns.getD refIdx 1
          set vd := refVds.getD refIdx 3
          set v : ℝ := (vn : ℝ) / vd
          have hvdR : (0 : ℝ) < vd := by exact_mod_cast hvd
          have hv27 : (27 : ℝ) / 100 ≤ v := by
            have h1 : (27 : ℝ) * vd ≤ 100 * vn := by exact_mod_cast hvlo
            rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) hvdR]; linarith
          have hv13 : v ≤ 1 / 3 := by
            have h1 : (3 : ℝ) * vn ≤ vd := by exact_mod_cast hvhi
            rw [div_le_div_iff₀ hvdR (by norm_num : (0 : ℝ) < 3)]; linarith
          refine ⟨v, heightTable_ref refIdx href_lt, ?_, ?_⟩
          · rw [moment_signedHeights hM701 hdom]
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hmd hmdOk
            rcases hmd with rfl | hmd_le
            · have hv_eq : v = 1 / 3 := by dsimp [v, vn, vd, refVns, refVds]; norm_num
              rw [hv_eq]; norm_num; positivity
            · rcases hmdOk with h00 | h48_le
              · subst h00
                have hv_eq : v = 1 / 3 := by dsimp [v, vn, vd, refVns, refVds]; norm_num
                rw [hv_eq]; norm_num; positivity
              · have h48_iv := inIV_mul (inIV_z 48) (inIV_sq (inIV_sub (inIV_rat vn vd hvd) (inIV_rat 1 3 (by decide))))
                push_cast at h48_iv
                have hmd_iv := inIV_mdIV hx'
                have hle1 : ((ivMul (ivZ 48) (ivSq (ivSub (ivRat vn vd) (ivRat 1 3)))).h : ℝ) ≤ (refMdHis.getD refIdx 0 : ℝ) := by
                  exact_mod_cast h48_le
                have hle2 : (refMdHis.getD refIdx 0 : ℝ) ≤ ((mdIV B').l : ℝ) := by exact_mod_cast hmd_le
                have hmul := le_trans h48_iv.2 (le_trans hle1 (le_trans hle2 hmd_iv.1))
                have hs := S_posR
                exact le_of_mul_le_mul_left hmul hs
          · have htail_ge4 : 4 ≤ tail := htailOk.1
            have hm_eq : ∀ i : Fin 4, 0 ≤ x i ∧ x i ≤ 1 := by
              rcases hdom with ⟨hb0, hba, hc0, hcd, hda, ha, _, _⟩
              intro i; fin_cases i
              · change 0 ≤ x 0 ∧ x 0 ≤ 1; exact ⟨by linarith only [hb0, hba], by linarith only [ha]⟩
              · change 0 ≤ x 1 ∧ x 1 ≤ 1; exact ⟨hb0, by linarith only [hba, ha]⟩
              · change 0 ≤ x 2 ∧ x 2 ≤ 1; exact ⟨hc0, by linarith only [hcd, hda, ha]⟩
              · change 0 ≤ x 3 ∧ x 3 ≤ 1; exact ⟨by linarith only [hc0, hcd], by linarith only [hda, ha]⟩
            have hdots := (signedHeights_dots x hm_eq).1
            have hfinite : ∀ k' : ℕ, 4 ≤ k' → k' < tail → shiftSum (antiprism v) k' < shiftSum (signedHeights (x 0) (x 1) (x 2) (x 3)) k' := by
              intro k' hk'4 hk't
              have hfin_lt : ((ups.getD (k' - 4) (-1) : ℤ) : ℝ) <
                  (S_val : ℝ) * ((List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k'))).sum) := by
                have hpass' := hpass
                by_cases hnt : steps.isEmpty = true
                · have hntf : (!steps.isEmpty) = false := by simp [hnt]
                  simp only [hntf, ite_false] at hpass'
                  have hth : TangHyp B' x (fun _ => 0) [] [] [] [] [] [] [] (mid4 B').2 [] 2 [] false :=
                    ⟨fun _ => rfl, fun h => False.elim (Bool.false_ne_true h)⟩
                  exact checkPassSteps_sound (tail - 2) 2 le_rfl ups [] high
                    (setHighSingle high (clampList0Zc (getZIV B'))) (setHighSingle high (clampList0Zc (getZIV B')))
                    [] [] [] [] [] [] [] (mid4 B').2 false B' x (fun _ => 0) []
                    hrange (by simpa using hrange) (fun e he => (hedge.1 e he).1) hh0_lt12 hh0_mem hh0_ge hth hpass' k' (by omega) (by omega) hk'4
                · have hntt : (!steps.isEmpty) = true := by simp [Bool.eq_false_iff.mpr hnt]
                  simp only [hntt, ite_true] at hpass'
                  by_cases hsafe : getGColsSafe B' = true
                  · have hsafe' : getGColsSafe (clamp4 B) = true := hsafe
                    simp only [hsafe', Bool.not_true, Bool.false_eq_true, ite_false] at hpass'
                    rcases hmp_eq : mid4 B' with ⟨M, radii⟩
                    rw [hmp_eq] at hpass'
                    have hmp := mid4_props hx'
                    rw [hmp_eq] at hmp
                    dsimp only at hmp
                    obtain ⟨hm_in, hM_in, hrad⟩ := hmp
                    have hrM : boxInRange M = true := by
                      have h := mid4_boxInRange hbr hx'
                      rw [hmp_eq] at h
                      exact h
                    have hCz := inIV_getZIV hrM hm_in
                    let uR := (getZIV M).map clampMidVal
                    have hu_len : uR.length = 12 := by
                      dsimp [uR]; rw [List.length_map, hCz.length_eq, zListR_len]
                    have hu_nn : ∀ r ∈ uR, 0 ≤ r := by
                      intro r hr_mem
                      rcases List.mem_map.mp hr_mem with ⟨zi, _, rfl⟩
                      exact clampMidVal_nonneg zi
                    have huIV := inIV_clampMidList (getZIV M)
                    have hupIV : List.Forall₂ InIV (clampMidList (getZIV M)) (uR.map (· ^ (2 - 1))) := by
                      have hup_eq : uR.map (· ^ (2 - 1)) = uR := by simp
                      rw [hup_eq]; exact huIV
                    have hth : TangHyp B' x (fun i : Fin 4 => ((M.get i).l : ℝ) / S_val)
                        (getZIV M) (clampMidList (getZIV M)) (clampMidList (getZIV M))
                        (getGCols B').1 (getGCols B').2.1 (getGCols B').2.2.1 (getGCols B').2.2.2 radii uR 2 steps true := by
                      refine ⟨fun hf => False.elim (Bool.false_ne_true hf.symm), fun _ => ⟨hbr, hsafe, hx', hM_in, hrad, hu_len, hu_nn, hCz, huIV, hupIV, rfl⟩⟩
                    exact checkPassSteps_sound (tail - 2) 2 le_rfl ups steps high
                      (setHighSingle high (clampList0Zc (getZIV B'))) (setHighSingle high (clampList0Zc (getZIV B')))
                      (getZIV M) (clampMidList (getZIV M)) (clampMidList (getZIV M))
                      (getGCols B').1 (getGCols B').2.1 (getGCols B').2.2.1 (getGCols B').2.2.2 radii true B' x
                      (fun i : Fin 4 => ((M.get i).l : ℝ) / S_val) uR
                      hrange (by simpa using hrange) (fun e he => (hedge.1 e he).1) hh0_lt12 hh0_mem hh0_ge hth hpass' k' (by omega) (by omega) hk'4
                  · have hsf : getGColsSafe (clamp4 B) = false := Bool.eq_false_iff.mpr hsafe
                    simp [hsf] at hpass'
              have hup_mem : k' ∈ (List.range (tail + 1)).drop 4 := by
                have hlt : k' - 4 < ((List.range (tail + 1)).drop 4).length := by simp; omega
                have hget : ((List.range (tail + 1)).drop 4)[k' - 4]'hlt = k' := by
                  simp [List.getElem_drop]; omega
                rw [← hget]
                exact List.getElem_mem hlt
              have hup_le : ((refEnergyIV vn vd k').h : ℝ) ≤ (ups.getD (k' - 4) (-1) : ℝ) := by
                rw [List.all_eq_true] at hupOk
                exact_mod_cast (decide_eq_true_eq.mp (hupOk k' hup_mem))
              have href_iv : InIV (refEnergyIV vn vd k') ((3 / 4 : ℝ) ^ k' * shiftSum (antiprism v) k') :=
                inIV_refEnergy href_lt k'
              have hlt_s : (S_val : ℝ) * ((3 / 4 : ℝ) ^ k' * shiftSum (antiprism v) k') <
                  (S_val : ℝ) * ((3 / 4 : ℝ) ^ k' * shiftSum (signedHeights (x 0) (x 1) (x 2) (x 3)) k') := by
                rw [hdots k']
                exact lt_of_le_of_lt (le_trans href_iv.2 hup_le) hfin_lt
              exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hlt_s S_posR.le) (pow_nonneg (by norm_num) k')
            intro k hk4
            by_cases hkt : k < tail
            · exact hfinite k hk4 hkt
            · have htail_ge : tail ≤ k := by omega
              have ht_lt : (3 / 4 : ℝ) ^ tail * shiftSum (antiprism v) tail < (21 / 20 : ℝ) ^ tail := by
                have href_t : InIV (refEnergyIV vn vd tail) ((3 / 4 : ℝ) ^ tail * shiftSum (antiprism v) tail) :=
                  inIV_refEnergy href_lt tail
                have hpow_t := inIV_pow (inIV_rat 21 20 (by decide)) tail
                have hlt_int : ((refEnergyIV vn vd tail).h : ℝ) < ((ivPow zhiIV tail).l : ℝ) := by
                  exact_mod_cast htailOk.2
                have hpow_l : ((ivPow zhiIV tail).l : ℝ) ≤ (S_val : ℝ) * (21 / 20 : ℝ) ^ tail := by
                  simpa [zhiIV] using hpow_t.1
                have hmul := lt_of_le_of_lt href_t.2 (lt_of_lt_of_le hlt_int hpow_l)
                exact lt_of_mul_lt_mul_left hmul S_posR.le
              have hs_sh := antiprism_shell_le_one hv27 hv13
              have hmono : (3 / 4 : ℝ) ^ k * shiftSum (antiprism v) k ≤ (3 / 4 : ℝ) ^ tail * shiftSum (antiprism v) tail := by
                rw [antiprism_shiftSum (by linarith) hv13 k, antiprism_shiftSum (by linarith) hv13 tail]
                have hp1 := pow_le_pow_of_le_one hs_sh.1 hs_sh.2.1 htail_ge
                have hp2 := pow_le_pow_of_le_one hs_sh.2.2.1 hs_sh.2.2.2.1 htail_ge
                have hp3 := pow_le_pow_of_le_one hs_sh.2.2.2.2.1 hs_sh.2.2.2.2.2.1 htail_ge
                have hp4 := pow_le_pow_of_le_one hs_sh.2.2.2.2.2.2.1 hs_sh.2.2.2.2.2.2.2 htail_ge
                linarith
              have h21_mono : (21 / 20 : ℝ) ^ tail ≤ (21 / 20 : ℝ) ^ k :=
                pow_le_pow_right₀ (by norm_num) htail_ge
              have hx_ge : (21 / 20 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ k * shiftSum (signedHeights (x 0) (x 1) (x 2) (x 3)) k := by
                rw [hdots k]
                have h21_pow : (21 / 20 : ℝ) ^ k ≤ (zReal h0 x) ^ k :=
                  pow_le_pow_left₀ (by norm_num) hh0_ge k
                have hm_ge1 : 1 ≤ mMultR.getD h0 0 := by
                  simp only [highEdges, List.mem_cons, List.not_mem_nil, or_false] at hh0_he
                  rcases hh0_he with rfl | rfl | rfl | rfl | rfl <;> simp [mMultR] <;> norm_num
                have hterm_ge : (zReal h0 x) ^ k ≤ mMultR.getD h0 0 * (zReal h0 x) ^ k :=
                  le_mul_of_one_le_left (pow_nonneg (hedge.1 h0 hh0_lt12).1 k) hm_ge1
                have hsum_ge : mMultR.getD h0 0 * (zReal h0 x) ^ k ≤
                    (List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k))).sum := by
                  have hzw_len : (List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k))).length = 12 := by
                    have hm1 : mMultR.length = 12 := rfl
                    simp [List.length_zipWith, hm1, zListR_len]
                  have hterm_mem : mMultR.getD h0 0 * (zReal h0 x) ^ k ∈
                      List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k)) := by
                    have hl : h0 < (List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k))).length := by
                      rw [hzw_len]; exact hh0_lt12
                    refine List.mem_iff_getElem.mpr ⟨h0, hl, ?_⟩
                    have hl1 : h0 < mMultR.length := by change h0 < 12; exact hh0_lt12
                    have hl2 : h0 < ((zListR x).map (· ^ k)).length := by rw [List.length_map, zListR_len]; exact hh0_lt12
                    rw [List.getElem_zipWith, ← list_getD_eq_getElem mMultR 0 h0 hl1, List.getElem_map]
                    simp [zListR]
                  have hall_nn : ∀ t ∈ List.zipWith (· * ·) mMultR ((zListR x).map (· ^ k)), 0 ≤ t := by
                    intro t ht
                    rcases List.mem_iff_getElem.mp ht with ⟨e, he, rfl⟩
                    have he12 : e < 12 := by rw [← hzw_len]; exact he
                    have hl1 : e < mMultR.length := by change e < 12; exact he12
                    rw [List.getElem_zipWith, List.getElem_map]
                    have hm_nn : 0 ≤ mMultR[e] := by
                      interval_cases e <;> norm_num [mMultR]
                    have hz_e : ((zListR x)[e]'(by rw [zListR_len]; exact he12)) = zReal e x := by simp [zListR]
                    rw [hz_e]
                    exact mul_nonneg hm_nn (pow_nonneg (hedge.1 e he12).1 k)
                  exact List.single_le_sum hall_nn _ hterm_mem
                exact le_trans h21_pow (le_trans hterm_ge hsum_ge)
              have hlt_prod : (3 / 4 : ℝ) ^ k * shiftSum (antiprism v) k <
                  (3 / 4 : ℝ) ^ k * shiftSum (signedHeights (x 0) (x 1) (x 2) (x 3)) k :=
                lt_of_le_of_lt hmono (lt_of_lt_of_le ht_lt (le_trans h21_mono hx_ge))
              exact lt_of_mul_lt_mul_left hlt_prod (pow_nonneg (by norm_num) k)
        · have hmd_f : (refIdx == 0 || decide (refMdHis.getD refIdx 0 ≤ (mdIV B').l)) = false := Bool.eq_false_iff.mpr hmd
          have hmd_pos : (!(refIdx == 0 || decide (refMdHis.getD refIdx 0 ≤ (mdIV B').l))) = true := by
            rw [hmd_f]; rfl
          rw [hmd_pos] at hpass
          simp only [ite_true] at hpass
          exact absurd hpass Bool.false_ne_true
  · have hpre_f : (decide (refIdx < 11) && boxNonEmpty B' && boxInRange B') = false := Bool.eq_false_iff.mpr hpre
    have hpre_pos : (!(decide (refIdx < 11) && boxNonEmpty B' && boxInRange B')) = true := by
      rw [hpre_f]; rfl
    rw [hpre_pos] at hpass
    simp only [ite_true] at hpass
    exact absurd hpass Bool.false_ne_true

lemma checkTree_sound (hM701 : M701) : ∀ {B : Box4} {t : BoxTree},
    checkTree B t = true → ∀ {x : Fin 4 → ℝ}, InBox4 B x → Dom x →
      let X := signedHeights (x 0) (x 1) (x 2) (x 3)
      ∃ v ∈ heightTable,
        48 * (v - 1 / 3) ^ 2 ≤ moment X 1 + 4 + (moment X 2 - 20 / 3) ∧
        ∀ k : ℕ, 4 ≤ k → shiftSum (antiprism v) k < shiftSum X k
  | _, .bad, hbad, _, hx, hdom => absurd hbad (fun h => checkBad_sound h hx hdom)
  | _, .pass _ _, hpass, _, hx, hdom => checkPass_sound hM701 hpass hx hdom
  | B, .split ax mid l r, hsp, x, hx, hdom => by
    unfold checkTree at hsp
    simp only [Bool.and_eq_true] at hsp
    rcases inBox4_split hx ax mid with hl | hr
    · exact checkTree_sound hM701 hsp.1 hl hdom
    · exact checkTree_sound hM701 hsp.2 hr hdom

theorem verified_of_tree (hM701 : M701) {t : BoxTree} (ht : checkTree startBox4 t = true) : M703 := by
  intro a b c d hb0 hba hc0 hcd hda ha X hMax hDot
  have ha' : a ≤ (896 : ℝ) / 1000 := by norm_num at ha ⊢; linarith
  let x : Fin 4 → ℝ := ![a, b, c, d]
  have hx0 : x 0 = a := rfl
  have hx1 : x 1 = b := rfl
  have hx2 : x 2 = c := rfl
  have hx3 : x 3 = d := rfl
  have hdom : Dom x := by
    simpa only [Dom, hx0, hx1, hx2, hx3] using ⟨hb0, hba, hc0, hcd, hda, ha', hMax, hDot⟩
  have hx_start : InBox4 startBox4 x :=
    ⟨inDom_le_aMax (by linarith) ha', inDom_le_aMax hb0 (by linarith),
     inDom_le_aMax hc0 (by linarith), inDom_le_aMax (by linarith) (by linarith)⟩
  simpa only [X, hx0, hx1, hx2, hx3] using checkTree_sound hM701 ht hx_start hdom

end Sphere.Work.M703
