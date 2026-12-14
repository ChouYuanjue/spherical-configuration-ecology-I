import SphereTasks.Part6
import SphereTasks.Common
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

namespace Sphere.Work.M630

open Sphere Sphere.Tasks

def S_nat : ℕ := 17592186044416
def S_val : ℤ := 17592186044416
def ERR_V : ℤ := 2088

lemma S_posZ : (0 : ℤ) < S_val := by decide
lemma S_posR : (0 : ℝ) < S_val := by unfold S_val; norm_num
lemma S_nat_eq : (S_nat : ℝ) = (S_val : ℝ) := by unfold S_nat S_val; norm_num

def fdivLo (a b : ℤ) : ℤ := a / b
def fdivHi (a b : ℤ) : ℤ := -((-a) / b)

structure IV where
  l : ℤ
  h : ℤ

def ivC (c : ℤ) : IV := ⟨c, c⟩
def ivAdd (a b : IV) : IV := ⟨a.l + b.l, a.h + b.h⟩
def ivSub (a b : IV) : IV := ⟨a.l - b.h, a.h - b.l⟩
def ivNeg (a : IV) : IV := ⟨-a.h, -a.l⟩
def ivMax0 (a : IV) : IV := ⟨max 0 a.l, max 0 a.h⟩
def ivClamp01 (a : IV) : IV := ⟨min S_val (max 0 a.l), min S_val (max 0 a.h)⟩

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
  [1125899906842624, 562949953421312, 281474976710656, 140737488355328,
   70368744177664, 35184372088832, 17592186044416, 8796093022208,
   4398046511104, 2199023255552, 1099511627776, 549755813888,
   274877906944, 137438953472, 68719476736, 34359738368,
   17179869184, 8589934592, 4294967296, 2147483648,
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
  unfold ivSqrtLo
  dsimp only
  split_ifs with h
  · simpa [sq] using h
  · simp

lemma lt_ivSqrtHi_sq (n : ℕ) : n < ivSqrtHi n ^ 2 := by
  unfold ivSqrtHi
  dsimp only
  split_ifs with h
  · simpa [sq] using h
  · rw [sq]; nlinarith

def ivSqrt (a : IV) : IV :=
  ⟨if a.l ≤ 0 then 0 else (ivSqrtLo (a.l.toNat * S_nat) : ℤ),
   if a.h ≤ 0 then 0 else (ivSqrtHi (a.h.toNat * S_nat) : ℤ)⟩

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

lemma inIV_S : InIV (ivC S_val) 1 := by simp [InIV, ivC]

lemma inIV_mono {a b : IV} {x : ℝ} (hab : b.l ≤ a.l ∧ a.h ≤ b.h) (hx : InIV a x) : InIV b x :=
  ⟨le_trans (by exact_mod_cast hab.1) hx.1, le_trans hx.2 (by exact_mod_cast hab.2)⟩

lemma inIV_add {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) : InIV (ivAdd a b) (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp [ivAdd] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma inIV_sub {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) : InIV (ivSub a b) (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp [ivSub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma inIV_neg {a : IV} {x : ℝ} (hx : InIV a x) : InIV (ivNeg a) (-x) := by
  refine ⟨?_, ?_⟩ <;> simp [ivNeg] <;> linarith [hx.1, hx.2]

lemma inIV_half {a : IV} {x : ℝ} (hx : InIV a x) :
    InIV ⟨fdivLo a.l 2, fdivHi a.h 2⟩ (x / 2) := by
  have h2Z : (0 : ℤ) < 2 := by decide
  have fl := fdivLo_le (a := a.l) h2Z
  have fh := le_fdivHi (a := a.h) h2Z
  norm_num at fl fh
  have hmul : (S_val : ℝ) * (x / 2) = ((S_val : ℝ) * x) / 2 := by ring
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma inIV_quarter {a : IV} {x : ℝ} (hx : InIV a x) :
    InIV ⟨fdivLo a.l 4, fdivHi a.h 4⟩ (x / 4) := by
  have h4Z : (0 : ℤ) < 4 := by decide
  have fl := fdivLo_le (a := a.l) h4Z
  have fh := le_fdivHi (a := a.h) h4Z
  norm_num at fl fh
  have hmul : (S_val : ℝ) * (x / 4) = ((S_val : ℝ) * x) / 4 := by ring
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma inIV_two {a : IV} {x : ℝ} (hx : InIV a x) :
    InIV ⟨2 * a.l, 2 * a.h⟩ (2 * x) := by
  have hmul : (S_val : ℝ) * (2 * x) = 2 * ((S_val : ℝ) * x) := by ring
  refine ⟨?_, ?_⟩ <;> push_cast <;> linarith [hx.1, hx.2]

lemma inIV_four {a : IV} {x : ℝ} (hx : InIV a x) :
    InIV ⟨4 * a.l, 4 * a.h⟩ (4 * x) := by
  have hmul : (S_val : ℝ) * (4 * x) = 4 * ((S_val : ℝ) * x) := by ring
  refine ⟨?_, ?_⟩ <;> push_cast <;> linarith [hx.1, hx.2]

lemma inIV_max0 {a : IV} {x : ℝ} (hx : InIV a x) : InIV (ivMax0 a) (max 0 x) := by
  unfold InIV ivMax0
  have hs : (0 : ℝ) < S_val := S_posR
  rcases le_total 0 x with hx0 | hx0
  · rw [max_eq_right hx0]
    refine ⟨?_, le_trans hx.2 (by exact_mod_cast le_max_right (0 : ℤ) a.h)⟩
    push_cast; exact max_le (mul_nonneg hs.le hx0) hx.1
  · rw [max_eq_left hx0]
    have hSx : (S_val : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hx0
    have hl : a.l ≤ 0 := by exact_mod_cast (show (a.l : ℝ) ≤ 0 by linarith [hx.1, hSx])
    refine ⟨?_, ?_⟩
    · have : max 0 a.l = 0 := max_eq_left hl; simp [this]
    · simp

lemma inIV_clamp01 {a : IV} {x : ℝ} (hx : InIV a x) : InIV (ivClamp01 a) (min 1 (max 0 x)) := by
  have hm := inIV_max0 hx
  unfold InIV ivClamp01
  set y := max 0 x
  have hs : (0 : ℝ) < S_val := S_posR
  rcases le_total y 1 with hy1 | hy1
  · rw [min_eq_right hy1]
    refine ⟨le_trans (by exact_mod_cast min_le_right S_val (max 0 a.l)) hm.1, ?_⟩
    rcases le_total S_val (max 0 a.h) with hmh | hmh
    · rw [min_eq_left hmh]
      exact le_trans (mul_le_mul_of_nonneg_left hy1 hs.le) (by simp)
    · rw [min_eq_right hmh]; exact hm.2
  · rw [min_eq_left hy1]
    have hSy : (S_val : ℝ) ≤ (S_val : ℝ) * y := le_mul_of_one_le_right hs.le hy1
    have hh : S_val ≤ max 0 a.h := by exact_mod_cast le_trans hSy hm.2
    refine ⟨?_, ?_⟩
    · dsimp only; rw [mul_one]; exact_mod_cast min_le_left S_val (max 0 a.l)
    · rw [min_eq_left hh]; simp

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

lemma inIV_sq {a : IV} {x : ℝ} (hx : InIV a x) : InIV (ivSq a) (x * x) := by
  have hs := S_posR
  have hsq_eq : ((S_val : ℝ) * x) * ((S_val : ℝ) * x) = (S_val : ℝ) * ((S_val : ℝ) * (x * x)) := by ring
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
    push_cast at hfh hp2
    dsimp only
    exact ⟨mul_nonneg hs.le (mul_self_nonneg x), le_of_mul_le_mul_left (by linarith) hs⟩

lemma inIV_divPos {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) (hb : 0 < b.l) :
    InIV (ivDivPos a b) (x / y) := by
  have hs := S_posR
  have hblZ : (0 : ℤ) < b.l := hb
  have hbhZ : (0 : ℤ) < b.h := lt_of_lt_of_le hb (by
    have : (b.l : ℝ) ≤ b.h := le_trans hy.1 hy.2
    exact_mod_cast this)
  have hblR : (0 : ℝ) < b.l := by exact_mod_cast hblZ
  have hypos : 0 < y := by
    have : 0 < (S_val : ℝ) * y := lt_of_lt_of_le hblR hy.1
    exact pos_of_mul_pos_right this hs.le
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

lemma inIV_divConst {a : IV} {x : ℝ} {k : ℤ} (hk : 0 < k) (hx : InIV a x) :
    InIV (ivDivPos a (ivC (k * S_val))) (x / (k : ℝ)) := by
  have hb : InIV (ivC (k * S_val)) (k : ℝ) := by
    refine ⟨?_, ?_⟩ <;> simp [ivC, mul_comm]
  exact inIV_divPos hx hb (mul_pos hk S_posZ)

lemma inIV_sqrt {a : IV} {x : ℝ} (hx : InIV a x) (hx0 : 0 ≤ x) :
    InIV (ivSqrt a) (Real.sqrt x) := by
  have hs := S_posR
  have hsq : (S_val : ℝ) * Real.sqrt x ≥ 0 := mul_nonneg hs.le (Real.sqrt_nonneg x)
  unfold InIV ivSqrt
  constructor <;> dsimp only
  · split_ifs with hl
    · simp; exact hsq
    · have hl0 : 0 < a.l := lt_of_not_ge hl
      have hsq_le : (ivSqrtLo (a.l.toNat * S_nat) : ℝ) ^ 2 ≤ ((S_val : ℝ) * Real.sqrt x) ^ 2 := by
        have hm' : (ivSqrtLo (a.l.toNat * S_nat)) ^ 2 ≤ a.l.toNat * S_nat := ivSqrtLo_sq_le _
        have hmr : ((ivSqrtLo (a.l.toNat * S_nat) : ℝ) ^ 2) ≤ ((a.l.toNat * S_nat : ℕ) : ℝ) := by
          exact_mod_cast hm'
        have hto : ((a.l.toNat : ℕ) : ℝ) = (a.l : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hl0)
        have hcalc : ((a.l.toNat * S_nat : ℕ) : ℝ) = (a.l : ℝ) * (S_val : ℝ) := by
          push_cast; rw [hto, S_nat_eq]
        rw [hcalc] at hmr
        calc ((ivSqrtLo (a.l.toNat * S_nat) : ℝ) ^ 2)
            ≤ (a.l : ℝ) * (S_val : ℝ) := hmr
          _ ≤ ((S_val : ℝ) * x) * (S_val : ℝ) := mul_le_mul_of_nonneg_right hx.1 hs.le
          _ = ((S_val : ℝ) * Real.sqrt x) ^ 2 := by rw [mul_pow, Real.sq_sqrt hx0]; ring
      have heq : ((ivSqrtLo (a.l.toNat * S_nat) : ℤ) : ℝ) = (ivSqrtLo (a.l.toNat * S_nat) : ℝ) := by push_cast; rfl
      nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (ivSqrtLo (a.l.toNat * S_nat) : ℝ)), hsq, heq]
  · split_ifs with hh
    · have hh0 : (a.h : ℝ) ≤ 0 := by exact_mod_cast hh
      have hx_le0 : (S_val : ℝ) * x ≤ 0 := le_trans hx.2 hh0
      have hx0' : x ≤ 0 := by
        by_contra hxpos; push Not at hxpos; linarith [mul_pos hs hxpos]
      have hxeq : x = 0 := le_antisymm hx0' hx0
      simp [hxeq]
    · have hh0 : 0 < a.h := lt_of_not_ge hh
      have hlt' : a.h.toNat * S_nat < (ivSqrtHi (a.h.toNat * S_nat)) ^ 2 := lt_ivSqrtHi_sq _
      have hlt_r : ((a.h.toNat * S_nat : ℕ) : ℝ) < ((ivSqrtHi (a.h.toNat * S_nat) : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hlt'
      have hto : ((a.h.toNat : ℕ) : ℝ) = (a.h : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hh0)
      have hcalc : ((a.h.toNat * S_nat : ℕ) : ℝ) = (a.h : ℝ) * (S_val : ℝ) := by
        push_cast; rw [hto, S_nat_eq]
      rw [hcalc] at hlt_r
      have hsq_lt : ((S_val : ℝ) * Real.sqrt x) ^ 2 < ((ivSqrtHi (a.h.toNat * S_nat) : ℤ) : ℝ) ^ 2 := by
        calc ((S_val : ℝ) * Real.sqrt x) ^ 2 = ((S_val : ℝ) * x) * (S_val : ℝ) := by
                rw [mul_pow, Real.sq_sqrt hx0]; ring
          _ ≤ (a.h : ℝ) * (S_val : ℝ) := mul_le_mul_of_nonneg_right hx.2 hs.le
          _ < ((ivSqrtHi (a.h.toNat * S_nat) : ℕ) : ℝ) ^ 2 := hlt_r
          _ = ((ivSqrtHi (a.h.toNat * S_nat) : ℤ) : ℝ) ^ 2 := by push_cast; rfl
      nlinarith [hsq, show (0 : ℝ) ≤ (ivSqrtHi (a.h.toNat * S_nat) : ℤ) by positivity]

noncomputable def expHalfSum (n : ℕ) (t : ℝ) : ℝ := ∑ m ∈ Finset.range n, (t / 2) ^ m / (m.factorial : ℝ)
noncomputable def p11Real (t : ℝ) : ℝ := 2 * expHalfSum 12 t
noncomputable def p11D1 (t : ℝ) : ℝ := expHalfSum 11 t
noncomputable def p11D2 (t : ℝ) : ℝ := (1 / 2 : ℝ) * expHalfSum 10 t

noncomputable def cosh5Real (d : ℝ) : ℝ := ∑ k ∈ Finset.range 6, (d / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)
noncomputable def cosh5D1 (d : ℝ) : ℝ := (1 / 2 : ℝ) * ∑ k ∈ Finset.range 5, (d / 2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
noncomputable def cosh5D2 (d : ℝ) : ℝ := (1 / 4 : ℝ) * ∑ k ∈ Finset.range 5, (d / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)

private lemma hasDerivAt_half_pow_div (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (x / 2) ^ (k + 1) / ((k + 1).factorial : ℝ))
      ((t / 2) ^ k / (2 * (k.factorial : ℝ))) t := by
  have hp : HasDerivAt (fun x : ℝ => (x / 2) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (t / 2) ^ k * (1 / 2)) t := by
    exact (((hasDerivAt_id t).div_const (2 : ℝ)).pow (k + 1)).congr_deriv (by simp)
  exact (hp.div_const ((k + 1).factorial : ℝ)).congr_deriv (by
    rw [Nat.factorial_succ]; push_cast
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have hfk : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp)

lemma hasDerivAt_expHalfSum (n : ℕ) (t : ℝ) :
    HasDerivAt (expHalfSum (n + 1)) ((1 / 2 : ℝ) * expHalfSum n t) t := by
  induction n with
  | zero =>
    have hc : expHalfSum 1 = fun _ => (1 : ℝ) := by ext x; simp [expHalfSum]
    rw [hc]; simp [expHalfSum, hasDerivAt_const]
  | succ n ih =>
    have hsplit : expHalfSum (n + 2) = fun x => expHalfSum (n + 1) x + (x / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      ext x; exact Finset.sum_range_succ _ (n + 1)
    rw [hsplit]
    convert ih.add (hasDerivAt_half_pow_div n t) using 1
    unfold expHalfSum; rw [Finset.sum_range_succ]; ring

lemma hasDerivAt_p11Real (t : ℝ) : HasDerivAt p11Real (p11D1 t) t := by
  unfold p11Real p11D1
  convert (hasDerivAt_expHalfSum 11 t).const_mul (2 : ℝ) using 1; ring

lemma hasDerivAt_p11D1 (t : ℝ) : HasDerivAt p11D1 (p11D2 t) t := by
  unfold p11D1 p11D2; exact hasDerivAt_expHalfSum 10 t

private lemma hasDerivAt_evenSum (n : ℕ) (d : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range (n + 1), (x / 2) ^ (2 * k) / ((2 * k).factorial : ℝ))
      ((1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (d / 2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) d := by
  induction n with
  | zero =>
    have hc : (fun x : ℝ => ∑ k ∈ Finset.range 1, (x / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) = fun _ => (1 : ℝ) := by
      ext x; simp
    rw [hc]; simp [hasDerivAt_const]
  | succ n ih =>
    have hsplit : (fun x : ℝ => ∑ k ∈ Finset.range (n + 2), (x / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) =
        fun x => (∑ k ∈ Finset.range (n + 1), (x / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) +
          (x / 2) ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) := by
      ext x; rw [Finset.sum_range_succ]; congr 1
    rw [hsplit]
    convert ih.add (hasDerivAt_half_pow_div (2 * n + 1) d) using 1
    rw [Finset.sum_range_succ]; ring

private lemma hasDerivAt_oddSum (n : ℕ) (d : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range n, (x / 2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
      ((1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (d / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) d := by
  induction n with
  | zero => simp [hasDerivAt_const]
  | succ n ih =>
    have hsplit : (fun x : ℝ => ∑ k ∈ Finset.range (n + 1), (x / 2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) =
        fun x => (∑ k ∈ Finset.range n, (x / 2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) +
          (x / 2) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
      ext x; rw [Finset.sum_range_succ]
    rw [hsplit]
    convert ih.add (hasDerivAt_half_pow_div (2 * n) d) using 1
    rw [Finset.sum_range_succ]; ring

lemma hasDerivAt_cosh5Real (d : ℝ) : HasDerivAt cosh5Real (cosh5D1 d) d := hasDerivAt_evenSum 5 d

lemma hasDerivAt_cosh5D1 (d : ℝ) : HasDerivAt cosh5D1 (cosh5D2 d) d := by
  unfold cosh5D1 cosh5D2
  convert (hasDerivAt_oddSum 5 d).const_mul (1 / 2 : ℝ) using 1; ring

private lemma evenSum_eq_sum (n : ℕ) (x : ℝ) :
    ∑ m ∈ Finset.range (2 * n), x ^ m / (m.factorial : ℝ) +
    ∑ m ∈ Finset.range (2 * n), (-x) ^ m / (m.factorial : ℝ) =
    2 * ∑ k ∈ Finset.range n, x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (-x) ^ (2 * n) = x ^ (2 * n) := by rw [pow_mul, neg_sq, ← pow_mul]
    have h2 : (-x) ^ (2 * n + 1) = -(x ^ (2 * n + 1)) := by rw [pow_succ, h1]; ring
    simp only [h1, h2, neg_div, mul_add]
    linarith

private lemma oddSum_eq_sub (n : ℕ) (x : ℝ) :
    ∑ m ∈ Finset.range (2 * n + 1), x ^ m / (m.factorial : ℝ) -
    ∑ m ∈ Finset.range (2 * n + 1), (-x) ^ m / (m.factorial : ℝ) =
    2 * ∑ k ∈ Finset.range n, x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : ∀ f : ℕ → ℝ, ∑ m ∈ Finset.range (2 * (n + 1) + 1), f m =
        (∑ m ∈ Finset.range (2 * n + 1), f m) + f (2 * n + 1) + f (2 * n + 2) := fun f => by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [hsplit _, hsplit _, Finset.sum_range_succ (fun k => x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) n]
    have h1 : (-x) ^ (2 * n + 1) = -(x ^ (2 * n + 1)) := by rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    have h2 : (-x) ^ (2 * n + 2) = x ^ (2 * n + 2) := by
      rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, neg_sq, ← pow_mul]
    rw [h1, h2, neg_div]
    linarith

lemma p11_bound {t : ℝ} (ht : |t| ≤ 1) :
    |softSeven t - p11Real t| ≤ (40 : ℝ) / (S_val : ℝ) := by
  have hx : |t / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith
  have hb := Real.exp_bound hx (by decide : 0 < 12)
  have hp : softSeven t - p11Real t =
      2 * (Real.exp (t / 2) - ∑ m ∈ Finset.range 12, (t / 2) ^ m / (m.factorial : ℝ)) := by
    unfold softSeven p11Real expHalfSum; ring
  rw [hp, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have hpow : |t / 2| ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := by
    apply pow_le_pow_left₀ (abs_nonneg _); rw [abs_div, abs_two]; linarith
  have hfac : (12 : ℕ).succ / ((12 : ℕ).factorial * (12 : ℝ)) > 0 := by positivity
  calc 2 * |Real.exp (t / 2) - ∑ m ∈ Finset.range 12, (t / 2) ^ m / (m.factorial : ℝ)|
      ≤ 2 * (|t / 2| ^ 12 * ((12 : ℕ).succ / ((12 : ℕ).factorial * (12 : ℝ)))) := by linarith
    _ ≤ 2 * ((1 / 2 : ℝ) ^ 12 * ((12 : ℕ).succ / ((12 : ℕ).factorial * (12 : ℝ)))) := by gcongr
    _ ≤ (40 : ℝ) / (S_val : ℝ) := by unfold S_val; norm_num [Nat.factorial]

lemma cosh5_bound {d : ℝ} (hd : |d| ≤ 1) :
    |Real.cosh (d / 2) - cosh5Real d| ≤ (16 : ℝ) / (S_val : ℝ) := by
  have hx1 : |d / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith
  have hx2 : |-(d / 2)| ≤ 1 := by rw [abs_neg]; exact hx1
  have hb1 := Real.exp_bound hx1 (by decide : 0 < 12)
  have hb2 := Real.exp_bound hx2 (by decide : 0 < 12)
  have hsum := evenSum_eq_sum 6 (d / 2)
  have hcosh : Real.cosh (d / 2) - cosh5Real d =
      ((Real.exp (d / 2) - ∑ m ∈ Finset.range 12, (d / 2) ^ m / (m.factorial : ℝ)) +
       (Real.exp (-(d / 2)) - ∑ m ∈ Finset.range 12, (-(d / 2)) ^ m / (m.factorial : ℝ))) / 2 := by
    rw [Real.cosh_eq]; unfold cosh5Real; linarith [hsum]
  have hpow : |d / 2| ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := by
    apply pow_le_pow_left₀ (abs_nonneg _); rw [abs_div, abs_two]; linarith
  have hpow2 : |-(d / 2)| ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := by rw [abs_neg]; exact hpow
  have h1 : |Real.exp (d / 2) - ∑ m ∈ Finset.range 12, (d / 2) ^ m / (m.factorial : ℝ)| ≤
      (1 / 2 : ℝ) ^ 12 * ((12 : ℕ).succ / ((12 : ℕ).factorial * (12 : ℝ))) :=
    le_trans hb1 (mul_le_mul_of_nonneg_right hpow (by positivity))
  have h2 : |Real.exp (-(d / 2)) - ∑ m ∈ Finset.range 12, (-(d / 2)) ^ m / (m.factorial : ℝ)| ≤
      (1 / 2 : ℝ) ^ 12 * ((12 : ℕ).succ / ((12 : ℕ).factorial * (12 : ℝ))) :=
    le_trans hb2 (mul_le_mul_of_nonneg_right hpow2 (by positivity))
  have htri : |Real.cosh (d / 2) - cosh5Real d| ≤
      (|Real.exp (d / 2) - ∑ m ∈ Finset.range 12, (d / 2) ^ m / (m.factorial : ℝ)| +
       |Real.exp (-(d / 2)) - ∑ m ∈ Finset.range 12, (-(d / 2)) ^ m / (m.factorial : ℝ)|) / 2 := by
    rw [hcosh, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  have hnum : ((1 / 2 : ℝ) ^ 12 * ((12 : ℕ).succ / ((12 : ℕ).factorial * (12 : ℝ)))) ≤ (16 : ℝ) / (S_val : ℝ) := by
    unfold S_val; norm_num [Nat.factorial]
  linarith

lemma cosh5Real_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : cosh5Real a ≤ cosh5Real b := by
  unfold cosh5Real
  refine Finset.sum_le_sum fun k _ => ?_
  gcongr

lemma cosh5Real_nonneg (d : ℝ) : 0 ≤ cosh5Real d := by
  unfold cosh5Real
  refine Finset.sum_nonneg fun k _ => ?_
  apply div_nonneg; rw [pow_mul]; positivity; positivity

private lemma exp_one_lt_289 : Real.exp 1 < (289 / 100 : ℝ) := by
  have hb := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by decide : 0 < 5)
  have h1 := (abs_sub_le_iff.1 hb).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1
  linarith

lemma cosh5_upper {d : ℝ} (hd : |d| ≤ 1) : cosh5Real d ≤ 2 := by
  have hb := (abs_sub_le_iff.1 (cosh5_bound hd)).2
  have ha := abs_le.1 hd
  have hp1 : Real.exp (d / 2) * Real.exp (d / 2) = Real.exp d := by rw [← Real.exp_add]; ring_nf
  have hp2 : Real.exp (-(d / 2)) * Real.exp (-(d / 2)) = Real.exp (-d) := by rw [← Real.exp_add]; ring_nf
  have hlt1 : Real.exp d < (289 / 100 : ℝ) := lt_of_le_of_lt (Real.exp_le_exp.2 ha.2) exp_one_lt_289
  have hlt2 : Real.exp (-d) < (289 / 100 : ℝ) := lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) exp_one_lt_289
  have h1 : Real.exp (d / 2) < 17 / 10 := by
    by_contra h; push Not at h
    have hsq : (289 / 100 : ℝ) ≤ Real.exp (d / 2) * Real.exp (d / 2) := by nlinarith
    linarith
  have h2 : Real.exp (-(d / 2)) < 17 / 10 := by
    by_contra h; push Not at h
    have hsq : (289 / 100 : ℝ) ≤ Real.exp (-(d / 2)) * Real.exp (-(d / 2)) := by nlinarith
    linarith
  have hcs : Real.cosh (d / 2) < 17 / 10 := by rw [Real.cosh_eq]; linarith
  have hss : (16 : ℝ) / (S_val : ℝ) < 1 / 10 := by unfold S_val; norm_num
  linarith

lemma edge_poly_lower {s d : ℝ} (hs : |s| ≤ 1) (hd : |d| ≤ 1) :
    4 * p11Real s * cosh5Real d - (576 : ℝ) / (S_val : ℝ) ≤ 4 * softSeven s * Real.cosh (d / 2) := by
  have hsR := S_posR
  have hp := abs_sub_le_iff.1 (p11_bound hs)
  have hc := abs_sub_le_iff.1 (cosh5_bound hd)
  have hc_u := cosh5_upper hd
  have hc_nn := cosh5Real_nonneg d
  have hs_nn : 0 ≤ softSeven s := by unfold softSeven; positivity
  set e1 : ℝ := (40 : ℝ) / (S_val : ℝ)
  set e2 : ℝ := (16 : ℝ) / (S_val : ℝ)
  have hsoft : p11Real s - e1 ≤ softSeven s := by linarith [hp.2]
  have hcosh : cosh5Real d - e2 ≤ Real.cosh (d / 2) := by linarith [hc.2]
  have h1 : (p11Real s - e1) * cosh5Real d ≤ softSeven s * cosh5Real d := mul_le_mul_of_nonneg_right hsoft hc_nn
  have h2 : softSeven s * (cosh5Real d - e2) ≤ softSeven s * Real.cosh (d / 2) := mul_le_mul_of_nonneg_left hcosh hs_nn
  have hsoft_u : softSeven s ≤ 4 := by
    have hexp : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by rw [← Real.exp_add]; ring_nf
    have hlt := lt_of_le_of_lt (Real.exp_le_exp.2 (abs_le.1 hs).2) exp_one_lt_289
    have he2 : Real.exp (s / 2) < 2 := by
      by_contra h; push Not at h
      have hsq : (4 : ℝ) ≤ Real.exp (s / 2) * Real.exp (s / 2) := by nlinarith
      linarith
    unfold softSeven; linarith
  have hmult1 : e1 * cosh5Real d ≤ e1 * 2 := mul_le_mul_of_nonneg_left hc_u (by unfold e1; positivity)
  have hmult2 : softSeven s * e2 ≤ 4 * e2 := mul_le_mul_of_nonneg_right hsoft_u (by unfold e2; positivity)
  have htot : p11Real s * cosh5Real d - (e1 * 2 + 4 * e2) ≤ softSeven s * Real.cosh (d / 2) := by linarith
  have herr : 4 * (e1 * 2 + 4 * e2) = (576 : ℝ) / (S_val : ℝ) := by unfold e1 e2; ring
  linarith

lemma sinhc_bound {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    Real.sinh u / u ≤ 1 + u ^ 2 / 6 + u ^ 4 / 100 := by
  have hux : |u| ≤ 1 := by rw [abs_of_pos hu0]; linarith
  have hux2 : |-u| ≤ 1 := by rw [abs_neg]; exact hux
  have hb1 := Real.exp_bound hux (by decide : 0 < 5)
  have hb2 := Real.exp_bound hux2 (by decide : 0 < 5)
  have hdiff := oddSum_eq_sub 2 u
  have hsim : ∑ k ∈ Finset.range 2, u ^ (2 * k + 1) / ↑(2 * k + 1).factorial = u + u ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hsim] at hdiff
  have h5 : (5 : ℕ) = 2 * 2 + 1 := by decide
  have hsinh : Real.sinh u - (u + u ^ 3 / 6) =
      ((Real.exp u - ∑ m ∈ Finset.range 5, u ^ m / ↑m.factorial) -
       (Real.exp (-u) - ∑ m ∈ Finset.range 5, (-u) ^ m / ↑m.factorial)) / 2 := by
    rw [Real.sinh_eq]; rw [← h5] at hdiff; linarith [hdiff]
  rw [abs_of_pos hu0] at hb1
  rw [abs_neg, abs_of_pos hu0] at hb2
  norm_num [Nat.factorial] at hb1 hb2
  have hsinh_le : Real.sinh u ≤ u + u ^ 3 / 6 + u ^ 5 / 100 := by
    have h1 := (abs_sub_le_iff.1 hb1).1
    have h2 := (abs_sub_le_iff.1 hb2).2
    linarith
  exact (div_le_iff₀ hu0).2 (by nlinarith : Real.sinh u ≤ (1 + u ^ 2 / 6 + u ^ 4 / 100) * u)

private lemma hasDerivAt_sinh' (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h : Real.sinh = fun z : ℝ => (Real.exp z - Real.exp (-z)) / 2 := funext Real.sinh_eq
  rw [h]
  exact (((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2).congr_deriv
    (by rw [Real.cosh_eq]; ring)

private lemma hasDerivAt_cosh' (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h : Real.cosh = fun z : ℝ => (Real.exp z + Real.exp (-z)) / 2 := funext Real.cosh_eq
  rw [h]
  exact (((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2).congr_deriv
    (by rw [Real.sinh_eq]; ring)

private lemma differentiable_sinh' : Differentiable ℝ Real.sinh := fun x => (hasDerivAt_sinh' x).differentiableAt
private lemma differentiable_cosh' : Differentiable ℝ Real.cosh := fun x => (hasDerivAt_cosh' x).differentiableAt
private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]; have := Real.exp_le_exp.2 (by linarith : -x ≤ x); linarith

private lemma sinh_div_mono {x R : ℝ} (hx : 0 < x) (hR : x ≤ R) :
    Real.sinh x / x ≤ Real.sinh R / R := by
  have hs1 : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ u * Real.cosh u - Real.sinh u := by
    intro u hu
    let ψ : ℝ → ℝ := fun z => z * Real.cosh z - Real.sinh z
    have hmono : MonotoneOn ψ (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuousOn_id.mul differentiable_cosh'.continuous.continuousOn).sub differentiable_sinh'.continuous.continuousOn
      · exact (differentiableOn_id.mul differentiable_cosh'.differentiableOn).sub differentiable_sinh'.differentiableOn
      · intro z hz
        rw [interior_Ici] at hz
        have hdz : HasDerivAt ψ (z * Real.sinh z) z := by
          have h1 := ((hasDerivAt_id z).mul (hasDerivAt_cosh' z)).sub (hasDerivAt_sinh' z)
          exact h1.congr_deriv (by dsimp; ring)
        rw [hdz.deriv]; exact mul_nonneg (le_of_lt hz) (sinh_nonneg_of_nonneg (le_of_lt hz))
    simpa [ψ] using hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt hu)) (le_of_lt hu)
  let g : ℝ → ℝ := fun u => Real.sinh u / u
  have hmg : MonotoneOn g (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact ContinuousOn.div differentiable_sinh'.continuous.continuousOn continuousOn_id (fun u (hu : u ∈ Set.Ioi 0) => ne_of_gt (Set.mem_Ioi.mp hu))
    · exact DifferentiableOn.div differentiable_sinh'.differentiableOn differentiableOn_id (fun u hu => ne_of_gt (Set.mem_Ioi.mp (interior_subset hu)))
    · intro u hu
      rw [isOpen_Ioi.interior_eq] at hu
      have hu' : 0 < u := hu
      have hdg : HasDerivAt g ((u * Real.cosh u - Real.sinh u) / u ^ 2) u := by
        have h1 := (hasDerivAt_sinh' u).div (hasDerivAt_id u) (ne_of_gt hu')
        exact h1.congr_deriv (by dsimp; ring)
      rw [hdg.deriv]; exact div_nonneg (hs1 u hu') (sq_nonneg u)
  exact hmg hx (lt_of_lt_of_le hx hR) hR

lemma cosh_diff_bound {b c δ : ℝ} (hb : 0 ≤ b) (hδ0 : 0 ≤ δ) (hδc : δ ≤ c) (hbc : b * c ≤ 1 / 2) :
    Real.cosh (b * c) - Real.cosh (b * δ) ≤
      (b ^ 2 / 2) * (1 + (b * c) ^ 2 / 6 + (b * c) ^ 4 / 100) * (c ^ 2 - δ ^ 2) := by
  by_cases hR0 : b * c = 0
  · rcases mul_eq_zero.1 hR0 with hb0 | hc0
    · simp [hb0]
    · have hδz : δ = 0 := le_antisymm (hc0 ▸ hδc) hδ0; simp [hc0, hδz]
  · have hRpos : 0 < b * c := lt_of_le_of_ne (mul_nonneg hb (le_trans hδ0 hδc)) (Ne.symm hR0)
    have hsc := sinhc_bound hRpos hbc
    let R := b * c; let L := b * δ; let k := Real.sinh R / R
    let F : ℝ → ℝ := fun u => Real.cosh u - (k / 2) * u ^ 2
    have hanti : AntitoneOn F (Set.Icc 0 R) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 R)
      · exact differentiable_cosh'.continuous.continuousOn.sub (continuousOn_const.mul (continuousOn_id.pow 2))
      · exact differentiable_cosh'.differentiableOn.sub ((differentiableOn_const (k / 2)).mul (differentiableOn_id.pow 2))
      · intro u hu
        rw [interior_Icc] at hu
        have hu1 : 0 < u := hu.1; have hu2 : u < R := hu.2
        have hd : HasDerivAt F (Real.sinh u - k * u) u := by
          have h1 := (hasDerivAt_cosh' u).sub (((hasDerivAt_id u).pow 2).const_mul (k / 2))
          exact h1.congr_deriv (by norm_num; ring)
        rw [hd.deriv]
        have : Real.sinh u ≤ k * u := (div_le_iff₀ hu1).1 (sinh_div_mono hu1 (le_of_lt hu2))
        linarith
    have hFLR : F R ≤ F L := hanti ⟨mul_nonneg hb hδ0, mul_le_mul_of_nonneg_left hδc hb⟩ ⟨le_of_lt hRpos, le_rfl⟩ (mul_le_mul_of_nonneg_left hδc hb)
    have hdiff1 : Real.cosh R - Real.cosh L ≤ (k / 2) * (R ^ 2 - L ^ 2) := by unfold F at hFLR; linarith
    have hdiff2 : (k / 2) * (R ^ 2 - L ^ 2) ≤ ((1 + R ^ 2 / 6 + R ^ 4 / 100) / 2) * (R ^ 2 - L ^ 2) := by
      have hnn : 0 ≤ R ^ 2 - L ^ 2 := by
        have hLR : L ≤ R := mul_le_mul_of_nonneg_left hδc hb; have hL0 : 0 ≤ L := mul_nonneg hb hδ0; nlinarith
      gcongr
    have hcalc : ((1 + R ^ 2 / 6 + R ^ 4 / 100) / 2) * (R ^ 2 - L ^ 2) =
        (b ^ 2 / 2) * (1 + (b * c) ^ 2 / 6 + (b * c) ^ 4 / 100) * (c ^ 2 - δ ^ 2) := by dsimp [R, L]; ring
    linarith

lemma planar_det_ineq {g0 g1 g2 c0 c1 c2 clo0 clo1 clo2 r0 r1 r2 : ℝ}
    (hg : 1 - g0 ^ 2 - g1 ^ 2 - g2 ^ 2 + 2 * g0 * g1 * g2 = 0)
    (h0 : |g0| ≤ c0) (h1 : |g1| ≤ c1) (h2 : |g2| ≤ c2)
    (hl0 : clo0 ≤ |g0|) (hl1 : clo1 ≤ |g1|) (hl2 : clo2 ≤ |g2|)
    (hcl0 : 0 ≤ clo0) (hcl1 : 0 ≤ clo1) (hcl2 : 0 ≤ clo2)
    (hr0 : r0 ≤ 1 + (if c0 = 0 then 0 else clo1 * clo2 / c0))
    (hr1 : r1 ≤ 1 + (if c1 = 0 then 0 else clo0 * clo2 / c1))
    (hr2 : r2 ≤ 1 + (if c2 = 0 then 0 else clo0 * clo1 / c2))
    (hrr0 : 0 ≤ r0) (hrr1 : 0 ≤ r1) (hrr2 : 0 ≤ r2) :
    r0 * (c0 ^ 2 - |g0| ^ 2) + r1 * (c1 ^ 2 - |g1| ^ 2) + r2 * (c2 ^ 2 - |g2| ^ 2) ≤
      c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + 2 * c0 * c1 * c2 - 1 := by
  set d0 := |g0|; set d1 := |g1|; set d2 := |g2|
  have hdg : 1 ≤ d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + 2 * d0 * d1 * d2 := by
    have hsq0 : g0 ^ 2 = d0 ^ 2 := (sq_abs g0).symm
    have hsq1 : g1 ^ 2 = d1 ^ 2 := (sq_abs g1).symm
    have hsq2 : g2 ^ 2 = d2 ^ 2 := (sq_abs g2).symm
    have hab : -(g0 * g1 * g2) ≤ d0 * d1 * d2 := by
      calc -(g0 * g1 * g2) ≤ |g0 * g1 * g2| := neg_le_abs _
        _ = d0 * d1 * d2 := by simp [d0, d1, d2, abs_mul]
    linarith
  have hd0 : 0 ≤ d0 := abs_nonneg g0; have hd1 : 0 ≤ d1 := abs_nonneg g1; have hd2 : 0 ≤ d2 := abs_nonneg g2
  have hc0 : 0 ≤ c0 := le_trans hd0 h0; have hc1 : 0 ≤ c1 := le_trans hd1 h1; have hc2 : 0 ≤ c2 := le_trans hd2 h2
  have hterm : ∀ {c d a b rho : ℝ}, 0 ≤ d → d ≤ c → 0 ≤ a → 0 ≤ b → 0 ≤ rho →
      rho ≤ 1 + (if c = 0 then 0 else a * b / c) →
      rho * (c ^ 2 - d ^ 2) ≤ (c ^ 2 - d ^ 2) + 2 * (c - d) * a * b := by
    intro c d a b rho hd hc ha hb hrho hr
    by_cases hcz : c = 0
    · have hdz : d = 0 := le_antisymm (hcz ▸ hc) hd; simp [hcz, hdz]
    · have hcp : 0 < c := lt_of_le_of_ne (le_trans hd hc) (Ne.symm hcz)
      simp only [hcz, ↓reduceIte] at hr
      have hdiff : 0 ≤ c ^ 2 - d ^ 2 := by nlinarith
      have h1 : rho * (c ^ 2 - d ^ 2) ≤ (1 + a * b / c) * (c ^ 2 - d ^ 2) := mul_le_mul_of_nonneg_right hr hdiff
      have h2 : (a * b / c) * (c ^ 2 - d ^ 2) ≤ 2 * (c - d) * a * b := by
        have hfac : (c ^ 2 - d ^ 2) = (c - d) * (c + d) := by ring
        rw [hfac]
        have hfrac : a * b / c * ((c - d) * (c + d)) = (c - d) * a * b * ((c + d) / c) := by field_simp [hcp.ne']
        rw [hfrac]
        have hle2 : (c + d) / c ≤ 2 := (div_le_iff₀ hcp).2 (by linarith)
        have hnn : 0 ≤ (c - d) * a * b := mul_nonneg (mul_nonneg (by linarith) ha) hb
        linarith [mul_le_mul_of_nonneg_left hle2 hnn]
      linarith
  have ht0 := hterm hd0 h0 hcl1 hcl2 hrr0 hr0
  have ht1 := hterm hd1 h1 hcl0 hcl2 hrr1 hr1
  have ht2 := hterm hd2 h2 hcl0 hcl1 hrr2 hr2
  have hprod : (c0 - d0) * clo1 * clo2 + (c1 - d1) * clo0 * clo2 + (c2 - d2) * clo0 * clo1 ≤
      c0 * c1 * c2 - d0 * d1 * d2 := by
    have h_eq : c0 * c1 * c2 - d0 * d1 * d2 = (c0 - d0) * d1 * d2 + c0 * (c1 - d1) * d2 + c0 * c1 * (c2 - d2) := by ring
    have hA : (c0 - d0) * clo1 * clo2 ≤ (c0 - d0) * d1 * d2 := by
      have : clo1 * clo2 ≤ d1 * d2 := mul_le_mul hl1 hl2 hcl2 hd1; nlinarith
    have hB : (c1 - d1) * clo0 * clo2 ≤ c0 * (c1 - d1) * d2 := by
      have : clo0 * clo2 ≤ c0 * d2 := mul_le_mul (le_trans hl0 h0) hl2 hcl2 hc0; nlinarith
    have hC : (c2 - d2) * clo0 * clo1 ≤ c0 * c1 * (c2 - d2) := by
      have : clo0 * clo1 ≤ c0 * c1 := mul_le_mul (le_trans hl0 h0) (le_trans hl1 h1) hcl1 hc0; nlinarith
    linarith
  linarith

lemma planar_delta_lower {g0 g1 g2 c1 c2 : ℝ}
    (hg : 1 - g0 ^ 2 - g1 ^ 2 - g2 ^ 2 + 2 * g0 * g1 * g2 = 0)
    (hj : |g1| ≤ c1) (hk : |g2| ≤ c2) (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1) :
    Real.sqrt (1 - c1 ^ 2) * Real.sqrt (1 - c2 ^ 2) - c1 * c2 ≤ |g0| := by
  have h1 : (1 - g1 ^ 2) * (1 - g2 ^ 2) = (g0 - g1 * g2) ^ 2 := by linarith
  have hnn1 : 0 ≤ 1 - g1 ^ 2 := by
    have : g1 ^ 2 ≤ 1 := by rw [← sq_abs g1]; nlinarith [abs_nonneg g1, le_trans hj hc1]
    linarith
  have hnn2 : 0 ≤ 1 - g2 ^ 2 := by
    have : g2 ^ 2 ≤ 1 := by rw [← sq_abs g2]; nlinarith [abs_nonneg g2, le_trans hk hc2]
    linarith
  have hsq : Real.sqrt (1 - g1 ^ 2) * Real.sqrt (1 - g2 ^ 2) = |g0 - g1 * g2| := by
    rw [← Real.sqrt_mul hnn1, h1, Real.sqrt_sq_eq_abs]
  have htri : |g0 - g1 * g2| ≤ |g0| + |g1| * |g2| := by
    calc |g0 - g1 * g2| = |g0 + -(g1 * g2)| := by ring_nf
      _ ≤ |g0| + |-(g1 * g2)| := abs_add_le _ _
      _ = |g0| + |g1| * |g2| := by rw [abs_neg, abs_mul]
  have hs1 : Real.sqrt (1 - c1 ^ 2) ≤ Real.sqrt (1 - g1 ^ 2) := by
    apply Real.sqrt_le_sqrt
    have : g1 ^ 2 ≤ c1 ^ 2 := by nlinarith [sq_abs g1, abs_nonneg g1]
    linarith
  have hs2 : Real.sqrt (1 - c2 ^ 2) ≤ Real.sqrt (1 - g2 ^ 2) := by
    apply Real.sqrt_le_sqrt
    have : g2 ^ 2 ≤ c2 ^ 2 := by nlinarith [sq_abs g2, abs_nonneg g2]
    linarith
  have hm1 : Real.sqrt (1 - c1 ^ 2) * Real.sqrt (1 - c2 ^ 2) ≤ Real.sqrt (1 - g1 ^ 2) * Real.sqrt (1 - g2 ^ 2) :=
    mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hm2 : |g1| * |g2| ≤ c1 * c2 := mul_le_mul hj hk (abs_nonneg g2) (le_trans (abs_nonneg g1) hj)
  linarith

def expHorner (x : IV) : ℕ → ℕ → IV
  | 0, _ => ivC S_val
  | n + 1, k => ivAdd (ivC S_val) (ivDivPos (ivMul x (expHorner x n (k + 1))) (ivC ((k : ℤ) * S_val)))

noncomputable def expHornerR (z : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, k => 1 + z * expHornerR z n (k + 1) / (k : ℝ)

lemma inIV_expHorner {x : IV} {z : ℝ} (hx : InIV x z) (n k : ℕ) (hk : 0 < k) :
    InIV (expHorner x n k) (expHornerR z n k) := by
  induction n generalizing k with
  | zero => exact inIV_S
  | succ n ih =>
    unfold expHorner expHornerR
    apply inIV_add inIV_S
    have hnext := ih (k + 1) (Nat.succ_pos k)
    have hkZ : (0 : ℤ) < k := Nat.cast_pos.2 hk
    simpa [Int.cast_natCast] using inIV_divConst hkZ (inIV_mul hx hnext)

lemma expHornerR_11 (t : ℝ) : expHornerR (t / 2) 11 1 = expHalfSum 12 t := by
  simp [expHornerR, expHalfSum, Finset.sum_range_succ, Nat.factorial]; ring
lemma expHornerR_10 (t : ℝ) : expHornerR (t / 2) 10 1 = expHalfSum 11 t := by
  simp [expHornerR, expHalfSum, Finset.sum_range_succ, Nat.factorial]; ring
lemma expHornerR_9 (t : ℝ) : expHornerR (t / 2) 9 1 = expHalfSum 10 t := by
  simp [expHornerR, expHalfSum, Finset.sum_range_succ, Nat.factorial]; ring

def evenHorner (x2 : IV) : ℕ → ℕ → IV
  | 0, _ => ivC S_val
  | n + 1, k => ivAdd (ivC S_val) (ivDivPos (ivMul x2 (evenHorner x2 n (k + 1))) (ivC (((2 * k : ℤ) * (2 * k - 1)) * S_val)))

noncomputable def evenHornerR (z2 : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, k => 1 + z2 * evenHornerR z2 n (k + 1) / (((2 * k : ℤ) * (2 * k - 1) : ℤ) : ℝ)

lemma inIV_evenHorner {x2 : IV} {z2 : ℝ} (hx : InIV x2 z2) (n k : ℕ) (hk : 0 < k) :
    InIV (evenHorner x2 n k) (evenHornerR z2 n k) := by
  induction n generalizing k with
  | zero => exact inIV_S
  | succ n ih =>
    unfold evenHorner evenHornerR; apply inIV_add inIV_S
    have hkZ : (0 : ℤ) < (2 * (k : ℤ)) * (2 * (k : ℤ) - 1) := by nlinarith
    exact inIV_divConst hkZ (inIV_mul hx (ih (k + 1) (Nat.succ_pos k)))

def oddHorner (x2 : IV) : ℕ → ℕ → IV
  | 0, _ => ivC S_val
  | n + 1, k => ivAdd (ivC S_val) (ivDivPos (ivMul x2 (oddHorner x2 n (k + 1))) (ivC (((2 * k : ℤ) * (2 * k + 1)) * S_val)))

noncomputable def oddHornerR (z2 : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, k => 1 + z2 * oddHornerR z2 n (k + 1) / (((2 * k : ℤ) * (2 * k + 1) : ℤ) : ℝ)

lemma inIV_oddHorner {x2 : IV} {z2 : ℝ} (hx : InIV x2 z2) (n k : ℕ) (hk : 0 < k) :
    InIV (oddHorner x2 n k) (oddHornerR z2 n k) := by
  induction n generalizing k with
  | zero => exact inIV_S
  | succ n ih =>
    unfold oddHorner oddHornerR; apply inIV_add inIV_S
    have hkZ : (0 : ℤ) < (2 * (k : ℤ)) * (2 * (k : ℤ) + 1) := by nlinarith
    exact inIV_divConst hkZ (inIV_mul hx (ih (k + 1) (Nat.succ_pos k)))

lemma evenHornerR_5 (d : ℝ) : evenHornerR ((d / 2) * (d / 2)) 5 1 = cosh5Real d := by
  simp [evenHornerR, cosh5Real, Finset.sum_range_succ, Nat.factorial]; ring
lemma evenHornerR_4 (d : ℝ) : 4 * cosh5D2 d = evenHornerR ((d / 2) * (d / 2)) 4 1 := by
  simp [evenHornerR, cosh5D2, Finset.sum_range_succ, Nat.factorial]; ring
lemma oddHornerR_4 (d : ℝ) : 2 * cosh5D1 d = (d / 2) * oddHornerR ((d / 2) * (d / 2)) 4 1 := by
  simp [oddHornerR, cosh5D1, Finset.sum_range_succ, Nat.factorial]; ring

structure J1D where
  v : IV
  d : IV
  h : IV

def InJ1D (J : J1D) (v d h : ℝ) : Prop := InIV J.v v ∧ InIV J.d d ∧ InIV J.h h

def j1P11 (t : IV) : J1D :=
  let x : IV := ⟨fdivLo t.l 2, fdivHi t.h 2⟩
  let p := expHorner x 11 1; let dp := expHorner x 10 1; let hp := expHorner x 9 1
  ⟨⟨2 * p.l, 2 * p.h⟩, dp, ⟨fdivLo hp.l 2, fdivHi hp.h 2⟩⟩

lemma inJ1D_p11 {t : IV} {x : ℝ} (hx : InIV t x) : InJ1D (j1P11 t) (p11Real x) (p11D1 x) (p11D2 x) := by
  unfold j1P11 InJ1D; dsimp only
  have hx2 := inIV_half hx
  have hv := inIV_two (inIV_expHorner hx2 11 1 (by decide))
  have hd := inIV_expHorner hx2 10 1 (by decide)
  have hh := inIV_half (inIV_expHorner hx2 9 1 (by decide))
  rw [expHornerR_11 x] at hv; rw [expHornerR_10 x] at hd; rw [expHornerR_9 x] at hh
  refine ⟨?_, hd, ?_⟩
  · simpa [p11Real] using hv
  · convert hh using 1; unfold p11D2; ring

def j1Cosh5 (d : IV) : J1D :=
  let x : IV := ⟨fdivLo d.l 2, fdivHi d.h 2⟩
  let x2 := ivSq x
  let p := evenHorner x2 5 1
  let dp0 := ivMul x (oddHorner x2 4 1); let dp : IV := ⟨fdivLo dp0.l 2, fdivHi dp0.h 2⟩
  let hp0 := evenHorner x2 4 1; let hp : IV := ⟨fdivLo hp0.l 4, fdivHi hp0.h 4⟩
  ⟨p, dp, hp⟩

lemma inJ1D_cosh5 {t : IV} {d : ℝ} (hd : InIV t d) : InJ1D (j1Cosh5 t) (cosh5Real d) (cosh5D1 d) (cosh5D2 d) := by
  unfold j1Cosh5 InJ1D; dsimp only
  have hx := inIV_half hd; have hx2 := inIV_sq hx
  have hv := inIV_evenHorner hx2 5 1 (by decide)
  have hd1 := inIV_half (inIV_mul hx (inIV_oddHorner hx2 4 1 (by decide)))
  have hh := inIV_quarter (inIV_evenHorner hx2 4 1 (by decide))
  rw [evenHornerR_5 d] at hv; rw [← oddHornerR_4 d] at hd1; rw [← evenHornerR_4 d] at hh
  refine ⟨hv, ?_, ?_⟩
  · convert hd1 using 1; ring
  · convert hh using 1; ring

def validSqrt (u : IV) : Bool :=
  let r := ivSqrt u; let r3 := ivMul r (ivSq r); 0 < u.l && 0 < r.l && 0 < r3.l

def j1Sqrt (u : IV) : J1D :=
  let r := ivSqrt u; let d := ivDivPos (ivC S_val) ⟨2 * r.l, 2 * r.h⟩
  let r3 := ivMul r (ivSq r); let h := ivNeg (ivDivPos (ivC S_val) ⟨4 * r3.l, 4 * r3.h⟩)
  ⟨r, d, h⟩

lemma inJ1D_sqrt {u : IV} {x : ℝ} (hx : InIV u x) (hv : validSqrt u = true) :
    InJ1D (j1Sqrt u) (Real.sqrt x) (1 / (2 * Real.sqrt x)) (-(1 / (4 * (Real.sqrt x * (Real.sqrt x * Real.sqrt x))))) := by
  unfold validSqrt at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨hu, hrl⟩, hr3l⟩
  have hs := S_posR
  have hx0 : 0 ≤ x := by
    have : (0 : ℝ) < u.l := by exact_mod_cast hu
    nlinarith [hx.1, hs]
  have hr := inIV_sqrt hx hx0
  have hd := inIV_divPos inIV_S (inIV_two hr) (by linarith)
  have hr3 := inIV_mul hr (inIV_sq hr)
  have hh := inIV_neg (inIV_divPos inIV_S (inIV_four hr3) (by linarith))
  unfold j1Sqrt InJ1D; dsimp only
  refine ⟨hr, ?_, ?_⟩
  · convert hd using 1
  · convert hh using 1

def validInv (u : IV) : Bool := 0 < u.l && 0 < (ivSq u).l && 0 < (ivMul u (ivSq u)).l

def j1Inv (u : IV) : J1D :=
  ⟨ivDivPos (ivC S_val) u, ivNeg (ivDivPos (ivC S_val) (ivSq u)), ivDivPos (ivC (2 * S_val)) (ivMul u (ivSq u))⟩

lemma inJ1D_inv {u : IV} {x : ℝ} (hx : InIV u x) (hv : validInv u = true) :
    InJ1D (j1Inv u) (1 / x) (-(1 / (x * x))) (2 / (x * (x * x))) := by
  unfold validInv at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨hu, hu2⟩, hu3⟩
  have h1 := inIV_divPos inIV_S hx hu
  have h2 := inIV_neg (inIV_divPos inIV_S (inIV_sq hx) hu2)
  have h2S : InIV (ivC (2 * S_val)) (2 : ℝ) := ⟨by simp [ivC, mul_comm], by simp [ivC, mul_comm]⟩
  have h3 := inIV_divPos h2S (inIV_mul hx (inIV_sq hx)) hu3
  exact ⟨h1, h2, h3⟩

structure J2 where
  v : IV
  g0 : IV
  g1 : IV
  g2 : IV
  h00 : IV
  h01 : IV
  h02 : IV
  h11 : IV
  h12 : IV
  h22 : IV

def j2Const (c : IV) : J2 := let z := ivC 0; ⟨c, z, z, z, z, z, z, z, z, z⟩
def j2Var (k : Nat) (x : IV) : J2 :=
  let z := ivC 0; let o := ivC S_val
  if k = 0 then ⟨x, o, z, z, z, z, z, z, z, z⟩
  else if k = 1 then ⟨x, z, o, z, z, z, z, z, z, z⟩
  else ⟨x, z, z, o, z, z, z, z, z, z⟩
def j2Add (a b : J2) : J2 :=
  ⟨ivAdd a.v b.v, ivAdd a.g0 b.g0, ivAdd a.g1 b.g1, ivAdd a.g2 b.g2,
   ivAdd a.h00 b.h00, ivAdd a.h01 b.h01, ivAdd a.h02 b.h02, ivAdd a.h11 b.h11, ivAdd a.h12 b.h12, ivAdd a.h22 b.h22⟩
def j2Sub (a b : J2) : J2 :=
  ⟨ivSub a.v b.v, ivSub a.g0 b.g0, ivSub a.g1 b.g1, ivSub a.g2 b.g2,
   ivSub a.h00 b.h00, ivSub a.h01 b.h01, ivSub a.h02 b.h02, ivSub a.h11 b.h11, ivSub a.h12 b.h12, ivSub a.h22 b.h22⟩
def j2Sc (c : IV) (a : J2) : J2 :=
  ⟨ivMul c a.v, ivMul c a.g0, ivMul c a.g1, ivMul c a.g2,
   ivMul c a.h00, ivMul c a.h01, ivMul c a.h02, ivMul c a.h11, ivMul c a.h12, ivMul c a.h22⟩
def j2Mul (a b : J2) : J2 :=
  ⟨ivMul a.v b.v, ivAdd (ivMul a.v b.g0) (ivMul b.v a.g0), ivAdd (ivMul a.v b.g1) (ivMul b.v a.g1), ivAdd (ivMul a.v b.g2) (ivMul b.v a.g2),
   ivAdd (ivAdd (ivMul a.v b.h00) (ivMul b.v a.h00)) (ivAdd (ivMul a.g0 b.g0) (ivMul a.g0 b.g0)),
   ivAdd (ivAdd (ivMul a.v b.h01) (ivMul b.v a.h01)) (ivAdd (ivMul a.g0 b.g1) (ivMul a.g1 b.g0)),
   ivAdd (ivAdd (ivMul a.v b.h02) (ivMul b.v a.h02)) (ivAdd (ivMul a.g0 b.g2) (ivMul a.g2 b.g0)),
   ivAdd (ivAdd (ivMul a.v b.h11) (ivMul b.v a.h11)) (ivAdd (ivMul a.g1 b.g1) (ivMul a.g1 b.g1)),
   ivAdd (ivAdd (ivMul a.v b.h12) (ivMul b.v a.h12)) (ivAdd (ivMul a.g1 b.g2) (ivMul a.g2 b.g1)),
   ivAdd (ivAdd (ivMul a.v b.h22) (ivMul b.v a.h22)) (ivAdd (ivMul a.g2 b.g2) (ivMul a.g2 b.g2))⟩
def j2Sq (a : J2) : J2 :=
  let m := j2Mul a a
  ⟨ivSq a.v, m.g0, m.g1, m.g2, m.h00, m.h01, m.h02, m.h11, m.h12, m.h22⟩
def j2Chain (f : J1D) (u : J2) : J2 :=
  ⟨f.v, ivMul f.d u.g0, ivMul f.d u.g1, ivMul f.d u.g2,
   ivAdd (ivMul f.d u.h00) (ivMul f.h (ivMul u.g0 u.g0)), ivAdd (ivMul f.d u.h01) (ivMul f.h (ivMul u.g0 u.g1)),
   ivAdd (ivMul f.d u.h02) (ivMul f.h (ivMul u.g0 u.g2)), ivAdd (ivMul f.d u.h11) (ivMul f.h (ivMul u.g1 u.g1)),
   ivAdd (ivMul f.d u.h12) (ivMul f.h (ivMul u.g1 u.g2)), ivAdd (ivMul f.d u.h22) (ivMul f.h (ivMul u.g2 u.g2))⟩

structure J2R where
  v : (Fin 3 → ℝ) → ℝ
  g : Fin 3 → (Fin 3 → ℝ) → ℝ
  h : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ

def InJ2 (J : J2) (F : J2R) (x : Fin 3 → ℝ) : Prop :=
  InIV J.v (F.v x) ∧ InIV J.g0 (F.g 0 x) ∧ InIV J.g1 (F.g 1 x) ∧ InIV J.g2 (F.g 2 x) ∧
  InIV J.h00 (F.h 0 0 x) ∧ InIV J.h01 (F.h 0 1 x) ∧ InIV J.h02 (F.h 0 2 x) ∧
  InIV J.h11 (F.h 1 1 x) ∧ InIV J.h12 (F.h 1 2 x) ∧ InIV J.h22 (F.h 2 2 x)

def HasJ2On (S : Set (Fin 3 → ℝ)) (F : J2R) : Prop :=
  (∀ x ∈ S, ∀ i j, F.h i j x = F.h j i x) ∧
  ∀ (m d : Fin 3 → ℝ) (t : ℝ), m + t • d ∈ S →
    HasDerivAt (fun s => F.v (m + s • d)) (∑ i : Fin 3, F.g i (m + t • d) * d i) t ∧
    ∀ i : Fin 3, HasDerivAt (fun s => F.g i (m + s • d)) (∑ j : Fin 3, F.h i j (m + t • d) * d j) t

noncomputable def j2rConst (c : ℝ) : J2R := ⟨fun _ => c, fun _ _ => 0, fun _ _ _ => 0⟩
noncomputable def j2rVar (k : Fin 3) : J2R := ⟨fun x => x k, fun i _ => if i = k then 1 else 0, fun _ _ _ => 0⟩
noncomputable def j2rAdd (a b : J2R) : J2R := ⟨fun x => a.v x + b.v x, fun i x => a.g i x + b.g i x, fun i j x => a.h i j x + b.h i j x⟩
noncomputable def j2rSub (a b : J2R) : J2R := ⟨fun x => a.v x - b.v x, fun i x => a.g i x - b.g i x, fun i j x => a.h i j x - b.h i j x⟩
noncomputable def j2rSc (c : ℝ) (a : J2R) : J2R := ⟨fun x => c * a.v x, fun i x => c * a.g i x, fun i j x => c * a.h i j x⟩
noncomputable def j2rMul (a b : J2R) : J2R :=
  ⟨fun x => a.v x * b.v x, fun i x => a.v x * b.g i x + b.v x * a.g i x,
   fun i j x => a.v x * b.h i j x + b.v x * a.h i j x + (a.g i x * b.g j x + a.g j x * b.g i x)⟩
noncomputable def j2rChain (f f1 f2 : ℝ → ℝ) (u : J2R) : J2R :=
  ⟨fun x => f (u.v x), fun i x => f1 (u.v x) * u.g i x,
   fun i j x => f1 (u.v x) * u.h i j x + f2 (u.v x) * (u.g i x * u.g j x)⟩

lemma inJ2_const {c : IV} {cr : ℝ} (hc : InIV c cr) (x : Fin 3 → ℝ) : InJ2 (j2Const c) (j2rConst cr) x := by
  have hz : InIV (ivC 0) 0 := inIV_c 0 0 (by simp); exact ⟨hc, hz, hz, hz, hz, hz, hz, hz, hz, hz⟩
lemma inJ2_var0 {a : IV} {x : Fin 3 → ℝ} (hx : InIV a (x 0)) : InJ2 (j2Var 0 a) (j2rVar 0) x := by
  have hz : InIV (ivC 0) 0 := inIV_c 0 0 (by simp)
  refine ⟨hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [j2Var, j2rVar] <;> first | exact inIV_S | exact hz
lemma inJ2_var1 {a : IV} {x : Fin 3 → ℝ} (hx : InIV a (x 1)) : InJ2 (j2Var 1 a) (j2rVar 1) x := by
  have hz : InIV (ivC 0) 0 := inIV_c 0 0 (by simp)
  refine ⟨hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [j2Var, j2rVar] <;> first | exact inIV_S | exact hz
lemma inJ2_var2 {a : IV} {x : Fin 3 → ℝ} (hx : InIV a (x 2)) : InJ2 (j2Var 2 a) (j2rVar 2) x := by
  have hz : InIV (ivC 0) 0 := inIV_c 0 0 (by simp)
  refine ⟨hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [j2Var, j2rVar] <;> first | exact inIV_S | exact hz

lemma inJ2_add {a b : J2} {A B : J2R} {x : Fin 3 → ℝ} (ha : InJ2 a A x) (hb : InJ2 b B x) : InJ2 (j2Add a b) (j2rAdd A B) x := by
  rcases ha with ⟨hav, ha0, ha1, ha2, ha00, ha01, ha02, ha11, ha12, ha22⟩
  rcases hb with ⟨hbv, hb0, hb1, hb2, hb00, hb01, hb02, hb11, hb12, hb22⟩
  exact ⟨inIV_add hav hbv, inIV_add ha0 hb0, inIV_add ha1 hb1, inIV_add ha2 hb2,
    inIV_add ha00 hb00, inIV_add ha01 hb01, inIV_add ha02 hb02, inIV_add ha11 hb11, inIV_add ha12 hb12, inIV_add ha22 hb22⟩

lemma inJ2_sub {a b : J2} {A B : J2R} {x : Fin 3 → ℝ} (ha : InJ2 a A x) (hb : InJ2 b B x) : InJ2 (j2Sub a b) (j2rSub A B) x := by
  rcases ha with ⟨hav, ha0, ha1, ha2, ha00, ha01, ha02, ha11, ha12, ha22⟩
  rcases hb with ⟨hbv, hb0, hb1, hb2, hb00, hb01, hb02, hb11, hb12, hb22⟩
  exact ⟨inIV_sub hav hbv, inIV_sub ha0 hb0, inIV_sub ha1 hb1, inIV_sub ha2 hb2,
    inIV_sub ha00 hb00, inIV_sub ha01 hb01, inIV_sub ha02 hb02, inIV_sub ha11 hb11, inIV_sub ha12 hb12, inIV_sub ha22 hb22⟩

lemma inJ2_sc {c : IV} {cr : ℝ} (hc : InIV c cr) {a : J2} {A : J2R} {x : Fin 3 → ℝ} (ha : InJ2 a A x) : InJ2 (j2Sc c a) (j2rSc cr A) x := by
  rcases ha with ⟨hav, ha0, ha1, ha2, ha00, ha01, ha02, ha11, ha12, ha22⟩
  exact ⟨inIV_mul hc hav, inIV_mul hc ha0, inIV_mul hc ha1, inIV_mul hc ha2,
    inIV_mul hc ha00, inIV_mul hc ha01, inIV_mul hc ha02, inIV_mul hc ha11, inIV_mul hc ha12, inIV_mul hc ha22⟩

lemma inJ2_mul {a b : J2} {A B : J2R} {x : Fin 3 → ℝ} (ha : InJ2 a A x) (hb : InJ2 b B x) : InJ2 (j2Mul a b) (j2rMul A B) x := by
  rcases ha with ⟨hav, ha0, ha1, ha2, ha00, ha01, ha02, ha11, ha12, ha22⟩
  rcases hb with ⟨hbv, hb0, hb1, hb2, hb00, hb01, hb02, hb11, hb12, hb22⟩
  exact ⟨inIV_mul hav hbv, inIV_add (inIV_mul hav hb0) (inIV_mul hbv ha0), inIV_add (inIV_mul hav hb1) (inIV_mul hbv ha1), inIV_add (inIV_mul hav hb2) (inIV_mul hbv ha2),
    inIV_add (inIV_add (inIV_mul hav hb00) (inIV_mul hbv ha00)) (inIV_add (inIV_mul ha0 hb0) (inIV_mul ha0 hb0)),
    inIV_add (inIV_add (inIV_mul hav hb01) (inIV_mul hbv ha01)) (inIV_add (inIV_mul ha0 hb1) (inIV_mul ha1 hb0)),
    inIV_add (inIV_add (inIV_mul hav hb02) (inIV_mul hbv ha02)) (inIV_add (inIV_mul ha0 hb2) (inIV_mul ha2 hb0)),
    inIV_add (inIV_add (inIV_mul hav hb11) (inIV_mul hbv ha11)) (inIV_add (inIV_mul ha1 hb1) (inIV_mul ha1 hb1)),
    inIV_add (inIV_add (inIV_mul hav hb12) (inIV_mul hbv ha12)) (inIV_add (inIV_mul ha1 hb2) (inIV_mul ha2 hb1)),
    inIV_add (inIV_add (inIV_mul hav hb22) (inIV_mul hbv ha22)) (inIV_add (inIV_mul ha2 hb2) (inIV_mul ha2 hb2))⟩

lemma inJ2_sq {a : J2} {A : J2R} {x : Fin 3 → ℝ} (ha : InJ2 a A x) : InJ2 (j2Sq a) (j2rMul A A) x := by
  have hm := inJ2_mul ha ha
  refine ⟨?_, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2⟩
  simpa [j2Sq, j2rMul] using inIV_sq ha.1

lemma inJ2_chain {f : J1D} {fr f1 f2 : ℝ → ℝ} {u : J2} {U : J2R} {x : Fin 3 → ℝ}
    (hf : InJ1D f (fr (U.v x)) (f1 (U.v x)) (f2 (U.v x))) (hu : InJ2 u U x) : InJ2 (j2Chain f u) (j2rChain fr f1 f2 U) x := by
  rcases hf with ⟨hfv, hfd, hfh⟩
  rcases hu with ⟨_, ug0, ug1, ug2, uh00, uh01, uh02, uh11, uh12, uh22⟩
  exact ⟨hfv, inIV_mul hfd ug0, inIV_mul hfd ug1, inIV_mul hfd ug2,
    inIV_add (inIV_mul hfd uh00) (inIV_mul hfh (inIV_mul ug0 ug0)), inIV_add (inIV_mul hfd uh01) (inIV_mul hfh (inIV_mul ug0 ug1)),
    inIV_add (inIV_mul hfd uh02) (inIV_mul hfh (inIV_mul ug0 ug2)), inIV_add (inIV_mul hfd uh11) (inIV_mul hfh (inIV_mul ug1 ug1)),
    inIV_add (inIV_mul hfd uh12) (inIV_mul hfh (inIV_mul ug1 ug2)), inIV_add (inIV_mul hfd uh22) (inIV_mul hfh (inIV_mul ug2 ug2))⟩

lemma hasJ2_const (S : Set (Fin 3 → ℝ)) (c : ℝ) : HasJ2On S (j2rConst c) := by
  refine ⟨fun _ _ _ _ => rfl, fun m d t _ => ⟨?_, fun i => ?_⟩⟩
  · simpa [j2rConst] using hasDerivAt_const t c
  · simpa [j2rConst] using hasDerivAt_const t (0 : ℝ)

lemma hasJ2_var (S : Set (Fin 3 → ℝ)) (k : Fin 3) : HasJ2On S (j2rVar k) := by
  refine ⟨fun _ _ _ _ => rfl, fun m d t _ => ⟨?_, fun i => ?_⟩⟩
  · have hd : HasDerivAt (fun s => m k + s * d k) (d k) t :=
      ((hasDerivAt_const t (m k)).add ((hasDerivAt_id t).mul_const (d k))).congr_deriv (by ring)
    exact hd.congr_deriv (by simp [j2rVar])
  · simpa [j2rVar] using hasDerivAt_const t (if i = k then (1 : ℝ) else 0)

lemma hasJ2_add {S : Set (Fin 3 → ℝ)} {A B : J2R} (ha : HasJ2On S A) (hb : HasJ2On S B) : HasJ2On S (j2rAdd A B) := by
  refine ⟨fun x hx i j => by simp [j2rAdd, ha.1 x hx i j, hb.1 x hx i j], fun m d t ht => ?_⟩
  have a' := ha.2 m d t ht; have b' := hb.2 m d t ht
  refine ⟨?_, fun i => ?_⟩
  · exact (a'.1.add b'.1).congr_deriv (by simp [j2rAdd, Finset.sum_add_distrib, add_mul])
  · exact ((a'.2 i).add (b'.2 i)).congr_deriv (by simp [j2rAdd, Finset.sum_add_distrib, add_mul])

lemma hasJ2_sub {S : Set (Fin 3 → ℝ)} {A B : J2R} (ha : HasJ2On S A) (hb : HasJ2On S B) : HasJ2On S (j2rSub A B) := by
  refine ⟨fun x hx i j => by simp [j2rSub, ha.1 x hx i j, hb.1 x hx i j], fun m d t ht => ?_⟩
  have a' := ha.2 m d t ht; have b' := hb.2 m d t ht
  refine ⟨?_, fun i => ?_⟩
  · exact (a'.1.sub b'.1).congr_deriv (by simp [j2rSub, Finset.sum_sub_distrib, sub_mul])
  · exact ((a'.2 i).sub (b'.2 i)).congr_deriv (by simp [j2rSub, Finset.sum_sub_distrib, sub_mul])

lemma hasJ2_sc {S : Set (Fin 3 → ℝ)} (c : ℝ) {A : J2R} (ha : HasJ2On S A) : HasJ2On S (j2rSc c A) := by
  refine ⟨fun x hx i j => by simp [j2rSc, ha.1 x hx i j], fun m d t ht => ?_⟩
  have a' := ha.2 m d t ht
  refine ⟨?_, fun i => ?_⟩
  · exact (a'.1.const_mul c).congr_deriv (by simp [j2rSc, Finset.mul_sum, mul_assoc])
  · exact ((a'.2 i).const_mul c).congr_deriv (by simp [j2rSc, Finset.mul_sum, mul_assoc])

lemma hasJ2_mul {S : Set (Fin 3 → ℝ)} {A B : J2R} (ha : HasJ2On S A) (hb : HasJ2On S B) : HasJ2On S (j2rMul A B) := by
  refine ⟨fun x hx i j => by simp [j2rMul, ha.1 x hx i j, hb.1 x hx i j]; ring, fun m d t ht => ?_⟩
  have a' := ha.2 m d t ht; have b' := hb.2 m d t ht
  refine ⟨?_, fun i => ?_⟩
  · exact (a'.1.mul b'.1).congr_deriv (by simp only [j2rMul, Fin.sum_univ_three]; ring)
  · exact ((a'.1.mul (b'.2 i)).add (b'.1.mul (a'.2 i))).congr_deriv (by simp only [j2rMul, Fin.sum_univ_three]; ring)

lemma hasJ2_chain {S : Set (Fin 3 → ℝ)} {f f1 f2 : ℝ → ℝ} {U : J2R}
    (hf : ∀ x ∈ S, HasDerivAt f (f1 (U.v x)) (U.v x) ∧ HasDerivAt f1 (f2 (U.v x)) (U.v x))
    (hu : HasJ2On S U) : HasJ2On S (j2rChain f f1 f2 U) := by
  refine ⟨fun x hx i j => by dsimp [j2rChain]; rw [hu.1 x hx i j]; ring, fun m d t ht => ?_⟩
  have u' := hu.2 m d t ht; have hft := hf (m + t • d) ht
  refine ⟨?_, fun i => ?_⟩
  · exact (hft.1.comp t u'.1).congr_deriv (by simp only [j2rChain, Fin.sum_univ_three]; ring)
  · exact ((hft.2.comp t u'.1).mul (u'.2 i)).congr_deriv (by simp only [j2rChain, Function.comp_apply, Fin.sum_univ_three]; ring)

lemma taylor2_seg {S : Set (Fin 3 → ℝ)} {F : J2R} (hF : HasJ2On S F)
    {m a : Fin 3 → ℝ} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, m + t • (a - m) ∈ S) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1,
      F.v a = F.v m + ∑ i : Fin 3, F.g i m * (a i - m i) +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, F.h i j (m + τ • (a - m)) * (a i - m i) * (a j - m j) := by
  let d := a - m; let φ : ℝ → ℝ := fun t => F.v (m + t • d)
  let φ' : ℝ → ℝ := fun t => ∑ i : Fin 3, F.g i (m + t • d) * d i
  let φ'' : ℝ → ℝ := fun t => ∑ i : Fin 3, ∑ j : Fin 3, F.h i j (m + t • d) * d i * d j
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht => (hF.2 m d t (hseg t ht)).1
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := by
    intro t ht; have hf' := (hF.2 m d t (hseg t ht)).2
    have hsum : HasDerivAt (fun s => ∑ i : Fin 3, F.g i (m + s • d) * d i)
        (∑ i : Fin 3, (∑ j : Fin 3, F.h i j (m + t • d) * d j) * d i) t :=
      HasDerivAt.fun_sum fun i _ => (hf' i).mul_const (d i)
    exact hsum.congr_deriv (by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring)
  let A : ℝ → ℝ := fun t => φ 1 - φ t - (1 - t) * φ' t; let B : ℝ → ℝ := fun t => (1 - t) ^ 2
  have hA : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt A (-(1 - t) * φ'' t) t := by
    intro t ht; have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
    have hd1 : HasDerivAt (fun s => φ 1 - φ s) (-(φ' t)) t :=
      ((hasDerivAt_const t (φ 1)).sub (h1 t htI)).congr_deriv (by ring)
    have hd1t : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    exact (hd1.sub (hd1t.mul (h2 t htI))).congr_deriv (by ring)
  have hB : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt B (-2 * (1 - t)) t := by
    intro t _; have hd1t : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    exact (hd1t.pow 2).congr_deriv (by ring)
  have hAc : ContinuousOn A (Set.Icc 0 1) := by
    refine continuousOn_const.sub (fun t ht => (h1 t ht).continuousAt.continuousWithinAt) |>.sub ?_
    exact (continuousOn_const.sub continuousOn_id).mul (fun t ht => (h2 t ht).continuousAt.continuousWithinAt)
  have hBc : ContinuousOn B (Set.Icc 0 1) := by fun_prop
  obtain ⟨τ, hτ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope A (fun t => -(1 - t) * φ'' t)
    (by norm_num) hAc (fun t ht => hA t ⟨ht.1.le, ht.2⟩) B (fun t => -2 * (1 - t)) hBc (fun t ht => hB t ⟨ht.1.le, ht.2⟩)
  refine ⟨τ, hτ, ?_⟩
  have h1τ : 1 - τ ≠ 0 := sub_ne_zero.2 (ne_of_gt hτ.2)
  have hA1 : A 1 = 0 := by simp [A]
  have hB1 : B 1 = 0 := by simp [B]
  have hB0 : B 0 = 1 := by simp [B]
  have hφ1 : φ 1 = F.v a := by dsimp [φ, d]; congr 1; ext i; simp
  have hφ0 : φ 0 = F.v m := by dsimp [φ]; congr 1; ext i; simp
  rw [hA1, hB1, hB0] at heq; dsimp [A] at heq
  have hmul : (-(1 - τ) * φ'' τ) * (0 - 1) = (0 - (φ 1 - φ 0 - (1 - 0) * φ' 0)) * (-2 * (1 - τ)) := by linarith [heq]
  have hfin : φ'' τ = 2 * (φ 1 - φ 0 - φ' 0) := by
    have : (1 - τ) * (φ'' τ - 2 * (φ 1 - φ 0 - φ' 0)) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h1τ)
  dsimp only [φ'', d, Pi.sub_apply] at hfin
  rw [← hφ1, ← hφ0]
  have hφ'0 : φ' 0 = ∑ i : Fin 3, F.g i m * (a i - m i) := by dsimp [φ', d]; simp
  linarith [hφ'0]

def Q_iv : IV := ⟨3905482894046, 3905482894047⟩
def T_iv : IV := ⟨696578439396092, 696578439396092⟩
def bl_val : ℤ := -13751199792868
def bh_val : ℤ := 3905482894047

lemma inIV_Q : InIV Q_iv sevenCut := by unfold InIV Q_iv sevenCut S_val; constructor <;> norm_num
lemma T_hi_ge : (S_val : ℝ) * sevenBudget ≤ (T_iv.h : ℝ) := by unfold sevenBudget T_iv S_val; dsimp only; norm_num
lemma root_bl_lt : (1 + sevenCut) / 2 * (S_val : ℝ) ^ 2 < (bl_val : ℝ) ^ 2 := by unfold sevenCut S_val bl_val; norm_num

structure Box3 where
  a0 : IV
  a1 : IV
  a2 : IV

def rootBox : Box3 := ⟨⟨bl_val, bh_val⟩, ⟨bl_val, bh_val⟩, ⟨bl_val, bh_val⟩⟩
def InBox (b : Box3) (a : Fin 3 → ℝ) : Prop := InIV b.a0 (a 0) ∧ InIV b.a1 (a 1) ∧ InIV b.a2 (a 2)
def BoxSet (b : Box3) : Set (Fin 3 → ℝ) := {a | InBox b a}

lemma boxSet_seg {b : Box3} {m a : Fin 3 → ℝ} (hm : InBox b m) (ha : InBox b a)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : m + t • (a - m) ∈ BoxSet b := by
  have hi : ∀ {I : IV} {u v : ℝ}, InIV I u → InIV I v → InIV I (u + t * (v - u)) := by
    intro I u v hu hv
    have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    have hcomb : (S_val : ℝ) * (u + t * (v - u)) = (1 - t) * ((S_val : ℝ) * u) + t * ((S_val : ℝ) * v) := by ring
    exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
  exact ⟨hi hm.1 ha.1, hi hm.2.1 ha.2.1, hi hm.2.2 ha.2.2⟩

def setHi (b : Box3) (v : Nat) (m : ℤ) : Box3 :=
  if v = 0 then ⟨⟨b.a0.l, m⟩, b.a1, b.a2⟩ else if v = 1 then ⟨b.a0, ⟨b.a1.l, m⟩, b.a2⟩ else ⟨b.a0, b.a1, ⟨b.a2.l, m⟩⟩
def setLo (b : Box3) (v : Nat) (m : ℤ) : Box3 :=
  if v = 0 then ⟨⟨m, b.a0.h⟩, b.a1, b.a2⟩ else if v = 1 then ⟨b.a0, ⟨m, b.a1.h⟩, b.a2⟩ else ⟨b.a0, b.a1, ⟨m, b.a2.h⟩⟩

lemma inBox_split {b : Box3} {a : Fin 3 → ℝ} (ha : InBox b a) (v : Nat) (m : ℤ) :
    InBox (setHi b v m) a ∨ InBox (setLo b v m) a := by
  unfold setHi setLo InBox InIV
  by_cases h0 : v = 0
  · rcases le_or_gt ((S_val : ℝ) * a 0) (m : ℝ) with h | h
    · left; simp only [h0, ↓reduceIte]; exact ⟨⟨ha.1.1, h⟩, ha.2.1, ha.2.2⟩
    · right; simp only [h0, ↓reduceIte]; exact ⟨⟨h.le, ha.1.2⟩, ha.2.1, ha.2.2⟩
  · by_cases h1 : v = 1
    · rcases le_or_gt ((S_val : ℝ) * a 1) (m : ℝ) with h | h
      · left; simp only [h1, ↓reduceIte]; exact ⟨ha.1, ⟨ha.2.1.1, h⟩, ha.2.2⟩
      · right; simp only [h1, ↓reduceIte]; exact ⟨ha.1, ⟨h.le, ha.2.1.2⟩, ha.2.2⟩
    · rcases le_or_gt ((S_val : ℝ) * a 2) (m : ℝ) with h | h
      · left; simp only [h0, h1, ↓reduceIte]; exact ⟨ha.1, ha.2.1, ⟨ha.2.2.1, h⟩⟩
      · right; simp only [h0, h1, ↓reduceIte]; exact ⟨ha.1, ha.2.1, ⟨h.le, ha.2.2.2⟩⟩

lemma inBox_root {a : Fin 3 → ℝ} (hq : ∀ i, a i ≤ sevenCut ∧ 2 * (a i) ^ 2 - 1 ≤ sevenCut) : InBox rootBox a := by
  have hs := S_posR
  have h1 : ∀ i, InIV ⟨bl_val, bh_val⟩ (a i) := fun i => by
    have hi := hq i
    have hhi : (S_val : ℝ) * a i ≤ bh_val := by
      have : bh_val = Q_iv.h := rfl
      have hmul := mul_le_mul_of_nonneg_left hi.1 hs.le
      linarith [inIV_Q.2, show (bh_val : ℝ) = (Q_iv.h : ℝ) by rw [this]]
    have hsq : (S_val : ℝ) ^ 2 * (a i) ^ 2 < (bl_val : ℝ) ^ 2 := by
      have ha2 : (a i) ^ 2 ≤ (1 + sevenCut) / 2 := by linarith [hi.2]
      have hmul := mul_le_mul_of_nonneg_left ha2 (sq_nonneg (S_val : ℝ))
      linarith [root_bl_lt]
    have hlo : (bl_val : ℝ) ≤ (S_val : ℝ) * a i := by
      have hneg : (bl_val : ℝ) < 0 := by unfold bl_val; norm_num
      by_contra hlt; push Not at hlt
      have hsq2 : ((S_val : ℝ) * a i) ^ 2 > (bl_val : ℝ) ^ 2 := by nlinarith [hlt, hneg]
      linarith [show ((S_val : ℝ) * a i) ^ 2 = (S_val : ℝ) ^ 2 * (a i) ^ 2 by ring]
    exact ⟨hlo, hhi⟩
  exact ⟨h1 0, h1 1, h1 2⟩

def i1 (e : Fin 3) : Fin 3 := if e = 0 then 0 else if e = 1 then 0 else 1
def i2 (e : Fin 3) : Fin 3 := if e = 0 then 1 else if e = 1 then 2 else 2

structure Feasible (a d g : Fin 3 → ℝ) : Prop where
  ord : a 0 ≤ a 1 ∧ a 1 ≤ a 2
  capA : ∀ i, a i ≤ sevenCut ∧ 2 * (a i) ^ 2 - 1 ≤ sevenCut
  d_nn : ∀ e, 0 ≤ d e
  capD : ∀ e, a (i1 e) * a (i2 e) + d e ≤ sevenCut
  g_abs : ∀ e, |g e| * (Real.sqrt (1 - (a (i1 e)) ^ 2) * Real.sqrt (1 - (a (i2 e)) ^ 2)) = d e
  g_bnd : ∀ e, |g e| ≤ 1
  g_det : 1 - (g 0) ^ 2 - (g 1) ^ 2 - (g 2) ^ 2 + 2 * g 0 * g 1 * g 2 = 0

noncomputable def trueEnergy (a d : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, (2 * softSeven (a i) + softSeven (2 * (a i) ^ 2 - 1))) +
  ∑ e : Fin 3, 4 * softSeven (a (i1 e) * a (i2 e)) * Real.cosh (d e / 2)

lemma feasible_abs_a_lt_1 {a d g : Fin 3 → ℝ} (hf : Feasible a d g) (i : Fin 3) : (a i) ^ 2 < 1 ∧ 0 < 1 - (a i) ^ 2 := by
  have h2 := (hf.capA i).2
  have hq : sevenCut < 1 := by unfold sevenCut; norm_num
  constructor <;> nlinarith

lemma feasible_abs_bounds {a d g : Fin 3 → ℝ} (hf : Feasible a d g) :
    (∀ i, |a i| ≤ 1 ∧ |2 * (a i) ^ 2 - 1| ≤ 1) ∧ (∀ e, |a (i1 e) * a (i2 e)| ≤ 1 ∧ |d e| ≤ 1) := by
  have ha : ∀ i, |a i| ≤ 1 := fun i => by have := (feasible_abs_a_lt_1 hf i).1; exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  refine ⟨fun i => ⟨ha i, ?_⟩, fun e => ⟨?_, ?_⟩⟩
  · have h1 := (feasible_abs_a_lt_1 hf i).1; exact abs_le.2 ⟨by nlinarith [sq_nonneg (a i)], by nlinarith⟩
  · rw [abs_mul]
    calc |a (i1 e)| * |a (i2 e)| ≤ 1 * 1 := mul_le_mul (ha (i1 e)) (ha (i2 e)) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have hr1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (a (i1 e))] : 1 - (a (i1 e)) ^ 2 ≤ 1)
    have hr2 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (a (i2 e))] : 1 - (a (i2 e)) ^ 2 ≤ 1)
    have hd : d e ≤ 1 := by
      calc d e = |g e| * (Real.sqrt (1 - (a (i1 e)) ^ 2) * Real.sqrt (1 - (a (i2 e)) ^ 2)) := (hf.g_abs e).symm
        _ ≤ 1 * (1 * 1) := mul_le_mul (hf.g_bnd e) (mul_le_mul hr1 hr2 (Real.sqrt_nonneg _) zero_le_one) (by positivity) zero_le_one
        _ = 1 := by ring
    exact abs_le.2 ⟨by linarith [hf.d_nn e], hd⟩

lemma vertex_poly_lower {a : Fin 3 → ℝ} (ha : ∀ i, |a i| ≤ 1 ∧ |2 * (a i) ^ 2 - 1| ≤ 1) :
    (∑ i : Fin 3, (2 * p11Real (a i) + p11Real (2 * (a i) ^ 2 - 1))) - (360 : ℝ) / (S_val : ℝ) ≤
      ∑ i : Fin 3, (2 * softSeven (a i) + softSeven (2 * (a i) ^ 2 - 1)) := by
  have ht : ∀ i : Fin 3, 2 * p11Real (a i) + p11Real (2 * (a i) ^ 2 - 1) - (120 : ℝ) / (S_val : ℝ) ≤
      2 * softSeven (a i) + softSeven (2 * (a i) ^ 2 - 1) := fun i => by
    have h1 := (abs_sub_le_iff.1 (p11_bound (ha i).1)).2
    have h2 := (abs_sub_le_iff.1 (p11_bound (ha i).2)).2
    have herr : (120 : ℝ) / (S_val : ℝ) = 2 * ((40 : ℝ) / (S_val : ℝ)) + (40 : ℝ) / (S_val : ℝ) := by ring
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => ht i
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have herr2 : (360 : ℝ) / (S_val : ℝ) = ((3 : ℕ) : ℝ) * ((120 : ℝ) / (S_val : ℝ)) := by norm_num; ring
  linarith

def checkPlan (b : Box3) : Bool :=
  if b.a1.h < b.a0.l || b.a2.h < b.a1.l then true
  else
    let two0 := ivSub ⟨2 * (ivSq b.a0).l, 2 * (ivSq b.a0).h⟩ (ivC S_val)
    let two1 := ivSub ⟨2 * (ivSq b.a1).l, 2 * (ivSq b.a1).h⟩ (ivC S_val)
    let two2 := ivSub ⟨2 * (ivSq b.a2).l, 2 * (ivSq b.a2).h⟩ (ivC S_val)
    if b.a0.l > Q_iv.h || b.a1.l > Q_iv.h || b.a2.l > Q_iv.h ||
       two0.l > Q_iv.h || two1.l > Q_iv.h || two2.l > Q_iv.h then true
    else
      let r2_0 := ivSub (ivC S_val) (ivSq b.a0); let r2_1 := ivSub (ivC S_val) (ivSq b.a1); let r2_2 := ivSub (ivC S_val) (ivSq b.a2)
      if r2_0.h < 0 || r2_1.h < 0 || r2_2.h < 0 then true
      else if r2_0.l ≤ 0 || r2_1.l ≤ 0 || r2_2.l ≤ 0 then false
      else
        let r0 := ivSqrt r2_0; let r1 := ivSqrt r2_1; let r2 := ivSqrt r2_2
        let s0 := ivMul b.a0 b.a1; let s1 := ivMul b.a0 b.a2; let s2 := ivMul b.a1 b.a2
        let p0 := ivMul r0 r1; let p1 := ivMul r0 r2; let p2 := ivMul r1 r2
        let d0 := ivSub Q_iv s0; let d1 := ivSub Q_iv s1; let d2 := ivSub Q_iv s2
        if d0.h < 0 || d1.h < 0 || d2.h < 0 then true
        else if p0.l ≤ 0 || p1.l ≤ 0 || p2.l ≤ 0 then false
        else
          let c0 := ivClamp01 (ivDivPos (ivMax0 d0) p0)
          let c1 := ivClamp01 (ivDivPos (ivMax0 d1) p1)
          let c2 := ivClamp01 (ivDivPos (ivMax0 d2) p2)
          let c012 := ivMul c0 (ivMul c1 c2)
          let det := ivAdd (ivAdd (ivSq c0) (ivSq c1)) (ivAdd (ivSq c2) ⟨2 * c012.l, 2 * c012.h⟩)
          det.h < S_val

lemma checkPlan_sound {b : Box3} (hb : checkPlan b = true) {a d g : Fin 3 → ℝ}
    (ha : InBox b a) (hf : Feasible a d g) : False := by
  have hs := S_posR
  unfold checkPlan at hb
  dsimp only at hb
  split_ifs at hb with hord hcap hr2neg hr2pos hdneg hppos
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hord
    rcases hord with h | h
    · have : (b.a0.l : ℝ) ≤ (b.a1.h : ℝ) := by have := mul_le_mul_of_nonneg_left hf.ord.1 hs.le; linarith [ha.1.1, ha.2.1.2]
      exact not_le_of_gt h (by exact_mod_cast this)
    · have : (b.a1.l : ℝ) ≤ (b.a2.h : ℝ) := by have := mul_le_mul_of_nonneg_left hf.ord.2 hs.le; linarith [ha.2.1.1, ha.2.2.2]
      exact not_le_of_gt h (by exact_mod_cast this)
  · have hq0 : InIV (ivSub ⟨2 * (ivSq b.a0).l, 2 * (ivSq b.a0).h⟩ (ivC S_val)) (2 * (a 0) ^ 2 - 1) := by simpa [sq] using inIV_sub (inIV_two (inIV_sq ha.1)) inIV_S
    have hq1 : InIV (ivSub ⟨2 * (ivSq b.a1).l, 2 * (ivSq b.a1).h⟩ (ivC S_val)) (2 * (a 1) ^ 2 - 1) := by simpa [sq] using inIV_sub (inIV_two (inIV_sq ha.2.1)) inIV_S
    have hq2 : InIV (ivSub ⟨2 * (ivSq b.a2).l, 2 * (ivSq b.a2).h⟩ (ivC S_val)) (2 * (a 2) ^ 2 - 1) := by simpa [sq] using inIV_sub (inIV_two (inIV_sq ha.2.2)) inIV_S
    have hle : ∀ {I : IV} {x : ℝ}, InIV I x → x ≤ sevenCut → I.l ≤ Q_iv.h := fun {I x} hI hx => by
      exact_mod_cast (by have hmul := mul_le_mul_of_nonneg_left hx hs.le; linarith [hI.1, inIV_Q.2, hmul] : (I.l : ℝ) ≤ (Q_iv.h : ℝ))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hcap
    rcases hcap with (((((h | h) | h) | h) | h) | h)
    · exact not_le_of_gt h (hle ha.1 (hf.capA 0).1)
    · exact not_le_of_gt h (hle ha.2.1 (hf.capA 1).1)
    · exact not_le_of_gt h (hle ha.2.2 (hf.capA 2).1)
    · exact not_le_of_gt h (hle hq0 (hf.capA 0).2)
    · exact not_le_of_gt h (hle hq1 (hf.capA 1).2)
    · exact not_le_of_gt h (hle hq2 (hf.capA 2).2)
  · have hr0 : InIV (ivSub (ivC S_val) (ivSq b.a0)) (1 - (a 0) ^ 2) := by simpa [sq] using inIV_sub inIV_S (inIV_sq ha.1)
    have hr1 : InIV (ivSub (ivC S_val) (ivSq b.a1)) (1 - (a 1) ^ 2) := by simpa [sq] using inIV_sub inIV_S (inIV_sq ha.2.1)
    have hr2 : InIV (ivSub (ivC S_val) (ivSq b.a2)) (1 - (a 2) ^ 2) := by simpa [sq] using inIV_sub inIV_S (inIV_sq ha.2.2)
    have hpos : ∀ i, 0 < 1 - (a i) ^ 2 := fun i => (feasible_abs_a_lt_1 hf i).2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hr2neg
    rcases hr2neg with (h | h) | h
    · have h0 : (0 : ℝ) ≤ (S_val : ℝ) * (1 - (a 0) ^ 2) := mul_nonneg hs.le (hpos 0).le
      have h0' : (0 : ℤ) ≤ (ivSub (ivC S_val) (ivSq b.a0)).h := by exact_mod_cast (by linarith [hr0.2, h0] : (0 : ℝ) ≤ ((ivSub (ivC S_val) (ivSq b.a0)).h : ℝ))
      exact not_le_of_gt h h0'
    · have h1 : (0 : ℝ) ≤ (S_val : ℝ) * (1 - (a 1) ^ 2) := mul_nonneg hs.le (hpos 1).le
      have h1' : (0 : ℤ) ≤ (ivSub (ivC S_val) (ivSq b.a1)).h := by exact_mod_cast (by linarith [hr1.2, h1] : (0 : ℝ) ≤ ((ivSub (ivC S_val) (ivSq b.a1)).h : ℝ))
      exact not_le_of_gt h h1'
    · have h2 : (0 : ℝ) ≤ (S_val : ℝ) * (1 - (a 2) ^ 2) := mul_nonneg hs.le (hpos 2).le
      have h2' : (0 : ℤ) ≤ (ivSub (ivC S_val) (ivSq b.a2)).h := by exact_mod_cast (by linarith [hr2.2, h2] : (0 : ℝ) ≤ ((ivSub (ivC S_val) (ivSq b.a2)).h : ℝ))
      exact not_le_of_gt h h2'
  · have hd0 := inIV_sub inIV_Q (inIV_mul ha.1 ha.2.1); have hd1 := inIV_sub inIV_Q (inIV_mul ha.1 ha.2.2); have hd2 := inIV_sub inIV_Q (inIV_mul ha.2.1 ha.2.2)
    have hd_nn : ∀ e : Fin 3, 0 ≤ sevenCut - a (i1 e) * a (i2 e) := fun e => by linarith [hf.d_nn e, hf.capD e]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hdneg
    rcases hdneg with (h | h) | h
    · have h0 : (0 : ℝ) ≤ (S_val : ℝ) * (sevenCut - a 0 * a 1) := mul_nonneg hs.le (by have := hd_nn 0; simp only [i1, i2, Fin.isValue, ↓reduceIte] at this; exact this)
      have h0' : (0 : ℤ) ≤ (ivSub Q_iv (ivMul b.a0 b.a1)).h := by exact_mod_cast (by linarith [hd0.2, h0] : (0 : ℝ) ≤ ((ivSub Q_iv (ivMul b.a0 b.a1)).h : ℝ))
      exact not_le_of_gt h h0'
    · have h1 : (0 : ℝ) ≤ (S_val : ℝ) * (sevenCut - a 0 * a 2) := mul_nonneg hs.le (by have := hd_nn 1; simp only [i1, i2, Fin.isValue, Fin.reduceEq, ↓reduceIte] at this; exact this)
      have h1' : (0 : ℤ) ≤ (ivSub Q_iv (ivMul b.a0 b.a2)).h := by exact_mod_cast (by linarith [hd1.2, h1] : (0 : ℝ) ≤ ((ivSub Q_iv (ivMul b.a0 b.a2)).h : ℝ))
      exact not_le_of_gt h h1'
    · have h2 : (0 : ℝ) ≤ (S_val : ℝ) * (sevenCut - a 1 * a 2) := mul_nonneg hs.le (by have := hd_nn 2; simp only [i1, i2, Fin.isValue, Fin.reduceEq, ↓reduceIte] at this; exact this)
      have h2' : (0 : ℤ) ≤ (ivSub Q_iv (ivMul b.a1 b.a2)).h := by exact_mod_cast (by linarith [hd2.2, h2] : (0 : ℝ) ≤ ((ivSub Q_iv (ivMul b.a1 b.a2)).h : ℝ))
      exact not_le_of_gt h h2'
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hr2pos hppos; push Not at hr2pos hppos
    have hr0 := inIV_sqrt (by simpa [sq] using inIV_sub inIV_S (inIV_sq ha.1)) (feasible_abs_a_lt_1 hf 0).2.le
    have hr1 := inIV_sqrt (by simpa [sq] using inIV_sub inIV_S (inIV_sq ha.2.1)) (feasible_abs_a_lt_1 hf 1).2.le
    have hr2 := inIV_sqrt (by simpa [sq] using inIV_sub inIV_S (inIV_sq ha.2.2)) (feasible_abs_a_lt_1 hf 2).2.le
    have hp0 := inIV_mul hr0 hr1; have hp1 := inIV_mul hr0 hr2; have hp2 := inIV_mul hr1 hr2
    set R0 := Real.sqrt (1 - (a 0) ^ 2); set R1 := Real.sqrt (1 - (a 1) ^ 2); set R2 := Real.sqrt (1 - (a 2) ^ 2)
    have hP0 : 0 < R0 * R1 := mul_pos (Real.sqrt_pos.2 (feasible_abs_a_lt_1 hf 0).2) (Real.sqrt_pos.2 (feasible_abs_a_lt_1 hf 1).2)
    have hP1 : 0 < R0 * R2 := mul_pos (Real.sqrt_pos.2 (feasible_abs_a_lt_1 hf 0).2) (Real.sqrt_pos.2 (feasible_abs_a_lt_1 hf 2).2)
    have hP2 : 0 < R1 * R2 := mul_pos (Real.sqrt_pos.2 (feasible_abs_a_lt_1 hf 1).2) (Real.sqrt_pos.2 (feasible_abs_a_lt_1 hf 2).2)
    have hmax : ∀ {x P : ℝ}, 0 < P → max 0 (max 0 x / P) = max 0 (x / P) := fun {x P} hP => by
      rcases le_total x 0 with hx | hx
      · simp [max_eq_left hx, div_nonpos_of_nonpos_of_nonneg hx hP.le]
      · simp [max_eq_right hx, div_nonneg hx hP.le]
    set C0 := min 1 (max 0 ((sevenCut - a 0 * a 1) / (R0 * R1)))
    set C1 := min 1 (max 0 ((sevenCut - a 0 * a 2) / (R0 * R2)))
    set C2 := min 1 (max 0 ((sevenCut - a 1 * a 2) / (R1 * R2)))
    have hc0 : InIV (ivClamp01 (ivDivPos (ivMax0 (ivSub Q_iv (ivMul b.a0 b.a1))) (ivMul (ivSqrt (ivSub (ivC S_val) (ivSq b.a0))) (ivSqrt (ivSub (ivC S_val) (ivSq b.a1)))))) C0 := by
      have h := inIV_clamp01 (inIV_divPos (inIV_max0 (inIV_sub inIV_Q (inIV_mul ha.1 ha.2.1))) hp0 hppos.1.1)
      rwa [hmax hP0] at h
    have hc1 : InIV (ivClamp01 (ivDivPos (ivMax0 (ivSub Q_iv (ivMul b.a0 b.a2))) (ivMul (ivSqrt (ivSub (ivC S_val) (ivSq b.a0))) (ivSqrt (ivSub (ivC S_val) (ivSq b.a2)))))) C1 := by
      have h := inIV_clamp01 (inIV_divPos (inIV_max0 (inIV_sub inIV_Q (inIV_mul ha.1 ha.2.2))) hp1 hppos.1.2)
      rwa [hmax hP1] at h
    have hc2 : InIV (ivClamp01 (ivDivPos (ivMax0 (ivSub Q_iv (ivMul b.a1 b.a2))) (ivMul (ivSqrt (ivSub (ivC S_val) (ivSq b.a1))) (ivSqrt (ivSub (ivC S_val) (ivSq b.a2)))))) C2 := by
      have h := inIV_clamp01 (inIV_divPos (inIV_max0 (inIV_sub inIV_Q (inIV_mul ha.2.1 ha.2.2))) hp2 hppos.2)
      rwa [hmax hP2] at h
    have hdet_iv := inIV_add (inIV_add (inIV_sq hc0) (inIV_sq hc1)) (inIV_add (inIV_sq hc2) (inIV_two (inIV_mul hc0 (inIV_mul hc1 hc2))))
    have hg0 : |g 0| ≤ C0 := by
      have ha0 := hf.g_abs 0; simp [i1, i2] at ha0; have hc0' := hf.capD 0; simp [i1, i2] at hc0'
      exact le_min (hf.g_bnd 0) (le_max_of_le_right ((le_div_iff₀ hP0).2 (by linarith)))
    have hg1 : |g 1| ≤ C1 := by
      have ha1 := hf.g_abs 1; simp [i1, i2] at ha1; have hc1' := hf.capD 1; simp [i1, i2] at hc1'
      exact le_min (hf.g_bnd 1) (le_max_of_le_right ((le_div_iff₀ hP1).2 (by linarith)))
    have hg2 : |g 2| ≤ C2 := by
      have ha2 := hf.g_abs 2; simp [i1, i2] at ha2; have hc2' := hf.capD 2; simp [i1, i2] at hc2'
      exact le_min (hf.g_bnd 2) (le_max_of_le_right ((le_div_iff₀ hP2).2 (by linarith)))
    have hdet_ge1 : 1 ≤ C0 * C0 + C1 * C1 + (C2 * C2 + 2 * (C0 * (C1 * C2))) := by
      have hg := hf.g_det
      have hdg : 1 ≤ |g 0| ^ 2 + |g 1| ^ 2 + |g 2| ^ 2 + 2 * (|g 0| * (|g 1| * |g 2|)) := by
        have hsq0 : (g 0) ^ 2 = |g 0| ^ 2 := (sq_abs _).symm
        have hsq1 : (g 1) ^ 2 = |g 1| ^ 2 := (sq_abs _).symm
        have hsq2 : (g 2) ^ 2 = |g 2| ^ 2 := (sq_abs _).symm
        have hab : -(g 0 * g 1 * g 2) ≤ |g 0| * |g 1| * |g 2| := by
          calc -(g 0 * g 1 * g 2) ≤ |g 0 * g 1 * g 2| := neg_le_abs _
            _ = |g 0| * |g 1| * |g 2| := by simp [abs_mul]
        have h2a : -(2 * g 0 * g 1 * g 2) ≤ 2 * (|g 0| * (|g 1| * |g 2|)) := by
          have : 2 * (-(g 0 * g 1 * g 2)) ≤ 2 * (|g 0| * |g 1| * |g 2|) := mul_le_mul_of_nonneg_left hab zero_le_two
          linarith [show 2 * (-(g 0 * g 1 * g 2)) = -(2 * g 0 * g 1 * g 2) by ring,
                    show 2 * (|g 0| * |g 1| * |g 2|) = 2 * (|g 0| * (|g 1| * |g 2|)) by ring]
        linarith [hf.g_det]
      have hc00 : 0 ≤ C0 := le_trans (abs_nonneg _) hg0
      have hc10 : 0 ≤ C1 := le_trans (abs_nonneg _) hg1
      have hc20 : 0 ≤ C2 := le_trans (abs_nonneg _) hg2
      have hp00 : |g 0| ^ 2 ≤ C0 * C0 := by rw [sq]; exact mul_le_mul hg0 hg0 (abs_nonneg _) hc00
      have hp11 : |g 1| ^ 2 ≤ C1 * C1 := by rw [sq]; exact mul_le_mul hg1 hg1 (abs_nonneg _) hc10
      have hp22 : |g 2| ^ 2 ≤ C2 * C2 := by rw [sq]; exact mul_le_mul hg2 hg2 (abs_nonneg _) hc20
      have hp012 : |g 0| * (|g 1| * |g 2|) ≤ C0 * (C1 * C2) :=
        mul_le_mul hg0 (mul_le_mul hg1 hg2 (abs_nonneg _) hc10) (by positivity) hc00
      linarith
    simp only [decide_eq_true_eq] at hb
    have hlt := (Int.cast_lt (R := ℝ)).2 hb
    have hS_le : (S_val : ℝ) ≤ (S_val : ℝ) * (C0 * C0 + C1 * C1 + (C2 * C2 + 2 * (C0 * (C1 * C2)))) := by
      simpa using mul_le_mul_of_nonneg_left hdet_ge1 hs.le
    linarith [hdet_iv.2, hlt, hS_le]

def midBox (b : Box3) : Box3 :=
  let m0 := fdivLo (b.a0.l + b.a0.h) 2; let m1 := fdivLo (b.a1.l + b.a1.h) 2; let m2 := fdivLo (b.a2.l + b.a2.h) 2
  ⟨⟨m0, m0⟩, ⟨m1, m1⟩, ⟨m2, m2⟩⟩

noncomputable def midPt (b : Box3) : Fin 3 → ℝ :=
  fun i => (if i = 0 then (fdivLo (b.a0.l + b.a0.h) 2 : ℝ) else if i = 1 then (fdivLo (b.a1.l + b.a1.h) 2 : ℝ) else (fdivLo (b.a2.l + b.a2.h) 2 : ℝ)) / S_val

def evalTaylorCheck (b : Box3) (lam0 lam1 : ℤ) (F_mid F_box : J2) : Bool :=
  let m0 := fdivLo (b.a0.l + b.a0.h) 2; let m1 := fdivLo (b.a1.l + b.a1.h) 2; let m2 := fdivLo (b.a2.l + b.a2.h) 2
  if 0 ≤ lam0 && 0 ≤ lam1 && b.a0.l ≤ m0 && m0 ≤ b.a0.h && b.a1.l ≤ m1 && m1 ≤ b.a1.h && b.a2.l ≤ m2 && m2 ≤ b.a2.h then
    let w0 := max (m0 - b.a0.l) (b.a0.h - m0); let w1 := max (m1 - b.a1.l) (b.a1.h - m1); let w2 := max (m2 - b.a2.l) (b.a2.h - m2)
    let val := F_mid.v.l - ERR_V - fdivHi (lam0 * (m1 - m0)) S_val - fdivHi (lam1 * (m2 - m1)) S_val
    let g0 := ivAdd F_mid.g0 (ivC lam0); let g1 := ivAdd F_mid.g1 (ivC (lam1 - lam0)); let g2 := ivAdd F_mid.g2 (ivC (-lam1))
    let absIV (x : IV) : ℤ := max (abs x.l) (abs x.h)
    let lin_err := fdivHi (absIV g0 * w0) S_val + fdivHi (absIV g1 * w1) S_val + fdivHi (absIV g2 * w2) S_val
    let diag (hii wi : ℤ) : ℤ := fdivLo (min 0 hii * fdivHi (wi * wi) S_val) (2 * S_val)
    let off (hij : IV) (wi wj : ℤ) : ℤ := fdivHi (absIV hij * fdivHi (wi * wj) S_val) S_val
    let quad_err := diag F_box.h00.l w0 + diag F_box.h11.l w1 + diag F_box.h22.l w2 -
                   off F_box.h01 w0 w1 - off F_box.h02 w0 w2 - off F_box.h12 w1 w2
    T_iv.h < val - lin_err + quad_err
  else false

lemma evalTaylorCheck_sound {b : Box3} {lam0 lam1 : ℤ} {F_mid F_box : J2} {F : J2R}
    (hF : HasJ2On (BoxSet b) F) (hm_in : InJ2 F_mid F (midPt b)) (hb_in : ∀ x ∈ BoxSet b, InJ2 F_box F x)
    (hchk : evalTaylorCheck b lam0 lam1 F_mid F_box = true) {a : Fin 3 → ℝ} (ha : InBox b a) (hord : a 0 ≤ a 1 ∧ a 1 ≤ a 2) :
    (T_iv.h : ℝ) < (S_val : ℝ) * (F.v a) - (ERR_V : ℝ) := by
  have hs := S_posR; have hne := hs.ne'
  unfold evalTaylorCheck at hchk
  dsimp only at hchk
  split_ifs at hchk with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hm0l⟩, hm0h⟩, hm1l⟩, hm1h⟩, hm2l⟩, hm2h⟩
    simp only [decide_eq_true_eq] at hchk
    set m := midPt b
    have hm_box : InBox b m := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [InIV, m, midPt, mul_div_cancel₀ _ hne] <;> constructor <;> exact_mod_cast ‹_›
    obtain ⟨τ, hτ, htay⟩ := taylor2_seg hF (fun t ht => boxSet_seg hm_box ha ht)
    set ξ := m + τ • (a - m)
    have hξ : InBox b ξ := boxSet_seg hm_box ha ⟨hτ.1.le, hτ.2.le⟩
    have hξ_in := hb_in _ hξ; have hsym := hF.1 _ hξ
    set w0 := max (fdivLo (b.a0.l + b.a0.h) 2 - b.a0.l) (b.a0.h - fdivLo (b.a0.l + b.a0.h) 2)
    set w1 := max (fdivLo (b.a1.l + b.a1.h) 2 - b.a1.l) (b.a1.h - fdivLo (b.a1.l + b.a1.h) 2)
    set w2 := max (fdivLo (b.a2.l + b.a2.h) 2 - b.a2.l) (b.a2.h - fdivLo (b.a2.l + b.a2.h) 2)
    have hd_bnd : |S_val * (a 0 - m 0)| ≤ w0 ∧ |S_val * (a 1 - m 1)| ≤ w1 ∧ |S_val * (a 2 - m 2)| ≤ w2 := by
      have aux : ∀ {l h mv : ℤ} {x : ℝ}, l ≤ mv → mv ≤ h → (l : ℝ) ≤ S_val * x → S_val * x ≤ h →
          |S_val * (x - (mv : ℝ) / S_val)| ≤ (max (mv - l) (h - mv) : ℤ) := fun {l h mv x} hlm hmh hx1 hx2 => by
        have eq1 : S_val * (x - (mv : ℝ) / S_val) = S_val * x - mv := by field_simp
        rw [eq1, abs_le]
        have hm1 : (mv - l : ℝ) ≤ ((max (mv - l) (h - mv) : ℤ) : ℝ) := by exact_mod_cast le_max_left (mv - l) (h - mv)
        have hm2 : (h - mv : ℝ) ≤ ((max (mv - l) (h - mv) : ℤ) : ℝ) := by exact_mod_cast le_max_right (mv - l) (h - mv)
        constructor <;> linarith
      exact ⟨aux hm0l hm0h ha.1.1 ha.1.2, aux hm1l hm1h ha.2.1.1 ha.2.1.2, aux hm2l hm2h ha.2.2.1 ha.2.2.2⟩
    have hl0R : (0 : ℝ) ≤ lam0 := by exact_mod_cast hl0
    have hl1R : (0 : ℝ) ≤ lam1 := by exact_mod_cast hl1
    have hkkt : F.v a ≥ F.v m + ((F.g 0 m + lam0 / S_val) * (a 0 - m 0) + (F.g 1 m + (lam1 - lam0) / S_val) * (a 1 - m 1) +
        (F.g 2 m - lam1 / S_val) * (a 2 - m 2)) - (lam0 / S_val) * (m 1 - m 0) - (lam1 / S_val) * (m 2 - m 1) +
        (1 / 2 : ℝ) * (F.h 0 0 ξ * (a 0 - m 0) ^ 2 + F.h 1 1 ξ * (a 1 - m 1) ^ 2 + F.h 2 2 ξ * (a 2 - m 2) ^ 2) +
        (F.h 0 1 ξ * (a 0 - m 0) * (a 1 - m 1) + F.h 0 2 ξ * (a 0 - m 0) * (a 2 - m 2) + F.h 1 2 ξ * (a 1 - m 1) * (a 2 - m 2)) := by
      have h01 := hsym 1 0; have h02 := hsym 2 0; have h12 := hsym 2 1
      have hexp : ∑ i : Fin 3, F.g i m * (a i - m i) = F.g 0 m * (a 0 - m 0) + F.g 1 m * (a 1 - m 1) + F.g 2 m * (a 2 - m 2) := by simp [Fin.sum_univ_three]
      have hhess : ∑ i : Fin 3, ∑ j : Fin 3, F.h i j ξ * (a i - m i) * (a j - m j) =
          F.h 0 0 ξ * (a 0 - m 0) ^ 2 + F.h 1 1 ξ * (a 1 - m 1) ^ 2 + F.h 2 2 ξ * (a 2 - m 2) ^ 2 +
          2 * (F.h 0 1 ξ * (a 0 - m 0) * (a 1 - m 1) + F.h 0 2 ξ * (a 0 - m 0) * (a 2 - m 2) + F.h 1 2 ξ * (a 1 - m 1) * (a 2 - m 2)) := by
        simp [Fin.sum_univ_three, h01, h02, h12]; ring
      have hord1 : 0 ≤ (lam0 : ℝ) / S_val * (a 1 - a 0) := mul_nonneg (div_nonneg hl0R hs.le) (by linarith [hord.1])
      have hord2 : 0 ≤ (lam1 : ℝ) / S_val * (a 2 - a 1) := mul_nonneg (div_nonneg hl1R hs.le) (by linarith [hord.2])
      have halg : F.v m + (∑ i : Fin 3, F.g i m * (a i - m i)) + (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, F.h i j ξ * (a i - m i) * (a j - m j)) =
          F.v m + ((F.g 0 m + lam0 / S_val) * (a 0 - m 0) + (F.g 1 m + (lam1 - lam0) / S_val) * (a 1 - m 1) +
            (F.g 2 m - lam1 / S_val) * (a 2 - m 2)) - (lam0 / S_val) * (m 1 - m 0) - (lam1 / S_val) * (m 2 - m 1) +
            (1 / 2 : ℝ) * (F.h 0 0 ξ * (a 0 - m 0) ^ 2 + F.h 1 1 ξ * (a 1 - m 1) ^ 2 + F.h 2 2 ξ * (a 2 - m 2) ^ 2) +
            (F.h 0 1 ξ * (a 0 - m 0) * (a 1 - m 1) + F.h 0 2 ξ * (a 0 - m 0) * (a 2 - m 2) + F.h 1 2 ξ * (a 1 - m 1) * (a 2 - m 2)) +
            (lam0 / S_val * (a 1 - a 0) + lam1 / S_val * (a 2 - a 1)) := by
        rw [hexp, hhess]; ring
      linarith [htay, halg, hord1, hord2]
    have hm_sub : ∀ {I : IV} {x : ℝ} {c : ℤ}, InIV I x → InIV (ivAdd I (ivC c)) (x + (c : ℝ) / S_val) :=
      fun hI => inIV_add hI (inIV_c _ _ (by field_simp))
    have hlin_b : ∀ {G : IV} {gr d : ℝ} {w : ℤ}, InIV G gr → |S_val * d| ≤ (w : ℝ) →
        -(fdivHi (max (abs G.l) (abs G.h) * w) S_val : ℝ) ≤ S_val * (gr * d) := by
      intro G gr d w hG hd
      set M : ℤ := max (abs G.l) (abs G.h)
      have h1' : (-M : ℝ) ≤ G.l := by
        have h1z : -M ≤ G.l := by have := le_trans (neg_le_abs G.l) (le_max_left (abs G.l) (abs G.h)); dsimp [M]; linarith
        exact_mod_cast h1z
      have h2' : (G.h : ℝ) ≤ M := by
        exact_mod_cast le_trans (le_abs_self G.h) (le_max_right (abs G.l) (abs G.h))
      have hgr_abs : |S_val * gr| ≤ M := abs_le.2 ⟨h1'.trans hG.1, hG.2.trans h2'⟩
      have hprod : |S_val * gr * (S_val * d)| ≤ (M * w : ℤ) := by
        rw [abs_mul, Int.cast_mul]; exact mul_le_mul hgr_abs hd (abs_nonneg _) (le_trans (abs_nonneg _) hgr_abs)
      have hfh := le_fdivHi (a := M * w) S_posZ; rw [Int.cast_mul] at hfh
      have heq : S_val * gr * (S_val * d) = (S_val * (gr * d)) * S_val := by ring
      have hlb : -((fdivHi (M * w) S_val : ℤ) : ℝ) * S_val ≤ (S_val * (gr * d)) * S_val := by
        have h_abs1 := (abs_le.1 hprod).1
        rw [Int.cast_mul] at h_abs1
        linarith
      exact le_of_mul_le_mul_right hlb hs
    have hdiag_b : ∀ {hii_l wi : ℤ} {hreal d : ℝ}, (hii_l : ℝ) ≤ S_val * hreal → |S_val * d| ≤ (wi : ℝ) →
        (fdivLo (min 0 hii_l * fdivHi (wi * wi) S_val) (2 * S_val) : ℝ) ≤ S_val * ((1 / 2 : ℝ) * hreal * d ^ 2) := by
      intro hii_l wi hreal d hh hd
      have hsq : (S_val * d) ^ 2 ≤ (wi : ℝ) * wi := by
        rw [← sq_abs, sq]; exact mul_le_mul hd hd (abs_nonneg _) (le_trans (abs_nonneg _) hd)
      have hw2 := le_fdivHi (a := wi * wi) S_posZ; rw [Int.cast_mul] at hw2
      have hd_le_hw2 : (S_val * d) ^ 2 / S_val ≤ (fdivHi (wi * wi) S_val : ℝ) := (div_le_iff₀ hs).2 (le_trans hsq hw2)
      set m0 : ℤ := min 0 hii_l
      have hm0_le0 : (m0 : ℝ) ≤ 0 := by exact_mod_cast min_le_left 0 hii_l
      have hm0_leH : (m0 : ℝ) ≤ S_val * hreal := le_trans (by exact_mod_cast min_le_right 0 hii_l) hh
      have h1 : (m0 : ℝ) * (fdivHi (wi * wi) S_val : ℝ) ≤ (m0 : ℝ) * ((S_val * d) ^ 2 / S_val) :=
        mul_le_mul_of_nonpos_left hd_le_hw2 hm0_le0
      have h2 : (m0 : ℝ) * ((S_val * d) ^ 2 / S_val) ≤ (S_val * hreal) * ((S_val * d) ^ 2 / S_val) :=
        mul_le_mul_of_nonneg_right hm0_leH (div_nonneg (sq_nonneg _) hs.le)
      have h2s : (0 : ℤ) < 2 * S_val := by linarith [S_posZ]
      have hfl := fdivLo_le (a := m0 * fdivHi (wi * wi) S_val) h2s
      rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat] at hfl
      have hr : S_val * ((1 / 2 : ℝ) * hreal * d ^ 2) * (2 * S_val) = (S_val * hreal) * ((S_val * d) ^ 2 / S_val) := by
        field_simp
      have hchain : (fdivLo (m0 * fdivHi (wi * wi) S_val) (2 * S_val) : ℝ) * (2 * S_val) ≤
          S_val * ((1 / 2 : ℝ) * hreal * d ^ 2) * (2 * S_val) := by linarith [hfl, h1, h2, hr]
      exact le_of_mul_le_mul_right hchain (by positivity)
    have hoff_b : ∀ {H : IV} {hreal di dj : ℝ} {wi wj : ℤ}, InIV H hreal → |S_val * di| ≤ (wi : ℝ) → |S_val * dj| ≤ (wj : ℝ) →
        -(fdivHi (max (abs H.l) (abs H.h) * fdivHi (wi * wj) S_val) S_val : ℝ) ≤ S_val * (hreal * di * dj) := by
      intro H hreal di dj wi wj hH hdi hdj
      set M : ℤ := max (abs H.l) (abs H.h)
      have h1' : (-M : ℝ) ≤ H.l := by
        have h1z : -M ≤ H.l := by have := le_trans (neg_le_abs H.l) (le_max_left (abs H.l) (abs H.h)); dsimp [M]; linarith
        exact_mod_cast h1z
      have h2' : (H.h : ℝ) ≤ M := by
        exact_mod_cast le_trans (le_abs_self H.h) (le_max_right (abs H.l) (abs H.h))
      have habs : |S_val * hreal| ≤ M := abs_le.2 ⟨h1'.trans hH.1, hH.2.trans h2'⟩
      have hwi_nn : (0 : ℝ) ≤ wi := le_trans (abs_nonneg _) hdi
      have hww : |(S_val * di) * (S_val * dj)| ≤ (wi : ℝ) * wj := by
        rw [abs_mul]; exact mul_le_mul hdi hdj (abs_nonneg _) hwi_nn
      have hhw := le_fdivHi (a := wi * wj) S_posZ; rw [Int.cast_mul] at hhw
      have hww2 : |(S_val * di) * (S_val * dj)| ≤ (fdivHi (wi * wj) S_val : ℝ) * S_val := hww.trans hhw
      have hmul : |S_val * hreal * ((S_val * di) * (S_val * dj))| ≤ (M : ℝ) * ((fdivHi (wi * wj) S_val : ℝ) * S_val) := by
        rw [abs_mul]
        exact mul_le_mul habs hww2 (abs_nonneg _) (le_trans (abs_nonneg _) habs)
      have hfh := le_fdivHi (a := M * fdivHi (wi * wj) S_val) S_posZ; rw [Int.cast_mul] at hfh
      have hfh' : (M : ℝ) * ((fdivHi (wi * wj) S_val : ℝ) * S_val) ≤ (fdivHi (M * fdivHi (wi * wj) S_val) S_val : ℝ) * (S_val * S_val) := by
        have hl : (M : ℝ) * ((fdivHi (wi * wj) S_val : ℝ) * S_val) = ((M : ℝ) * fdivHi (wi * wj) S_val) * S_val := by ring
        rw [hl]; exact (mul_le_mul_of_nonneg_right hfh hs.le).trans_eq (mul_assoc _ _ _)
      have hneg : -(fdivHi (M * fdivHi (wi * wj) S_val) S_val : ℝ) * (S_val * S_val) ≤
          (S_val * (hreal * di * dj)) * (S_val * S_val) := by
        have h_abs1 := (abs_le.1 hmul).1
        have heq : S_val * hreal * ((S_val * di) * (S_val * dj)) = (S_val * (hreal * di * dj)) * (S_val * S_val) := by ring
        linarith
      exact le_of_mul_le_mul_right hneg (mul_pos hs hs)
    have hval1 : (F_mid.v.l : ℝ) ≤ S_val * F.v m := hm_in.1.1
    have hm10 : S_val * ((lam0 : ℝ) / S_val * (m 1 - m 0)) ≤ (fdivHi (lam0 * (fdivLo (b.a1.l + b.a1.h) 2 - fdivLo (b.a0.l + b.a0.h) 2)) S_val : ℝ) := by
      have hfh := le_fdivHi (a := lam0 * (fdivLo (b.a1.l + b.a1.h) 2 - fdivLo (b.a0.l + b.a0.h) 2)) S_posZ
      have hm_eq : S_val * ((lam0 : ℝ) / S_val * (m 1 - m 0)) = (lam0 : ℝ) * (fdivLo (b.a1.l + b.a1.h) 2 - fdivLo (b.a0.l + b.a0.h) 2 : ℤ) / S_val := by
        simp [m, midPt]; field_simp
      rw [hm_eq]; exact (div_le_iff₀ hs).2 (by push_cast at hfh ⊢; linarith)
    have hm21 : S_val * ((lam1 : ℝ) / S_val * (m 2 - m 1)) ≤ (fdivHi (lam1 * (fdivLo (b.a2.l + b.a2.h) 2 - fdivLo (b.a1.l + b.a1.h) 2)) S_val : ℝ) := by
      have hfh := le_fdivHi (a := lam1 * (fdivLo (b.a2.l + b.a2.h) 2 - fdivLo (b.a1.l + b.a1.h) 2)) S_posZ
      have hm_eq : S_val * ((lam1 : ℝ) / S_val * (m 2 - m 1)) = (lam1 : ℝ) * (fdivLo (b.a2.l + b.a2.h) 2 - fdivLo (b.a1.l + b.a1.h) 2 : ℤ) / S_val := by
        simp [m, midPt]; field_simp
      rw [hm_eq]; exact (div_le_iff₀ hs).2 (by push_cast at hfh ⊢; linarith)
    have hl0' := hlin_b (hm_sub hm_in.2.1 (c := lam0)) hd_bnd.1
    have hl1' := hlin_b (hm_sub hm_in.2.2.1 (c := lam1 - lam0)) hd_bnd.2.1
    have hl2' := hlin_b (hm_sub hm_in.2.2.2.1 (c := -lam1)) hd_bnd.2.2
    have hdg0 := hdiag_b hξ_in.2.2.2.2.1.1 hd_bnd.1
    have hdg1 := hdiag_b hξ_in.2.2.2.2.2.2.2.1.1 hd_bnd.2.1
    have hdg2 := hdiag_b hξ_in.2.2.2.2.2.2.2.2.2.1 hd_bnd.2.2
    have hof01 := hoff_b hξ_in.2.2.2.2.2.1 hd_bnd.1 hd_bnd.2.1
    have hof02 := hoff_b hξ_in.2.2.2.2.2.2.1 hd_bnd.1 hd_bnd.2.2
    have hof12 := hoff_b hξ_in.2.2.2.2.2.2.2.2.1 hd_bnd.2.1 hd_bnd.2.2
    have hcast_lt := (Int.cast_lt (R := ℝ)).2 hchk
    push_cast at hcast_lt
    have heq_g1 : ((lam1 - lam0 : ℤ) : ℝ) / S_val = (lam1 - lam0) / S_val := by push_cast; ring
    have heq_g2 : ((-lam1 : ℤ) : ℝ) / S_val = -(lam1 / S_val) := by push_cast; ring
    rw [heq_g1] at hl1'; rw [heq_g2] at hl2'
    have hmultS : (S_val : ℝ) * F.v a ≥ _ := mul_le_mul_of_nonneg_left hkkt hs.le
    linarith

def buildBaseJ2 (b : Box3) : J2 :=
  let a0 := j2Var 0 b.a0; let a1 := j2Var 1 b.a1; let a2 := j2Var 2 b.a2
  let t0 := j2Sub (j2Sc (ivC (2 * S_val)) (j2Sq a0)) (j2Const (ivC S_val))
  let t1 := j2Sub (j2Sc (ivC (2 * S_val)) (j2Sq a1)) (j2Const (ivC S_val))
  let t2 := j2Sub (j2Sc (ivC (2 * S_val)) (j2Sq a2)) (j2Const (ivC S_val))
  let e0 := j2Add (j2Sc (ivC (2 * S_val)) (j2Chain (j1P11 a0.v) a0)) (j2Chain (j1P11 t0.v) t0)
  let e1 := j2Add (j2Sc (ivC (2 * S_val)) (j2Chain (j1P11 a1.v) a1)) (j2Chain (j1P11 t1.v) t1)
  let e2 := j2Add (j2Sc (ivC (2 * S_val)) (j2Chain (j1P11 a2.v) a2)) (j2Chain (j1P11 t2.v) t2)
  j2Add e0 (j2Add e1 e2)

noncomputable def baseJ2R : J2R :=
  let a0 := j2rVar 0; let a1 := j2rVar 1; let a2 := j2rVar 2
  let t0 := j2rSub (j2rSc 2 (j2rMul a0 a0)) (j2rConst 1)
  let t1 := j2rSub (j2rSc 2 (j2rMul a1 a1)) (j2rConst 1)
  let t2 := j2rSub (j2rSc 2 (j2rMul a2 a2)) (j2rConst 1)
  let e0 := j2rAdd (j2rSc 2 (j2rChain p11Real p11D1 p11D2 a0)) (j2rChain p11Real p11D1 p11D2 t0)
  let e1 := j2rAdd (j2rSc 2 (j2rChain p11Real p11D1 p11D2 a1)) (j2rChain p11Real p11D1 p11D2 t1)
  let e2 := j2rAdd (j2rSc 2 (j2rChain p11Real p11D1 p11D2 a2)) (j2rChain p11Real p11D1 p11D2 t2)
  j2rAdd e0 (j2rAdd e1 e2)

lemma inJ2_base {b : Box3} {x : Fin 3 → ℝ} (hx : InBox b x) : InJ2 (buildBaseJ2 b) baseJ2R x := by
  have h2S : InIV (ivC (2 * S_val)) 2 := inIV_c _ _ (by push_cast; ring)
  have ha0 := inJ2_var0 hx.1; have ha1 := inJ2_var1 hx.2.1; have ha2 := inJ2_var2 hx.2.2
  have ht0 := inJ2_sub (inJ2_sc h2S (inJ2_sq ha0)) (inJ2_const inIV_S x)
  have ht1 := inJ2_sub (inJ2_sc h2S (inJ2_sq ha1)) (inJ2_const inIV_S x)
  have ht2 := inJ2_sub (inJ2_sc h2S (inJ2_sq ha2)) (inJ2_const inIV_S x)
  have he0 := inJ2_add (inJ2_sc h2S (inJ2_chain (inJ1D_p11 hx.1) ha0)) (inJ2_chain (inJ1D_p11 ht0.1) ht0)
  have he1 := inJ2_add (inJ2_sc h2S (inJ2_chain (inJ1D_p11 hx.2.1) ha1)) (inJ2_chain (inJ1D_p11 ht1.1) ht1)
  have he2 := inJ2_add (inJ2_sc h2S (inJ2_chain (inJ1D_p11 hx.2.2) ha2)) (inJ2_chain (inJ1D_p11 ht2.1) ht2)
  exact inJ2_add he0 (inJ2_add he1 he2)

lemma hasJ2_base (S : Set (Fin 3 → ℝ)) : HasJ2On S baseJ2R := by
  have ha0 := hasJ2_var S 0; have ha1 := hasJ2_var S 1; have ha2 := hasJ2_var S 2
  have ht0 := hasJ2_sub (hasJ2_sc 2 (hasJ2_mul ha0 ha0)) (hasJ2_const S 1)
  have ht1 := hasJ2_sub (hasJ2_sc 2 (hasJ2_mul ha1 ha1)) (hasJ2_const S 1)
  have ht2 := hasJ2_sub (hasJ2_sc 2 (hasJ2_mul ha2 ha2)) (hasJ2_const S 1)
  have hp : ∀ {U : J2R}, HasJ2On S U → HasJ2On S (j2rChain p11Real p11D1 p11D2 U) := fun hU =>
    hasJ2_chain (fun _ _ => ⟨hasDerivAt_p11Real _, hasDerivAt_p11D1 _⟩) hU
  exact hasJ2_add (hasJ2_add (hasJ2_sc 2 (hp ha0)) (hp ht0))
    (hasJ2_add (hasJ2_add (hasJ2_sc 2 (hp ha1)) (hp ht1)) (hasJ2_add (hasJ2_sc 2 (hp ha2)) (hp ht2)))

/-! ### Det and Phi Leaf Checkers and Complete Soundness -/

def buildDetJ2 (b : Box3) (W : ℤ) : J2 :=
  let a0 := j2Var 0 b.a0; let a1 := j2Var 1 b.a1; let a2 := j2Var 2 b.a2
  let o0 := j2Sub (j2Const (ivC S_val)) (j2Sq a0)
  let o1 := j2Sub (j2Const (ivC S_val)) (j2Sq a1)
  let o2 := j2Sub (j2Const (ivC S_val)) (j2Sq a2)
  let r0 := j2Chain (j1Sqrt o0.v) o0; let r1 := j2Chain (j1Sqrt o1.v) o1; let r2 := j2Chain (j1Sqrt o2.v) o2
  let s0 := j2Mul a0 a1; let s1 := j2Mul a0 a2; let s2 := j2Mul a1 a2
  let d0 := j2Sub (j2Const Q_iv) s0; let d1 := j2Sub (j2Const Q_iv) s1; let d2 := j2Sub (j2Const Q_iv) s2
  let p0 := j2Mul r0 r1; let p1 := j2Mul r0 r2; let p2 := j2Mul r1 r2
  let c0 := j2Mul d0 (j2Chain (j1Inv p0.v) p0); let c1 := j2Mul d1 (j2Chain (j1Inv p1.v) p1); let c2 := j2Mul d2 (j2Chain (j1Inv p2.v) p2)
  let e0 := j2Sc (ivC (4 * S_val)) (j2Mul (j2Chain (j1P11 s0.v) s0) (j2Chain (j1Cosh5 d0.v) d0))
  let e1 := j2Sc (ivC (4 * S_val)) (j2Mul (j2Chain (j1P11 s1.v) s1) (j2Chain (j1Cosh5 d1.v) d1))
  let e2 := j2Sc (ivC (4 * S_val)) (j2Mul (j2Chain (j1P11 s2.v) s2) (j2Chain (j1Cosh5 d2.v) d2))
  let E := j2Add (buildBaseJ2 b) (j2Add e0 (j2Add e1 e2))
  let detj := j2Add (j2Add (j2Sq c0) (j2Sq c1)) (j2Add (j2Sq c2) (j2Sc (ivC (2 * S_val)) (j2Mul c0 (j2Mul c1 c2))))
  j2Sub E (j2Sc (ivC W) (j2Sub detj (j2Const (ivC S_val))))

noncomputable def detJ2R (W : ℝ) : J2R :=
  let a0 := j2rVar 0; let a1 := j2rVar 1; let a2 := j2rVar 2
  let o0 := j2rSub (j2rConst 1) (j2rMul a0 a0); let o1 := j2rSub (j2rConst 1) (j2rMul a1 a1); let o2 := j2rSub (j2rConst 1) (j2rMul a2 a2)
  let sqD := fun y : ℝ => 1 / (2 * Real.sqrt y); let sqD2 := fun y : ℝ => -(1 / (4 * (Real.sqrt y * (Real.sqrt y * Real.sqrt y))))
  let invD1 := fun y : ℝ => -(1 / (y * y)); let invD2 := fun y : ℝ => 2 / (y * (y * y))
  let r0 := j2rChain Real.sqrt sqD sqD2 o0; let r1 := j2rChain Real.sqrt sqD sqD2 o1; let r2 := j2rChain Real.sqrt sqD sqD2 o2
  let s0 := j2rMul a0 a1; let s1 := j2rMul a0 a2; let s2 := j2rMul a1 a2
  let d0 := j2rSub (j2rConst sevenCut) s0; let d1 := j2rSub (j2rConst sevenCut) s1; let d2 := j2rSub (j2rConst sevenCut) s2
  let p0 := j2rMul r0 r1; let p1 := j2rMul r0 r2; let p2 := j2rMul r1 r2
  let c0 := j2rMul d0 (j2rChain (fun y => 1 / y) invD1 invD2 p0)
  let c1 := j2rMul d1 (j2rChain (fun y => 1 / y) invD1 invD2 p1)
  let c2 := j2rMul d2 (j2rChain (fun y => 1 / y) invD1 invD2 p2)
  let e0 := j2rSc 4 (j2rMul (j2rChain p11Real p11D1 p11D2 s0) (j2rChain cosh5Real cosh5D1 cosh5D2 d0))
  let e1 := j2rSc 4 (j2rMul (j2rChain p11Real p11D1 p11D2 s1) (j2rChain cosh5Real cosh5D1 cosh5D2 d1))
  let e2 := j2rSc 4 (j2rMul (j2rChain p11Real p11D1 p11D2 s2) (j2rChain cosh5Real cosh5D1 cosh5D2 d2))
  let E := j2rAdd baseJ2R (j2rAdd e0 (j2rAdd e1 e2))
  let detj := j2rAdd (j2rAdd (j2rMul c0 c0) (j2rMul c1 c1)) (j2rAdd (j2rMul c2 c2) (j2rSc 2 (j2rMul c0 (j2rMul c1 c2))))
  j2rSub E (j2rSc W (j2rSub detj (j2rConst 1)))

def checkDetGuards (b : Box3) : Bool :=
  let o0 := ivSub (ivC S_val) (ivSq b.a0); let o1 := ivSub (ivC S_val) (ivSq b.a1); let o2 := ivSub (ivC S_val) (ivSq b.a2)
  let r0 := ivSqrt o0; let r1 := ivSqrt o1; let r2 := ivSqrt o2
  let p0 := ivMul r0 r1; let p1 := ivMul r0 r2; let p2 := ivMul r1 r2
  validSqrt o0 && validSqrt o1 && validSqrt o2 && validInv p0 && validInv p1 && validInv p2

def detClo (cj ck : IV) : IV :=
  ivMax0 (ivSub (ivMul (ivSqrt (ivMax0 (ivSub (ivC S_val) (ivSq cj)))) (ivSqrt (ivMax0 (ivSub (ivC S_val) (ivSq ck))))) (ivMul cj ck))

def detRho (ce cloJ cloK : IV) : IV :=
  if 0 < ce.l then ivAdd (ivC S_val) (ivDivPos (ivMul cloJ cloK) ce) else ivC S_val

def detEdgeW (s d p rho : IV) : IV :=
  let x := ivSq ⟨fdivLo d.l 2, fdivHi d.h 2⟩
  let fac := ivAdd (ivC S_val) (ivAdd (ivDivPos x (ivC (6 * S_val))) (ivDivPos (ivSq x) (ivC (100 * S_val))))
  let ep := (j1P11 s).v
  let eh : IV := ⟨fdivLo (ep.l - 40) 2, fdivHi (ep.h + 40) 2⟩
  ivDivPos (ivMul eh (ivMul (ivSq p) fac)) rho

lemma inIV_detClo {cj ck : IV} {C1 C2 : ℝ}
    (hc1_nn : 0 ≤ C1) (hc2_nn : 0 ≤ C2) (hc1_le : C1 ≤ 1) (hc2_le : C2 ≤ 1)
    (hc1 : InIV cj C1) (hc2 : InIV ck C2) :
    InIV (detClo cj ck) (max 0 (Real.sqrt (1 - C1 ^ 2) * Real.sqrt (1 - C2 ^ 2) - C1 * C2)) := by
  have hnn1 : 0 ≤ 1 - C1 * C1 := by nlinarith
  have hnn2 : 0 ≤ 1 - C2 * C2 := by nlinarith
  have hs1 := inIV_sqrt (inIV_max0 (inIV_sub inIV_S (inIV_sq hc1))) (le_max_left _ _)
  have hs2 := inIV_sqrt (inIV_max0 (inIV_sub inIV_S (inIV_sq hc2))) (le_max_left _ _)
  rw [max_eq_right hnn1] at hs1; rw [max_eq_right hnn2] at hs2
  have hsq1 : Real.sqrt (1 - C1 * C1) = Real.sqrt (1 - C1 ^ 2) := by rw [sq]
  have hsq2 : Real.sqrt (1 - C2 * C2) = Real.sqrt (1 - C2 ^ 2) := by rw [sq]
  rw [hsq1] at hs1; rw [hsq2] at hs2
  exact inIV_max0 (inIV_sub (inIV_mul hs1 hs2) (inIV_mul hc1 hc2))

lemma inIV_detEdgeW {s d p rho : IV} {sr dr pr rhor : ℝ}
    (hs_iv : InIV s sr) (hs_abs : |sr| ≤ 1)
    (hd_iv : InIV d dr) (hp_iv : InIV p pr) (hrho_iv : InIV rho rhor) (hrho : 0 < rho.l) :
    InIV (detEdgeW s d p rho)
      (Real.exp (sr / 2) * pr ^ 2 * (1 + (dr / 2) ^ 2 / 6 + (dr / 2) ^ 4 / 100) / rhor) := by
  have hd2 := inIV_sq (inIV_half hd_iv)
  have hc6 := inIV_divConst (by decide : (0 : ℤ) < 6) hd2
  have hc100 := inIV_divConst (by decide : (0 : ℤ) < 100) (inIV_sq hd2)
  have hfac := inIV_add inIV_S (inIV_add hc6 hc100)
  have hp11 := (inJ1D_p11 hs_iv).1
  have hpb := abs_sub_le_iff.1 (p11_bound hs_abs)
  have h2Z : (0 : ℤ) < 2 := by decide
  have heh : InIV ⟨fdivLo ((j1P11 s).v.l - 40) 2, fdivHi ((j1P11 s).v.h + 40) 2⟩ (Real.exp (sr / 2)) := by
    have fl := fdivLo_le (a := (j1P11 s).v.l - 40) h2Z
    have fh := le_fdivHi (a := (j1P11 s).v.h + 40) h2Z
    push_cast at fl fh
    unfold softSeven at hpb
    have hpb1 : (S_val : ℝ) * (2 * Real.exp (sr / 2) - p11Real sr) ≤ 40 := by
      have hm := mul_le_mul_of_nonneg_left hpb.1 S_posR.le
      have heq : (S_val : ℝ) * (40 / S_val) = 40 := by field_simp [S_posR.ne']
      linarith
    have hpb2 : (S_val : ℝ) * (p11Real sr - 2 * Real.exp (sr / 2)) ≤ 40 := by
      have hm := mul_le_mul_of_nonneg_left hpb.2 S_posR.le
      have heq : (S_val : ℝ) * (40 / S_val) = 40 := by field_simp [S_posR.ne']
      linarith
    refine ⟨?_, ?_⟩ <;> dsimp only <;> linarith [hp11.1, hp11.2, hpb1, hpb2, fl, fh]
  have hres := inIV_divPos (inIV_mul heh (inIV_mul (inIV_sq hp_iv) hfac)) hrho_iv hrho
  have heq : Real.exp (sr / 2) * pr ^ 2 * (1 + (dr / 2) ^ 2 / 6 + (dr / 2) ^ 4 / 100) / rhor =
      Real.exp (sr / 2) * (pr * pr * (1 + (dr / 2 * (dr / 2) / ↑(6 : ℤ) + dr / 2 * (dr / 2) * (dr / 2 * (dr / 2)) / ↑(100 : ℤ)))) / rhor := by
    norm_num; ring
  rw [heq]; exact hres

private lemma detRho_bound {ce cloJ cloK : IV} {c clo1 clo2 : ℝ}
    (hc : InIV ce c) (hc_nn : 0 ≤ c) (h1 : InIV cloJ clo1) (h2 : InIV cloK clo2)
    (hcl1 : 0 ≤ clo1) (hcl2 : 0 ≤ clo2) :
    InIV (detRho ce cloJ cloK) (if 0 < ce.l then 1 + (if c = 0 then 0 else clo1 * clo2 / c) else 1) ∧
    (if 0 < ce.l then 1 + (if c = 0 then 0 else clo1 * clo2 / c) else 1) ≤ 1 + (if c = 0 then 0 else clo1 * clo2 / c) ∧
    1 ≤ (if 0 < ce.l then 1 + (if c = 0 then 0 else clo1 * clo2 / c) else 1) := by
  unfold detRho
  by_cases hpos : 0 < ce.l
  · have hcp : 0 < c := by
      have : (0 : ℝ) < ce.l := by exact_mod_cast hpos
      exact pos_of_mul_pos_right (lt_of_lt_of_le this hc.1) S_posR.le
    simp only [hpos, ↓reduceIte, hcp.ne']
    have hdiv : 0 ≤ clo1 * clo2 / c := div_nonneg (mul_nonneg hcl1 hcl2) hc_nn
    exact ⟨inIV_add inIV_S (inIV_divPos (inIV_mul h1 h2) hc hpos), le_rfl, by linarith⟩
  · simp only [hpos, ↓reduceIte]
    refine ⟨inIV_S, ?_, le_rfl⟩
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte]; norm_num
    · simp only [hc0, ↓reduceIte]; have := div_nonneg (mul_nonneg hcl1 hcl2) hc_nn; linarith

def computeDetW (b : Box3) : ℤ × Bool :=
  let o0 := ivSub (ivC S_val) (ivSq b.a0); let o1 := ivSub (ivC S_val) (ivSq b.a1); let o2 := ivSub (ivC S_val) (ivSq b.a2)
  let r0 := ivSqrt o0; let r1 := ivSqrt o1; let r2 := ivSqrt o2
  let s0 := ivMul b.a0 b.a1; let s1 := ivMul b.a0 b.a2; let s2 := ivMul b.a1 b.a2
  let p0 := ivMul r0 r1; let p1 := ivMul r0 r2; let p2 := ivMul r1 r2
  let d0 := ivSub Q_iv s0; let d1 := ivSub Q_iv s1; let d2 := ivSub Q_iv s2
  let c0 := ivDivPos d0 p0; let c1 := ivDivPos d1 p1; let c2 := ivDivPos d2 p2
  let clo0 := detClo c1 c2; let clo1 := detClo c2 c0; let clo2 := detClo c0 c1
  let rho0 := detRho c0 clo1 clo2; let rho1 := detRho c1 clo0 clo2; let rho2 := detRho c2 clo0 clo1
  let w0 := detEdgeW s0 d0 p0 rho0; let w1 := detEdgeW s1 d1 p1 rho1; let w2 := detEdgeW s2 d2 p2 rho2
  let W := max 0 (max w0.h (max w1.h w2.h))
  let ok := 0 < o0.l && 0 < o1.l && 0 < o2.l &&
    0 < p0.l && 0 < p1.l && 0 < p2.l &&
    0 ≤ d0.l && d0.h ≤ S_val && 0 ≤ d1.l && d1.h ≤ S_val && 0 ≤ d2.l && d2.h ≤ S_val &&
    c0.h ≤ S_val && c1.h ≤ S_val && c2.h ≤ S_val &&
    0 ≤ c0.l && 0 ≤ c1.l && 0 ≤ c2.l &&
    (-S_val) ≤ s0.l && s0.h ≤ S_val && (-S_val) ≤ s1.l && s1.h ≤ S_val && (-S_val) ≤ s2.l && s2.h ≤ S_val &&
    0 < rho0.l && 0 < rho1.l && 0 < rho2.l
  (W, ok)

def checkDet (b : Box3) (lam0 lam1 : ℤ) : Bool :=
  let m := midBox b
  let (W, ok) := computeDetW b
  ok && checkDetGuards b && checkDetGuards m &&
  evalTaylorCheck b lam0 lam1 (buildDetJ2 m W) (buildDetJ2 b W)

private lemma hasDerivAt_inv_sq {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z : ℝ => 1 / z) (-(1 / (y * y))) y ∧
    HasDerivAt (fun z : ℝ => -(1 / (z * z))) (2 / (y * (y * y))) y := by
  have hne : y ≠ 0 := hy.ne'
  refine ⟨?_, ?_⟩
  · have hf : (fun z : ℝ => 1 / z) = (fun z : ℝ => (id z)⁻¹) := by ext z; simp [one_div]
    rw [hf]
    exact ((hasDerivAt_id y).inv hne).congr_deriv (by dsimp; rw [sq, neg_div])
  · have hd2 : HasDerivAt (fun z : ℝ => z * z) (2 * y) y :=
      ((hasDerivAt_id y).mul (hasDerivAt_id y)).congr_deriv (by dsimp; ring)
    have hf : (fun z : ℝ => -(1 / (z * z))) = (fun z : ℝ => -(z * z)⁻¹) := by ext z; simp [one_div]
    rw [hf]
    exact (hd2.inv (mul_ne_zero hne hne)).neg.congr_deriv (by field_simp [hne])

private lemma hasDerivAt_sqrt_pair {y : ℝ} (hy : 0 < y) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y ∧
    HasDerivAt (fun z : ℝ => 1 / (2 * Real.sqrt z)) (-(1 / (4 * (Real.sqrt y * (Real.sqrt y * Real.sqrt y))))) y := by
  have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have hf0 : Real.sqrt = fun z : ℝ => (id z) ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := by
    rw [hf0]
    exact ((hasDerivAt_id y).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hy.ne')).congr_deriv (by
      dsimp; rw [Real.rpow_sub hy, Real.rpow_one, ← Real.sqrt_eq_rpow]
      field_simp [hs, hy.ne']; linarith [Real.mul_self_sqrt hy.le])
  refine ⟨h1, ?_⟩
  have hd : HasDerivAt (fun z : ℝ => 2 * Real.sqrt z) (2 * (1 / (2 * Real.sqrt y))) y := h1.const_mul 2
  have hf : (fun z : ℝ => 1 / (2 * Real.sqrt z)) = (fun z : ℝ => (2 * Real.sqrt z)⁻¹) := by ext z; simp [one_div]
  rw [hf]
  exact (hd.inv (mul_ne_zero (by norm_num) hs)).congr_deriv (by field_simp [hs]; ring)

private lemma hasJ2_sqrt {S : Set (Fin 3 → ℝ)} {U : J2R} (hu : HasJ2On S U) (hpos : ∀ x ∈ S, 0 < U.v x) :
    HasJ2On S (j2rChain Real.sqrt (fun y : ℝ => 1 / (2 * Real.sqrt y))
      (fun y : ℝ => -(1 / (4 * (Real.sqrt y * (Real.sqrt y * Real.sqrt y))))) U) :=
  hasJ2_chain (fun x hx => hasDerivAt_sqrt_pair (hpos x hx)) hu

private lemma hasJ2_inv {S : Set (Fin 3 → ℝ)} {U : J2R} (hu : HasJ2On S U) (hpos : ∀ x ∈ S, 0 < U.v x) :
    HasJ2On S (j2rChain (fun y => 1 / y) (fun y : ℝ => -(1 / (y * y)))
      (fun y : ℝ => 2 / (y * (y * y))) U) :=
  hasJ2_chain (fun x hx => hasDerivAt_inv_sq (hpos x hx)) hu

private lemma hasJ2_detJ2R {b : Box3} (W : ℝ) (hg : checkDetGuards b = true) :
    HasJ2On (BoxSet b) (detJ2R W) := by
  unfold checkDetGuards at hg
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hip0⟩, hip1⟩, hip2⟩
  have hpos_o : ∀ x ∈ BoxSet b, 0 < 1 - x 0 * x 0 ∧ 0 < 1 - x 1 * x 1 ∧ 0 < 1 - x 2 * x 2 := by
    intro x hx
    have s_gt : ∀ {a : IV} {u : ℝ}, InIV a u → validSqrt (ivSub (ivC S_val) (ivSq a)) = true → 0 < 1 - u * u := by
      intro a u hu hvs; unfold validSqrt at hvs; simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
      have hsub := inIV_sub inIV_S (inIV_sq hu)
      have : (0 : ℝ) < (ivSub (ivC S_val) (ivSq a)).l := by exact_mod_cast hvs.1.1
      nlinarith [hsub.1, S_posR]
    exact ⟨s_gt hx.1 hv0, s_gt hx.2.1 hv1, s_gt hx.2.2 hv2⟩
  have ha0 := hasJ2_var (BoxSet b) 0; have ha1 := hasJ2_var (BoxSet b) 1; have ha2 := hasJ2_var (BoxSet b) 2
  have ho0 := hasJ2_sub (hasJ2_const _ 1) (hasJ2_mul ha0 ha0)
  have ho1 := hasJ2_sub (hasJ2_const _ 1) (hasJ2_mul ha1 ha1)
  have ho2 := hasJ2_sub (hasJ2_const _ 1) (hasJ2_mul ha2 ha2)
  have hr0 := hasJ2_sqrt ho0 fun x hx => (hpos_o x hx).1
  have hr1 := hasJ2_sqrt ho1 fun x hx => (hpos_o x hx).2.1
  have hr2 := hasJ2_sqrt ho2 fun x hx => (hpos_o x hx).2.2
  have hs0 := hasJ2_mul ha0 ha1; have hs1 := hasJ2_mul ha0 ha2; have hs2 := hasJ2_mul ha1 ha2
  have hd0 := hasJ2_sub (hasJ2_const _ sevenCut) hs0
  have hd1 := hasJ2_sub (hasJ2_const _ sevenCut) hs1
  have hd2 := hasJ2_sub (hasJ2_const _ sevenCut) hs2
  have hp0 := hasJ2_mul hr0 hr1; have hp1 := hasJ2_mul hr0 hr2; have hp2 := hasJ2_mul hr1 hr2
  have hpos_p : ∀ x ∈ BoxSet b, 0 < Real.sqrt (1 - x 0 * x 0) * Real.sqrt (1 - x 1 * x 1) ∧
      0 < Real.sqrt (1 - x 0 * x 0) * Real.sqrt (1 - x 2 * x 2) ∧
      0 < Real.sqrt (1 - x 1 * x 1) * Real.sqrt (1 - x 2 * x 2) := fun x hx =>
    ⟨mul_pos (Real.sqrt_pos.2 (hpos_o x hx).1) (Real.sqrt_pos.2 (hpos_o x hx).2.1),
     mul_pos (Real.sqrt_pos.2 (hpos_o x hx).1) (Real.sqrt_pos.2 (hpos_o x hx).2.2),
     mul_pos (Real.sqrt_pos.2 (hpos_o x hx).2.1) (Real.sqrt_pos.2 (hpos_o x hx).2.2)⟩
  have hi0 := hasJ2_inv hp0 fun x hx => (hpos_p x hx).1
  have hi1 := hasJ2_inv hp1 fun x hx => (hpos_p x hx).2.1
  have hi2 := hasJ2_inv hp2 fun x hx => (hpos_p x hx).2.2
  have hc0 := hasJ2_mul hd0 hi0; have hc1 := hasJ2_mul hd1 hi1; have hc2 := hasJ2_mul hd2 hi2
  have hpp : ∀ {U : J2R}, HasJ2On (BoxSet b) U → HasJ2On (BoxSet b) (j2rChain p11Real p11D1 p11D2 U) :=
    fun hU => hasJ2_chain (fun _ _ => ⟨hasDerivAt_p11Real _, hasDerivAt_p11D1 _⟩) hU
  have hcc : ∀ {U : J2R}, HasJ2On (BoxSet b) U → HasJ2On (BoxSet b) (j2rChain cosh5Real cosh5D1 cosh5D2 U) :=
    fun hU => hasJ2_chain (fun _ _ => ⟨hasDerivAt_cosh5Real _, hasDerivAt_cosh5D1 _⟩) hU
  have he0 := hasJ2_sc 4 (hasJ2_mul (hpp hs0) (hcc hd0))
  have he1 := hasJ2_sc 4 (hasJ2_mul (hpp hs1) (hcc hd1))
  have he2 := hasJ2_sc 4 (hasJ2_mul (hpp hs2) (hcc hd2))
  have hE := hasJ2_add (hasJ2_base _) (hasJ2_add he0 (hasJ2_add he1 he2))
  have hdet := hasJ2_add (hasJ2_add (hasJ2_mul hc0 hc0) (hasJ2_mul hc1 hc1))
    (hasJ2_add (hasJ2_mul hc2 hc2) (hasJ2_sc 2 (hasJ2_mul hc0 (hasJ2_mul hc1 hc2))))
  exact hasJ2_sub hE (hasJ2_sc W (hasJ2_sub hdet (hasJ2_const _ 1)))

private lemma inJ2_sqrt {u : J2} {U : J2R} {x : Fin 3 → ℝ} (hu : InJ2 u U x) (hv : validSqrt u.v = true) :
    InJ2 (j2Chain (j1Sqrt u.v) u) (j2rChain Real.sqrt (fun y : ℝ => 1 / (2 * Real.sqrt y))
      (fun y : ℝ => -(1 / (4 * (Real.sqrt y * (Real.sqrt y * Real.sqrt y))))) U) x :=
  inJ2_chain (inJ1D_sqrt hu.1 hv) hu

private lemma inJ2_inv {u : J2} {U : J2R} {x : Fin 3 → ℝ} (hu : InJ2 u U x) (hv : validInv u.v = true) :
    InJ2 (j2Chain (j1Inv u.v) u) (j2rChain (fun y => 1 / y) (fun y : ℝ => -(1 / (y * y)))
      (fun y : ℝ => 2 / (y * (y * y))) U) x :=
  inJ2_chain (inJ1D_inv hu.1 hv) hu

private lemma inJ2_detJ2 {b : Box3} {W : ℤ} (hg : checkDetGuards b = true)
    {x : Fin 3 → ℝ} (hx : InBox b x) : InJ2 (buildDetJ2 b W) (detJ2R (W / S_val)) x := by
  unfold checkDetGuards at hg; simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hip0⟩, hip1⟩, hip2⟩
  have hW : InIV (ivC W) ((W : ℝ) / S_val) := inIV_c W _ (by field_simp [S_posR.ne'])
  have ha0 := inJ2_var0 hx.1; have ha1 := inJ2_var1 hx.2.1; have ha2 := inJ2_var2 hx.2.2
  have ho0 := inJ2_sub (inJ2_const inIV_S x) (inJ2_sq ha0)
  have ho1 := inJ2_sub (inJ2_const inIV_S x) (inJ2_sq ha1)
  have ho2 := inJ2_sub (inJ2_const inIV_S x) (inJ2_sq ha2)
  have hr0 := inJ2_sqrt ho0 hv0
  have hr1 := inJ2_sqrt ho1 hv1
  have hr2 := inJ2_sqrt ho2 hv2
  have hs0 := inJ2_mul ha0 ha1; have hs1 := inJ2_mul ha0 ha2; have hs2 := inJ2_mul ha1 ha2
  have hd0 := inJ2_sub (inJ2_const inIV_Q x) hs0
  have hd1 := inJ2_sub (inJ2_const inIV_Q x) hs1
  have hd2 := inJ2_sub (inJ2_const inIV_Q x) hs2
  have hp0 := inJ2_mul hr0 hr1; have hp1 := inJ2_mul hr0 hr2; have hp2 := inJ2_mul hr1 hr2
  have hc0 := inJ2_mul hd0 (inJ2_inv hp0 hip0)
  have hc1 := inJ2_mul hd1 (inJ2_inv hp1 hip1)
  have hc2 := inJ2_mul hd2 (inJ2_inv hp2 hip2)
  have h4 : InIV (ivC (4 * S_val)) 4 := inIV_c _ _ (by push_cast; ring)
  have h2 : InIV (ivC (2 * S_val)) 2 := inIV_c _ _ (by push_cast; ring)
  have he0 := inJ2_sc h4 (inJ2_mul (inJ2_chain (inJ1D_p11 hs0.1) hs0) (inJ2_chain (inJ1D_cosh5 hd0.1) hd0))
  have he1 := inJ2_sc h4 (inJ2_mul (inJ2_chain (inJ1D_p11 hs1.1) hs1) (inJ2_chain (inJ1D_cosh5 hd1.1) hd1))
  have he2 := inJ2_sc h4 (inJ2_mul (inJ2_chain (inJ1D_p11 hs2.1) hs2) (inJ2_chain (inJ1D_cosh5 hd2.1) hd2))
  have hE := inJ2_add (inJ2_base hx) (inJ2_add he0 (inJ2_add he1 he2))
  have hdet := inJ2_add (inJ2_add (inJ2_sq hc0) (inJ2_sq hc1))
    (inJ2_add (inJ2_sq hc2) (inJ2_sc h2 (inJ2_mul hc0 (inJ2_mul hc1 hc2))))
  exact inJ2_sub hE (inJ2_sc hW (inJ2_sub hdet (inJ2_const inIV_S x)))

private lemma sq_sub_sq_nonneg {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : 0 ≤ y ^ 2 - x ^ 2 := by
  have h1 : y ^ 2 - x ^ 2 = (y - x) * (y + x) := by ring
  rw [h1]; exact mul_nonneg (by linarith) (by linarith)

private lemma detJ2R_v_eq (W : ℝ) (a : Fin 3 → ℝ) :
    let R0 := Real.sqrt (1 - (a 0) ^ 2); let R1 := Real.sqrt (1 - (a 1) ^ 2); let R2 := Real.sqrt (1 - (a 2) ^ 2)
    let sr0 := a 0 * a 1; let sr1 := a 0 * a 2; let sr2 := a 1 * a 2
    let dr0 := sevenCut - sr0; let dr1 := sevenCut - sr1; let dr2 := sevenCut - sr2
    let C0 := dr0 / (R0 * R1); let C1 := dr1 / (R0 * R2); let C2 := dr2 / (R1 * R2)
    (detJ2R W).v a - (ERR_V : ℝ) / S_val =
      ((∑ i : Fin 3, (2 * p11Real (a i) + p11Real (2 * (a i) ^ 2 - 1))) - (360 : ℝ) / S_val) +
      (4 * p11Real sr0 * cosh5Real dr0 - (576 : ℝ) / S_val) +
      (4 * p11Real sr1 * cosh5Real dr1 - (576 : ℝ) / S_val) +
      (4 * p11Real sr2 * cosh5Real dr2 - (576 : ℝ) / S_val) -
      W * (C0 ^ 2 + C1 ^ 2 + C2 ^ 2 + 2 * C0 * C1 * C2 - 1) := by
  dsimp only; unfold detJ2R baseJ2R j2rAdd j2rSub j2rSc j2rMul j2rConst j2rVar j2rChain
  simp only [Fin.sum_univ_three, one_div, ERR_V]
  norm_num; ring

private lemma det_edge_cosh_diff {sr P dr C g dg rr wval : ℝ}
    (hexp : 0 ≤ Real.exp (sr / 2)) (hP : 0 < P) (hPC : P * C = dr) (hPg : P * |g| = dg)
    (hrr : 0 < rr)
    (hcd : Real.cosh (P / 2 * C) - Real.cosh (P / 2 * |g|) ≤ (P / 2) ^ 2 / 2 * (1 + (P / 2 * C) ^ 2 / 6 + (P / 2 * C) ^ 4 / 100) * (C ^ 2 - |g| ^ 2))
    (hwe : Real.exp (sr / 2) * P ^ 2 * (1 + (dr / 2) ^ 2 / 6 + (dr / 2) ^ 4 / 100) / rr ≤ wval)
    (hdiff_nn : 0 ≤ C ^ 2 - |g| ^ 2) :
    4 * softSeven sr * Real.cosh (dr / 2) - 4 * softSeven sr * Real.cosh (dg / 2) ≤ wval * (rr * (C ^ 2 - |g| ^ 2)) := by
  have hsoft : 4 * softSeven sr = 8 * Real.exp (sr / 2) := by unfold softSeven; ring
  rw [hsoft]
  have hd1 : P / 2 * C = dr / 2 := by linarith
  have hd2 : P / 2 * |g| = dg / 2 := by linarith
  rw [hd1, hd2] at hcd
  have hmul := mul_le_mul_of_nonneg_left hcd (by linarith : 0 ≤ 8 * Real.exp (sr / 2))
  have hcalc : 8 * Real.exp (sr / 2) * ((P / 2) ^ 2 / 2 * (1 + (dr / 2) ^ 2 / 6 + (dr / 2) ^ 4 / 100) * (C ^ 2 - |g| ^ 2)) =
      (Real.exp (sr / 2) * P ^ 2 * (1 + (dr / 2) ^ 2 / 6 + (dr / 2) ^ 4 / 100) / rr) * (rr * (C ^ 2 - |g| ^ 2)) := by
    field_simp [hrr.ne']; ring
  rw [hcalc] at hmul
  have hnn2 : 0 ≤ rr * (C ^ 2 - |g| ^ 2) := mul_nonneg hrr.le hdiff_nn
  linarith [mul_le_mul_of_nonneg_right hwe hnn2]

private lemma checkDet_combine_energy {a d : Fin 3 → ℝ}
    {W sr0 sr1 sr2 dr0 dr1 dr2 t0 t1 t2 td sumE errV S : ℝ}
    (hs0 : sr0 = a 0 * a 1) (hs1 : sr1 = a 0 * a 2) (hs2 : sr2 = a 1 * a 2)
    (hsum : sumE - errV / S =
      ((∑ i : Fin 3, (2 * p11Real (a i) + p11Real (2 * (a i) ^ 2 - 1))) - (360 : ℝ) / S) +
      (4 * p11Real sr0 * cosh5Real dr0 - (576 : ℝ) / S) +
      (4 * p11Real sr1 * cosh5Real dr1 - (576 : ℝ) / S) +
      (4 * p11Real sr2 * cosh5Real dr2 - (576 : ℝ) / S) - W * td)
    (hv_low : ∑ i : Fin 3, (2 * p11Real (a i) + p11Real (2 * (a i) ^ 2 - 1)) - (360 : ℝ) / S ≤
      ∑ i : Fin 3, (2 * softSeven (a i) + softSeven (2 * (a i) ^ 2 - 1)))
    (he0_low : 4 * p11Real sr0 * cosh5Real dr0 - (576 : ℝ) / S ≤ 4 * softSeven sr0 * Real.cosh (dr0 / 2))
    (he1_low : 4 * p11Real sr1 * cosh5Real dr1 - (576 : ℝ) / S ≤ 4 * softSeven sr1 * Real.cosh (dr1 / 2))
    (he2_low : 4 * p11Real sr2 * cosh5Real dr2 - (576 : ℝ) / S ≤ 4 * softSeven sr2 * Real.cosh (dr2 / 2))
    (hdiff0 : 4 * softSeven sr0 * Real.cosh (dr0 / 2) - 4 * softSeven sr0 * Real.cosh (d 0 / 2) ≤ W * t0)
    (hdiff1 : 4 * softSeven sr1 * Real.cosh (dr1 / 2) - 4 * softSeven sr1 * Real.cosh (d 1 / 2) ≤ W * t1)
    (hdiff2 : 4 * softSeven sr2 * Real.cosh (dr2 / 2) - 4 * softSeven sr2 * Real.cosh (d 2 / 2) ≤ W * t2)
    (hplan : t0 + t1 + t2 ≤ td) (hW : 0 ≤ W) :
    sumE - errV / S ≤ trueEnergy a d := by
  have htrue_exp : trueEnergy a d =
      (∑ i : Fin 3, (2 * softSeven (a i) + softSeven (2 * (a i) ^ 2 - 1))) +
      4 * softSeven sr0 * Real.cosh (d 0 / 2) + 4 * softSeven sr1 * Real.cosh (d 1 / 2) + 4 * softSeven sr2 * Real.cosh (d 2 / 2) := by
    unfold trueEnergy; simp [Fin.sum_univ_three, i1, i2, hs0, hs1, hs2]; ring
  have hW_tot : W * (t0 + t1 + t2) ≤ W * td := mul_le_mul_of_nonneg_left hplan hW
  have hlin : W * t0 + W * t1 + W * t2 = W * (t0 + t1 + t2) := by ring
  linarith only [hsum, htrue_exp, hv_low, he0_low, he1_low, he2_low, hdiff0, hdiff1, hdiff2, hW_tot, hlin]

private lemma checkDet_hdet_le {b : Box3} {W : ℤ} {a d g : Fin 3 → ℝ}
    (ha : InBox b a) (hf : Feasible a d g) (hok : (computeDetW b).2 = true) (hW : W = (computeDetW b).1) :
    (detJ2R ((W : ℝ) / S_val)).v a - (ERR_V : ℝ) / S_val ≤ trueEnergy a d := by
  have hs := S_posR; subst hW
  unfold computeDetW at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ho0, ho1⟩, ho2⟩, hp0⟩, hp1⟩, hp2⟩, hd0l⟩, hd0h⟩, hd1l⟩, hd1h⟩, hd2l⟩, hd2h⟩, hc0h⟩, hc1h⟩, hc2h⟩, hc0l⟩, hc1l⟩, hc2l⟩, hs0l⟩, hs0h⟩, hs1l⟩, hs1h⟩, hs2l⟩, hs2h⟩, hr0⟩, hr1⟩, hr2⟩
  set o0 := ivSub (ivC S_val) (ivSq b.a0); set o1 := ivSub (ivC S_val) (ivSq b.a1); set o2 := ivSub (ivC S_val) (ivSq b.a2)
  set r0 := ivSqrt o0; set r1 := ivSqrt o1; set r2 := ivSqrt o2
  set s0 := ivMul b.a0 b.a1; set s1 := ivMul b.a0 b.a2; set s2 := ivMul b.a1 b.a2
  set p0 := ivMul r0 r1; set p1 := ivMul r0 r2; set p2 := ivMul r1 r2
  set d0 := ivSub Q_iv s0; set d1 := ivSub Q_iv s1; set d2 := ivSub Q_iv s2
  set c0 := ivDivPos d0 p0; set c1 := ivDivPos d1 p1; set c2 := ivDivPos d2 p2
  set clo0 := detClo c1 c2; set clo1 := detClo c2 c0; set clo2 := detClo c0 c1
  set rho0 := detRho c0 clo1 clo2; set rho1 := detRho c1 clo0 clo2; set rho2 := detRho c2 clo0 clo1
  set w0 := detEdgeW s0 d0 p0 rho0; set w1 := detEdgeW s1 d1 p1 rho1; set w2 := detEdgeW s2 d2 p2 rho2
  have hao := feasible_abs_bounds hf
  have hR0 := Real.sqrt_pos.2 (feasible_abs_a_lt_1 hf 0).2
  have hR1 := Real.sqrt_pos.2 (feasible_abs_a_lt_1 hf 1).2
  have hR2 := Real.sqrt_pos.2 (feasible_abs_a_lt_1 hf 2).2
  set R0 := Real.sqrt (1 - (a 0) ^ 2); set R1 := Real.sqrt (1 - (a 1) ^ 2); set R2 := Real.sqrt (1 - (a 2) ^ 2)
  set sr0 := a 0 * a 1; set sr1 := a 0 * a 2; set sr2 := a 1 * a 2
  set dr0 := sevenCut - sr0; set dr1 := sevenCut - sr1; set dr2 := sevenCut - sr2
  set C0 := dr0 / (R0 * R1); set C1 := dr1 / (R0 * R2); set C2 := dr2 / (R1 * R2)
  have hiv_r0 := inIV_sqrt (by simpa [sq] using inIV_sub inIV_S (inIV_sq ha.1)) (feasible_abs_a_lt_1 hf 0).2.le
  have hiv_r1 := inIV_sqrt (by simpa [sq] using inIV_sub inIV_S (inIV_sq ha.2.1)) (feasible_abs_a_lt_1 hf 1).2.le
  have hiv_r2 := inIV_sqrt (by simpa [sq] using inIV_sub inIV_S (inIV_sq ha.2.2)) (feasible_abs_a_lt_1 hf 2).2.le
  have hiv_s0 := inIV_mul ha.1 ha.2.1; have hiv_s1 := inIV_mul ha.1 ha.2.2; have hiv_s2 := inIV_mul ha.2.1 ha.2.2
  have hiv_p0 := inIV_mul hiv_r0 hiv_r1; have hiv_p1 := inIV_mul hiv_r0 hiv_r2; have hiv_p2 := inIV_mul hiv_r1 hiv_r2
  have hiv_d0 := inIV_sub inIV_Q hiv_s0; have hiv_d1 := inIV_sub inIV_Q hiv_s1; have hiv_d2 := inIV_sub inIV_Q hiv_s2
  have hiv_c0 := inIV_divPos hiv_d0 hiv_p0 hp0; have hiv_c1 := inIV_divPos hiv_d1 hiv_p1 hp1; have hiv_c2 := inIV_divPos hiv_d2 hiv_p2 hp2
  have hC_bnd : (|g 0| ≤ C0 ∧ C0 ≤ 1) ∧ (|g 1| ≤ C1 ∧ C1 ≤ 1) ∧ (|g 2| ≤ C2 ∧ C2 ≤ 1) := by
    have aux : ∀ {e : Fin 3} {c_iv : IV} {P dr : ℝ}, 0 < P → |g e| * P = d e → a (i1 e) * a (i2 e) + d e ≤ sevenCut →
        dr = sevenCut - a (i1 e) * a (i2 e) → InIV c_iv (dr / P) → c_iv.h ≤ S_val → |g e| ≤ dr / P ∧ dr / P ≤ 1 := by
      intro e c_iv P dr hP hg_e hcap hdr hciv hch
      refine ⟨(le_div_iff₀ hP).2 (by linarith), ?_⟩
      have hmul : (S_val : ℝ) * (dr / P) ≤ (S_val : ℝ) * 1 := by
        rw [mul_one]; exact le_trans hciv.2 (by exact_mod_cast hch)
      exact le_of_mul_le_mul_left hmul hs
    exact ⟨aux (mul_pos hR0 hR1) (by simpa [i1, i2] using hf.g_abs 0) (by simpa [i1, i2] using hf.capD 0) rfl hiv_c0 hc0h,
      aux (mul_pos hR0 hR2) (by simpa [i1, i2] using hf.g_abs 1) (by simpa [i1, i2] using hf.capD 1) rfl hiv_c1 hc1h,
      aux (mul_pos hR1 hR2) (by simpa [i1, i2] using hf.g_abs 2) (by simpa [i1, i2] using hf.capD 2) rfl hiv_c2 hc2h⟩
  have hclo0_iv := inIV_detClo (le_trans (abs_nonneg _) hC_bnd.2.1.1) (le_trans (abs_nonneg _) hC_bnd.2.2.1) hC_bnd.2.1.2 hC_bnd.2.2.2 hiv_c1 hiv_c2
  have hclo1_iv := inIV_detClo (le_trans (abs_nonneg _) hC_bnd.2.2.1) (le_trans (abs_nonneg _) hC_bnd.1.1) hC_bnd.2.2.2 hC_bnd.1.2 hiv_c2 hiv_c0
  have hclo2_iv := inIV_detClo (le_trans (abs_nonneg _) hC_bnd.1.1) (le_trans (abs_nonneg _) hC_bnd.2.1.1) hC_bnd.1.2 hC_bnd.2.1.2 hiv_c0 hiv_c1
  have hdl0 : max 0 (Real.sqrt (1 - C1 ^ 2) * Real.sqrt (1 - C2 ^ 2) - C1 * C2) ≤ |g 0| :=
    max_le (abs_nonneg _) (planar_delta_lower hf.g_det hC_bnd.2.1.1 hC_bnd.2.2.1 hC_bnd.2.1.2 hC_bnd.2.2.2)
  have hdl1 : max 0 (Real.sqrt (1 - C2 ^ 2) * Real.sqrt (1 - C0 ^ 2) - C2 * C0) ≤ |g 1| :=
    max_le (abs_nonneg _) (planar_delta_lower (by linarith [hf.g_det]) hC_bnd.2.2.1 hC_bnd.1.1 hC_bnd.2.2.2 hC_bnd.1.2)
  have hdl2 : max 0 (Real.sqrt (1 - C0 ^ 2) * Real.sqrt (1 - C1 ^ 2) - C0 * C1) ≤ |g 2| :=
    max_le (abs_nonneg _) (planar_delta_lower (by linarith [hf.g_det]) hC_bnd.1.1 hC_bnd.2.1.1 hC_bnd.1.2 hC_bnd.2.1.2)
  have hrr0 := detRho_bound hiv_c0 (le_trans (abs_nonneg _) hC_bnd.1.1) hclo1_iv hclo2_iv (le_max_left _ _) (le_max_left _ _)
  have hrr1 := detRho_bound hiv_c1 (le_trans (abs_nonneg _) hC_bnd.2.1.1) hclo0_iv hclo2_iv (le_max_left _ _) (le_max_left _ _)
  have hrr2 := detRho_bound hiv_c2 (le_trans (abs_nonneg _) hC_bnd.2.2.1) hclo0_iv hclo1_iv (le_max_left _ _) (le_max_left _ _)
  have hw0_iv := inIV_detEdgeW hiv_s0 (by simpa [i1, i2] using (hao.2 0).1) hiv_d0 hiv_p0 hrr0.1 hr0
  have hw1_iv := inIV_detEdgeW hiv_s1 (by simpa [i1, i2] using (hao.2 1).1) hiv_d1 hiv_p1 hrr1.1 hr1
  have hw2_iv := inIV_detEdgeW hiv_s2 (by simpa [i1, i2] using (hao.2 2).1) hiv_d2 hiv_p2 hrr2.1 hr2
  have hW_ge : ∀ {w : IV} {wr : ℝ}, InIV w wr → w.h ≤ (computeDetW b).1 → wr ≤ ((computeDetW b).1 : ℝ) / S_val := fun {w wr} hw hle => by
    have : (S_val : ℝ) * wr ≤ ((computeDetW b).1 : ℝ) := le_trans hw.2 (Int.cast_le.2 hle)
    exact (le_div_iff₀ hs).2 (by linarith)
  have hw0_le := hW_ge hw0_iv (le_trans (le_max_left _ _) (le_max_right _ _))
  have hw1_le := hW_ge hw1_iv (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hw2_le := hW_ge hw2_iv (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  have hdr_1 : dr0 ≤ 1 ∧ dr1 ≤ 1 ∧ dr2 ≤ 1 := by
    have aux : ∀ {d_iv : IV} {dr : ℝ}, InIV d_iv dr → d_iv.h ≤ S_val → dr ≤ 1 := fun {d_iv dr} hd hdh => by
      have : (S_val : ℝ) * dr ≤ S_val := le_trans hd.2 (Int.cast_le.2 hdh); nlinarith
    exact ⟨aux hiv_d0 hd0h, aux hiv_d1 hd1h, aux hiv_d2 hd2h⟩
  have hcd0 := cosh_diff_bound (b := (R0 * R1) / 2) (c := C0) (δ := |g 0|) (by positivity) (abs_nonneg _) hC_bnd.1.1
    (by have : (R0 * R1) / 2 * C0 = dr0 / 2 := by dsimp [C0]; field_simp [(mul_pos hR0 hR1).ne']
        linarith [hdr_1.1])
  have hcd1 := cosh_diff_bound (b := (R0 * R2) / 2) (c := C1) (δ := |g 1|) (by positivity) (abs_nonneg _) hC_bnd.2.1.1
    (by have : (R0 * R2) / 2 * C1 = dr1 / 2 := by dsimp [C1]; field_simp [(mul_pos hR0 hR2).ne']
        linarith [hdr_1.2.1])
  have hcd2 := cosh_diff_bound (b := (R1 * R2) / 2) (c := C2) (δ := |g 2|) (by positivity) (abs_nonneg _) hC_bnd.2.2.1
    (by have : (R1 * R2) / 2 * C2 = dr2 / 2 := by dsimp [C2]; field_simp [(mul_pos hR1 hR2).ne']
        linarith [hdr_1.2.2])
  have hpg0 : (R0 * R1) * |g 0| = d 0 := by have h := hf.g_abs 0; change |g 0| * (R0 * R1) = d 0 at h; linarith
  have hpg1 : (R0 * R2) * |g 1| = d 1 := by have h := hf.g_abs 1; change |g 1| * (R0 * R2) = d 1 at h; linarith
  have hpg2 : (R1 * R2) * |g 2| = d 2 := by have h := hf.g_abs 2; change |g 2| * (R1 * R2) = d 2 at h; linarith
  have hdiff0 := det_edge_cosh_diff (Real.exp_pos _).le (mul_pos hR0 hR1) (by dsimp [C0]; exact mul_div_cancel₀ _ (mul_pos hR0 hR1).ne') hpg0 (zero_lt_one.trans_le hrr0.2.2) hcd0 hw0_le (sq_sub_sq_nonneg (abs_nonneg _) hC_bnd.1.1)
  have hdiff1 := det_edge_cosh_diff (Real.exp_pos _).le (mul_pos hR0 hR2) (by dsimp [C1]; exact mul_div_cancel₀ _ (mul_pos hR0 hR2).ne') hpg1 (zero_lt_one.trans_le hrr1.2.2) hcd1 hw1_le (sq_sub_sq_nonneg (abs_nonneg _) hC_bnd.2.1.1)
  have hdiff2 := det_edge_cosh_diff (Real.exp_pos _).le (mul_pos hR1 hR2) (by dsimp [C2]; exact mul_div_cancel₀ _ (mul_pos hR1 hR2).ne') hpg2 (zero_lt_one.trans_le hrr2.2.2) hcd2 hw2_le (sq_sub_sq_nonneg (abs_nonneg _) hC_bnd.2.2.1)
  have hplan_ineq := planar_det_ineq hf.g_det hC_bnd.1.1 hC_bnd.2.1.1 hC_bnd.2.2.1 hdl0 hdl1 hdl2
    (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) hrr0.2.1 hrr1.2.1 hrr2.2.1 (zero_le_one.trans hrr0.2.2) (zero_le_one.trans hrr1.2.2) (zero_le_one.trans hrr2.2.2)
  have hW_nn : (0 : ℝ) ≤ ((computeDetW b).1 : ℝ) / S_val := by
    have : (0 : ℤ) ≤ (computeDetW b).1 := le_max_left _ _
    exact div_nonneg (by exact_mod_cast this) hs.le
  have hdet_sum := detJ2R_v_eq (((computeDetW b).1 : ℝ) / S_val) a; dsimp only at hdet_sum
  have hdr0_abs : |dr0| ≤ 1 := abs_le.2 ⟨by have := nonneg_of_mul_nonneg_right (le_trans (by exact_mod_cast hd0l) hiv_d0.1) hs; linarith, hdr_1.1⟩
  have hdr1_abs : |dr1| ≤ 1 := abs_le.2 ⟨by have := nonneg_of_mul_nonneg_right (le_trans (by exact_mod_cast hd1l) hiv_d1.1) hs; linarith, hdr_1.2.1⟩
  have hdr2_abs : |dr2| ≤ 1 := abs_le.2 ⟨by have := nonneg_of_mul_nonneg_right (le_trans (by exact_mod_cast hd2l) hiv_d2.1) hs; linarith, hdr_1.2.2⟩
  have hsr0_le : |sr0| ≤ 1 := by have h := (hao.2 0).1; change |sr0| ≤ 1 at h; exact h
  have hsr1_le : |sr1| ≤ 1 := by have h := (hao.2 1).1; change |sr1| ≤ 1 at h; exact h
  have hsr2_le : |sr2| ≤ 1 := by have h := (hao.2 2).1; change |sr2| ≤ 1 at h; exact h
  have he0_low := edge_poly_lower hsr0_le hdr0_abs
  have he1_low := edge_poly_lower hsr1_le hdr1_abs
  have he2_low := edge_poly_lower hsr2_le hdr2_abs
  have hv_low := vertex_poly_lower hao.1
  exact checkDet_combine_energy rfl rfl rfl hdet_sum hv_low he0_low he1_low he2_low
    hdiff0 hdiff1 hdiff2 hplan_ineq hW_nn

lemma checkDet_sound {b : Box3} {lam0 lam1 : ℤ} (hb : checkDet b lam0 lam1 = true)
    {a d g : Fin 3 → ℝ} (ha : InBox b a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d := by
  have hs := S_posR; have hne := hs.ne'
  unfold checkDet at hb
  set W := (computeDetW b).1; set ok := (computeDetW b).2
  simp only [Bool.and_eq_true] at hb
  rcases hb with ⟨⟨⟨hok, hgb⟩, hgm⟩, htay⟩
  have hm_box : InBox b (midPt b) := by
    have hchk := htay; unfold evalTaylorCheck at hchk; dsimp only at hchk
    split_ifs at hchk with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hm0l⟩, hm0h⟩, hm1l⟩, hm1h⟩, hm2l⟩, hm2h⟩
      refine ⟨?_, ?_, ?_⟩ <;> simp only [InIV, midPt, mul_div_cancel₀ _ hne] <;> constructor <;> exact_mod_cast ‹_›
  have hm_inBox : InBox (midBox b) (midPt b) := ⟨by simp [InIV, midBox, midPt, mul_div_cancel₀ _ hne],
    by simp [InIV, midBox, midPt, mul_div_cancel₀ _ hne], by simp [InIV, midBox, midPt, mul_div_cancel₀ _ hne]⟩
  have hJ2 := hasJ2_detJ2R ((W : ℝ) / S_val) hgb
  have hmid := inJ2_detJ2 (b := midBox b) (W := W) hgm hm_inBox
  have hbox : ∀ x ∈ BoxSet b, InJ2 (buildDetJ2 b W) (detJ2R ((W : ℝ) / S_val)) x := fun x hx => inJ2_detJ2 hgb hx
  have ht := evalTaylorCheck_sound hJ2 hmid hbox htay ha hf.ord
  have hdet_le := checkDet_hdet_le ha hf hok rfl
  have hT := T_hi_ge
  have : (S_val : ℝ) * sevenBudget < (S_val : ℝ) * trueEnergy a d := by
    calc (S_val : ℝ) * sevenBudget ≤ T_iv.h := hT
      _ < (S_val : ℝ) * (detJ2R ((W : ℝ) / S_val)).v a - (ERR_V : ℝ) := ht
      _ = (S_val : ℝ) * ((detJ2R ((W : ℝ) / S_val)).v a - (ERR_V : ℝ) / S_val) := by field_simp [hne]
      _ ≤ (S_val : ℝ) * trueEnergy a d := mul_le_mul_of_nonneg_left hdet_le hs.le
  exact lt_of_mul_lt_mul_left this hs.le

/-! ### Phi (lower angle cosine bound) evaluator & soundness -/

def phiEdgeRadA (b : Box3) (e : Nat) : IV :=
  let o0 := ivSub (ivC S_val) (ivSq b.a0); let o1 := ivSub (ivC S_val) (ivSq b.a1); let o2 := ivSub (ivC S_val) (ivSq b.a2)
  let d0 := ivSub Q_iv (ivMul b.a0 b.a1); let d1 := ivSub Q_iv (ivMul b.a0 b.a2)
  if e = 0 then ivSub (ivMul o0 o2) (ivSq d1)
  else if e = 1 then ivSub (ivMul o0 o1) (ivSq d0)
  else ivSub (ivMul o1 o0) (ivSq d0)

def phiEdgeRadB (b : Box3) (e : Nat) : IV :=
  let o0 := ivSub (ivC S_val) (ivSq b.a0); let o1 := ivSub (ivC S_val) (ivSq b.a1); let o2 := ivSub (ivC S_val) (ivSq b.a2)
  let d1 := ivSub Q_iv (ivMul b.a0 b.a2); let d2 := ivSub Q_iv (ivMul b.a1 b.a2)
  if e = 0 then ivSub (ivMul o1 o2) (ivSq d2)
  else if e = 1 then ivSub (ivMul o2 o1) (ivSq d2)
  else ivSub (ivMul o2 o0) (ivSq d1)

def phiEdgeVal (b : Box3) (e : Nat) : IV :=
  let o0 := ivSub (ivC S_val) (ivSq b.a0); let o1 := ivSub (ivC S_val) (ivSq b.a1); let o2 := ivSub (ivC S_val) (ivSq b.a2)
  let d0 := ivSub Q_iv (ivMul b.a0 b.a1); let d1 := ivSub Q_iv (ivMul b.a0 b.a2); let d2 := ivSub Q_iv (ivMul b.a1 b.a2)
  let radA := phiEdgeRadA b e; let radB := phiEdgeRadB b e
  if e = 0 then ivDivPos (ivSub (ivMul (ivSqrt radA) (ivSqrt radB)) (ivMul d1 d2)) o2
  else if e = 1 then ivDivPos (ivSub (ivMul (ivSqrt radA) (ivSqrt radB)) (ivMul d0 d2)) o1
  else ivDivPos (ivSub (ivMul (ivSqrt radA) (ivSqrt radB)) (ivMul d0 d1)) o0

def phiEdgeActive (b m : Box3) (e : Nat) : Bool :=
  validSqrt (phiEdgeRadA b e) && validSqrt (phiEdgeRadB b e) &&
  validSqrt (phiEdgeRadA m e) && validSqrt (phiEdgeRadB m e) &&
  0 ≤ (phiEdgeVal b e).l

def checkPhiGuards (b : Box3) : Bool :=
  let o0 := ivSub (ivC S_val) (ivSq b.a0); let o1 := ivSub (ivC S_val) (ivSq b.a1); let o2 := ivSub (ivC S_val) (ivSq b.a2)
  validInv o0 && validInv o1 && validInv o2

def checkPhiOk (b : Box3) : Bool :=
  let o0 := ivSub (ivC S_val) (ivSq b.a0); let o1 := ivSub (ivC S_val) (ivSq b.a1); let o2 := ivSub (ivC S_val) (ivSq b.a2)
  let r0 := ivSqrt o0; let r1 := ivSqrt o1; let r2 := ivSqrt o2
  let s0 := ivMul b.a0 b.a1; let s1 := ivMul b.a0 b.a2; let s2 := ivMul b.a1 b.a2
  let p0 := ivMul r0 r1; let p1 := ivMul r0 r2; let p2 := ivMul r1 r2
  let d0 := ivSub Q_iv s0; let d1 := ivSub Q_iv s1; let d2 := ivSub Q_iv s2
  0 < o0.l && 0 < o1.l && 0 < o2.l &&
  0 < p0.l && 0 < p1.l && 0 < p2.l &&
  0 ≤ d0.l && d0.h ≤ S_val && 0 ≤ d1.l && d1.h ≤ S_val && 0 ≤ d2.l && d2.h ≤ S_val &&
  (ivDivPos d0 p0).h ≤ S_val && (ivDivPos d1 p1).h ≤ S_val && (ivDivPos d2 p2).h ≤ S_val &&
  (-S_val) ≤ s0.l && s0.h ≤ S_val && (-S_val) ≤ s1.l && s1.h ≤ S_val && (-S_val) ≤ s2.l && s2.h ≤ S_val

def phiEdgeJ2Core (oi oj om dA dB : J2) : J2 :=
  let radA := j2Sub (j2Mul oi om) (j2Sq dA)
  let radB := j2Sub (j2Mul oj om) (j2Sq dB)
  let num := j2Sub (j2Mul (j2Chain (j1Sqrt radA.v) radA) (j2Chain (j1Sqrt radB.v) radB)) (j2Mul dA dB)
  let dphi := j2Mul num (j2Chain (j1Inv om.v) om)
  j2Chain (j1Cosh5 dphi.v) dphi

def phiEdgeJ2 (b : Box3) (e : Nat) (act : Bool) : J2 :=
  if !act then j2Const (ivC S_val)
  else
    let a0 := j2Var 0 b.a0; let a1 := j2Var 1 b.a1; let a2 := j2Var 2 b.a2
    let o0 := j2Sub (j2Const (ivC S_val)) (j2Sq a0)
    let o1 := j2Sub (j2Const (ivC S_val)) (j2Sq a1)
    let o2 := j2Sub (j2Const (ivC S_val)) (j2Sq a2)
    let d0 := j2Sub (j2Const Q_iv) (j2Mul a0 a1)
    let d1 := j2Sub (j2Const Q_iv) (j2Mul a0 a2)
    let d2 := j2Sub (j2Const Q_iv) (j2Mul a1 a2)
    if e = 0 then phiEdgeJ2Core o0 o1 o2 d1 d2
    else if e = 1 then phiEdgeJ2Core o0 o2 o1 d0 d2
    else phiEdgeJ2Core o1 o2 o0 d0 d1

noncomputable def phiEdgeJ2RCore (oi oj om dA dB : J2R) : J2R :=
  let radA := j2rSub (j2rMul oi om) (j2rMul dA dA)
  let radB := j2rSub (j2rMul oj om) (j2rMul dB dB)
  let sqD := fun y : ℝ => 1 / (2 * Real.sqrt y); let sqD2 := fun y : ℝ => -(1 / (4 * (Real.sqrt y * (Real.sqrt y * Real.sqrt y))))
  let invD1 := fun y : ℝ => -(1 / (y * y)); let invD2 := fun y : ℝ => 2 / (y * (y * y))
  let num := j2rSub (j2rMul (j2rChain Real.sqrt sqD sqD2 radA) (j2rChain Real.sqrt sqD sqD2 radB)) (j2rMul dA dB)
  let dphi := j2rMul num (j2rChain (fun y => 1 / y) invD1 invD2 om)
  j2rChain cosh5Real cosh5D1 cosh5D2 dphi

noncomputable def phiEdgeJ2R (e : Nat) (act : Bool) : J2R :=
  if !act then j2rConst 1
  else
    let a0 := j2rVar 0; let a1 := j2rVar 1; let a2 := j2rVar 2
    let o0 := j2rSub (j2rConst 1) (j2rMul a0 a0)
    let o1 := j2rSub (j2rConst 1) (j2rMul a1 a1)
    let o2 := j2rSub (j2rConst 1) (j2rMul a2 a2)
    let d0 := j2rSub (j2rConst sevenCut) (j2rMul a0 a1)
    let d1 := j2rSub (j2rConst sevenCut) (j2rMul a0 a2)
    let d2 := j2rSub (j2rConst sevenCut) (j2rMul a1 a2)
    if e = 0 then phiEdgeJ2RCore o0 o1 o2 d1 d2
    else if e = 1 then phiEdgeJ2RCore o0 o2 o1 d0 d2
    else phiEdgeJ2RCore o1 o2 o0 d0 d1

def buildPhiJ2 (b : Box3) (act0 act1 act2 : Bool) : J2 :=
  let a0 := j2Var 0 b.a0; let a1 := j2Var 1 b.a1; let a2 := j2Var 2 b.a2
  let s0 := j2Mul a0 a1; let s1 := j2Mul a0 a2; let s2 := j2Mul a1 a2
  let e0 := j2Sc (ivC (4 * S_val)) (j2Mul (j2Chain (j1P11 s0.v) s0) (phiEdgeJ2 b 0 act0))
  let e1 := j2Sc (ivC (4 * S_val)) (j2Mul (j2Chain (j1P11 s1.v) s1) (phiEdgeJ2 b 1 act1))
  let e2 := j2Sc (ivC (4 * S_val)) (j2Mul (j2Chain (j1P11 s2.v) s2) (phiEdgeJ2 b 2 act2))
  j2Add (buildBaseJ2 b) (j2Add e0 (j2Add e1 e2))

noncomputable def phiJ2R (act0 act1 act2 : Bool) : J2R :=
  let a0 := j2rVar 0; let a1 := j2rVar 1; let a2 := j2rVar 2
  let s0 := j2rMul a0 a1; let s1 := j2rMul a0 a2; let s2 := j2rMul a1 a2
  let e0 := j2rSc 4 (j2rMul (j2rChain p11Real p11D1 p11D2 s0) (phiEdgeJ2R 0 act0))
  let e1 := j2rSc 4 (j2rMul (j2rChain p11Real p11D1 p11D2 s1) (phiEdgeJ2R 1 act1))
  let e2 := j2rSc 4 (j2rMul (j2rChain p11Real p11D1 p11D2 s2) (phiEdgeJ2R 2 act2))
  j2rAdd baseJ2R (j2rAdd e0 (j2rAdd e1 e2))

def checkPhi (b : Box3) (lam0 lam1 : ℤ) : Bool :=
  let m := midBox b
  let act0 := phiEdgeActive b m 0; let act1 := phiEdgeActive b m 1; let act2 := phiEdgeActive b m 2
  checkPhiOk b && checkPhiGuards b && checkPhiGuards m &&
  evalTaylorCheck b lam0 lam1 (buildPhiJ2 m act0 act1 act2) (buildPhiJ2 b act0 act1 act2)

private lemma hasJ2_p11 {S : Set (Fin 3 → ℝ)} {U : J2R} (hU : HasJ2On S U) :
    HasJ2On S (j2rChain p11Real p11D1 p11D2 U) :=
  hasJ2_chain (fun _ _ => ⟨hasDerivAt_p11Real _, hasDerivAt_p11D1 _⟩) hU

private lemma hasJ2_cosh5 {S : Set (Fin 3 → ℝ)} {U : J2R} (hU : HasJ2On S U) :
    HasJ2On S (j2rChain cosh5Real cosh5D1 cosh5D2 U) :=
  hasJ2_chain (fun _ _ => ⟨hasDerivAt_cosh5Real _, hasDerivAt_cosh5D1 _⟩) hU

private lemma inJ2_p11 {u : J2} {U : J2R} {x : Fin 3 → ℝ} (hu : InJ2 u U x) :
    InJ2 (j2Chain (j1P11 u.v) u) (j2rChain p11Real p11D1 p11D2 U) x :=
  inJ2_chain (inJ1D_p11 hu.1) hu

private lemma inJ2_cosh5 {u : J2} {U : J2R} {x : Fin 3 → ℝ} (hu : InJ2 u U x) :
    InJ2 (j2Chain (j1Cosh5 u.v) u) (j2rChain cosh5Real cosh5D1 cosh5D2 U) x :=
  inJ2_chain (inJ1D_cosh5 hu.1) hu

private lemma hasJ2_phiEdgeCore {S : Set (Fin 3 → ℝ)} {Oi Oj Om DA DB : J2R}
    (hi : HasJ2On S Oi) (hj : HasJ2On S Oj) (hm : HasJ2On S Om)
    (hA : HasJ2On S DA) (hB : HasJ2On S DB)
    (hpos_m : ∀ x ∈ S, 0 < Om.v x)
    (hpos_A : ∀ x ∈ S, 0 < Oi.v x * Om.v x - DA.v x * DA.v x)
    (hpos_B : ∀ x ∈ S, 0 < Oj.v x * Om.v x - DB.v x * DB.v x) :
    HasJ2On S (phiEdgeJ2RCore Oi Oj Om DA DB) := by
  unfold phiEdgeJ2RCore
  refine hasJ2_cosh5 (hasJ2_mul (hasJ2_sub (hasJ2_mul
    (hasJ2_sqrt (hasJ2_sub (hasJ2_mul hi hm) (hasJ2_mul hA hA)) fun x hx => hpos_A x hx)
    (hasJ2_sqrt (hasJ2_sub (hasJ2_mul hj hm) (hasJ2_mul hB hB)) fun x hx => hpos_B x hx))
    (hasJ2_mul hA hB)) (hasJ2_inv hm hpos_m))

private lemma inJ2_phiEdgeCore {oi oj om dA dB : J2} {Oi Oj Om DA DB : J2R} {x : Fin 3 → ℝ}
    (hi : InJ2 oi Oi x) (hj : InJ2 oj Oj x) (hm : InJ2 om Om x)
    (hA : InJ2 dA DA x) (hB : InJ2 dB DB x)
    (hv_m : validInv om.v = true)
    (hv_A : validSqrt (j2Sub (j2Mul oi om) (j2Sq dA)).v = true)
    (hv_B : validSqrt (j2Sub (j2Mul oj om) (j2Sq dB)).v = true) :
    InJ2 (phiEdgeJ2Core oi oj om dA dB) (phiEdgeJ2RCore Oi Oj Om DA DB) x := by
  unfold phiEdgeJ2Core phiEdgeJ2RCore
  exact inJ2_cosh5 (inJ2_mul (inJ2_sub (inJ2_mul
    (inJ2_sqrt (inJ2_sub (inJ2_mul hi hm) (inJ2_sq hA)) hv_A)
    (inJ2_sqrt (inJ2_sub (inJ2_mul hj hm) (inJ2_sq hB)) hv_B))
    (inJ2_mul hA hB)) (inJ2_inv hm hv_m))

private lemma hasJ2_phiEdge {b : Box3} (e : Nat) (act : Bool)
    (hg : checkPhiGuards b = true)
    (hact : act = true → validSqrt (phiEdgeRadA b e) = true ∧ validSqrt (phiEdgeRadB b e) = true) :
    HasJ2On (BoxSet b) (phiEdgeJ2R e act) := by
  by_cases ha : act = true
  · subst ha; simp [phiEdgeJ2R]
    unfold checkPhiGuards at hg; simp only [Bool.and_eq_true] at hg
    rcases hg with ⟨⟨hio0, hio1⟩, hio2⟩
    have ⟨hvA, hvB⟩ := hact rfl
    have hpos_o : ∀ x ∈ BoxSet b, 0 < 1 - x 0 * x 0 ∧ 0 < 1 - x 1 * x 1 ∧ 0 < 1 - x 2 * x 2 := by
      intro x hx
      have aux : ∀ {I : IV} {u : ℝ}, InIV I u → validInv (ivSub (ivC S_val) (ivSq I)) = true → 0 < 1 - u * u := by
        intro I u hu hvi; unfold validInv at hvi; simp only [Bool.and_eq_true, decide_eq_true_eq] at hvi
        have hsub := inIV_sub inIV_S (inIV_sq hu)
        have : (0 : ℝ) < (ivSub (ivC S_val) (ivSq I)).l := by exact_mod_cast hvi.1.1
        nlinarith [hsub.1, S_posR]
      exact ⟨aux hx.1 hio0, aux hx.2.1 hio1, aux hx.2.2 hio2⟩
    have hpos_rad : ∀ {x : Fin 3 → ℝ}, InBox b x →
        0 < (let o0 := 1 - x 0 * x 0; let o1 := 1 - x 1 * x 1; let o2 := 1 - x 2 * x 2
             let d0 := sevenCut - x 0 * x 1; let d1 := sevenCut - x 0 * x 2; let d2 := sevenCut - x 1 * x 2
             if e = 0 then o0 * o2 - d1 * d1 else if e = 1 then o0 * o1 - d0 * d0 else o1 * o0 - d0 * d0) ∧
        0 < (let o0 := 1 - x 0 * x 0; let o1 := 1 - x 1 * x 1; let o2 := 1 - x 2 * x 2
             let d0 := sevenCut - x 0 * x 1; let d1 := sevenCut - x 0 * x 2; let d2 := sevenCut - x 1 * x 2
             if e = 0 then o1 * o2 - d2 * d2 else if e = 1 then o2 * o1 - d2 * d2 else o2 * o0 - d1 * d1) := by
      intro x hx
      have ho0 := inIV_sub inIV_S (inIV_sq hx.1); have ho1 := inIV_sub inIV_S (inIV_sq hx.2.1); have ho2 := inIV_sub inIV_S (inIV_sq hx.2.2)
      have hd0 := inIV_sub inIV_Q (inIV_mul hx.1 hx.2.1); have hd1 := inIV_sub inIV_Q (inIV_mul hx.1 hx.2.2); have hd2 := inIV_sub inIV_Q (inIV_mul hx.2.1 hx.2.2)
      have gt0 : ∀ {I : IV} {u : ℝ}, InIV I u → validSqrt I = true → 0 < u := by
        intro I u hu hvs; unfold validSqrt at hvs; simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
        have hIl : (0 : ℝ) < I.l := by exact_mod_cast hvs.1.1
        nlinarith [hu.1, S_posR]
      unfold phiEdgeRadA at hvA; unfold phiEdgeRadB at hvB
      split_ifs at hvA hvB ⊢ with he0 he1
      · exact ⟨gt0 (inIV_sub (inIV_mul ho0 ho2) (inIV_sq hd1)) hvA, gt0 (inIV_sub (inIV_mul ho1 ho2) (inIV_sq hd2)) hvB⟩
      · exact ⟨gt0 (inIV_sub (inIV_mul ho0 ho1) (inIV_sq hd0)) hvA, gt0 (inIV_sub (inIV_mul ho2 ho1) (inIV_sq hd2)) hvB⟩
      · exact ⟨gt0 (inIV_sub (inIV_mul ho1 ho0) (inIV_sq hd0)) hvA, gt0 (inIV_sub (inIV_mul ho2 ho0) (inIV_sq hd1)) hvB⟩
    have ha0 := hasJ2_var (BoxSet b) 0; have ha1 := hasJ2_var (BoxSet b) 1; have ha2 := hasJ2_var (BoxSet b) 2
    have ho0 := hasJ2_sub (hasJ2_const _ 1) (hasJ2_mul ha0 ha0)
    have ho1 := hasJ2_sub (hasJ2_const _ 1) (hasJ2_mul ha1 ha1)
    have ho2 := hasJ2_sub (hasJ2_const _ 1) (hasJ2_mul ha2 ha2)
    have hd0 := hasJ2_sub (hasJ2_const _ sevenCut) (hasJ2_mul ha0 ha1)
    have hd1 := hasJ2_sub (hasJ2_const _ sevenCut) (hasJ2_mul ha0 ha2)
    have hd2 := hasJ2_sub (hasJ2_const _ sevenCut) (hasJ2_mul ha1 ha2)
    split_ifs with he0 he1
    · exact hasJ2_phiEdgeCore ho0 ho1 ho2 hd1 hd2 (fun x hx => (hpos_o x hx).2.2)
        (fun x hx => by have := (hpos_rad hx).1; simp only [he0, ↓reduceIte] at this; exact this)
        (fun x hx => by have := (hpos_rad hx).2; simp only [he0, ↓reduceIte] at this; exact this)
    · exact hasJ2_phiEdgeCore ho0 ho2 ho1 hd0 hd2 (fun x hx => (hpos_o x hx).2.1)
        (fun x hx => by have := (hpos_rad hx).1; simp only [he1, ↓reduceIte] at this; exact this)
        (fun x hx => by have := (hpos_rad hx).2; simp only [he1, ↓reduceIte] at this; exact this)
    · exact hasJ2_phiEdgeCore ho1 ho2 ho0 hd0 hd1 (fun x hx => (hpos_o x hx).1)
        (fun x hx => by have := (hpos_rad hx).1; simp only [he0, he1, ↓reduceIte] at this; exact this)
        (fun x hx => by have := (hpos_rad hx).2; simp only [he0, he1, ↓reduceIte] at this; exact this)
  · have hbf : act = false := Bool.eq_false_iff.2 ha
    subst hbf; simp [phiEdgeJ2R]; exact hasJ2_const _ 1

private lemma inJ2_phiEdge {b : Box3} (e : Nat) (act : Bool)
    (hg : checkPhiGuards b = true)
    (hact : act = true → validSqrt (phiEdgeRadA b e) = true ∧ validSqrt (phiEdgeRadB b e) = true)
    {x : Fin 3 → ℝ} (hx : InBox b x) : InJ2 (phiEdgeJ2 b e act) (phiEdgeJ2R e act) x := by
  by_cases ha : act = true
  · subst ha; simp [phiEdgeJ2, phiEdgeJ2R]
    unfold checkPhiGuards at hg; simp only [Bool.and_eq_true] at hg
    rcases hg with ⟨⟨hio0, hio1⟩, hio2⟩
    have ⟨hvA, hvB⟩ := hact rfl
    have ha0 := inJ2_var0 hx.1; have ha1 := inJ2_var1 hx.2.1; have ha2 := inJ2_var2 hx.2.2
    have ho0 := inJ2_sub (inJ2_const inIV_S x) (inJ2_sq ha0)
    have ho1 := inJ2_sub (inJ2_const inIV_S x) (inJ2_sq ha1)
    have ho2 := inJ2_sub (inJ2_const inIV_S x) (inJ2_sq ha2)
    have hd0 := inJ2_sub (inJ2_const inIV_Q x) (inJ2_mul ha0 ha1)
    have hd1 := inJ2_sub (inJ2_const inIV_Q x) (inJ2_mul ha0 ha2)
    have hd2 := inJ2_sub (inJ2_const inIV_Q x) (inJ2_mul ha1 ha2)
    unfold phiEdgeRadA at hvA; unfold phiEdgeRadB at hvB
    split_ifs at hvA hvB ⊢ with he0 he1
    · exact inJ2_phiEdgeCore ho0 ho1 ho2 hd1 hd2 hio2 hvA hvB
    · exact inJ2_phiEdgeCore ho0 ho2 ho1 hd0 hd2 hio1 hvA hvB
    · exact inJ2_phiEdgeCore ho1 ho2 ho0 hd0 hd1 hio0 hvA hvB
  · have hbf : act = false := Bool.eq_false_iff.2 ha
    subst hbf; simp [phiEdgeJ2, phiEdgeJ2R]; exact inJ2_const inIV_S x

private lemma phiEdgeCore_cosh_le
    {oi_iv oj_iv om_iv dA_iv dB_iv : IV}
    {Oi Oj Om dA dB Ri Rj Rm cA cB ge de : ℝ}
    (hoi : InIV oi_iv Oi) (hoj : InIV oj_iv Oj) (hom : InIV om_iv Om)
    (hdA : InIV dA_iv dA) (hdB : InIV dB_iv dB)
    (hvA : validSqrt (ivSub (ivMul oi_iv om_iv) (ivSq dA_iv)) = true)
    (hvB : validSqrt (ivSub (ivMul oj_iv om_iv) (ivSq dB_iv)) = true)
    (hvm : 0 < om_iv.l)
    (hnonneg : 0 ≤ (ivDivPos (ivSub (ivMul (ivSqrt (ivSub (ivMul oi_iv om_iv) (ivSq dA_iv)))
      (ivSqrt (ivSub (ivMul oj_iv om_iv) (ivSq dB_iv)))) (ivMul dA_iv dB_iv)) om_iv).l)
    (hRi : 0 < Ri) (hRj : 0 < Rj) (hRm : 0 < Rm)
    (hsqi : Ri * Ri = Oi) (hsqj : Rj * Rj = Oj) (hsqm : Rm * Rm = Om)
    (hdA_eq : dA = cA * (Ri * Rm)) (hdB_eq : dB = cB * (Rj * Rm))
    (hcA_abs : |cA| ≤ 1) (hcB_abs : |cB| ≤ 1)
    (hpd : Real.sqrt (1 - cA ^ 2) * Real.sqrt (1 - cB ^ 2) - cA * cB ≤ ge)
    (hge_le : ge * (Ri * Rj) = de) :
    cosh5Real ((Real.sqrt (Oi * Om - dA * dA) * Real.sqrt (Oj * Om - dB * dB) - dA * dB) / Om) ≤ cosh5Real de := by
  have hs := S_posR
  have rad_pos : ∀ (x y z : IV) (rx ry rz : ℝ), InIV x rx → InIV y ry → InIV z rz →
      validSqrt (ivSub (ivMul x y) (ivSq z)) = true → 0 ≤ rx * ry - rz * rz := fun x y z rx ry rz hx hy hz hvs => by
    unfold validSqrt at hvs; simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
    have hlt : (0 : ℝ) < (ivSub (ivMul x y) (ivSq z)).l := by exact_mod_cast hvs.1.1
    have hsub := (inIV_sub (inIV_mul hx hy) (inIV_sq hz)).1
    nlinarith [hlt, hsub, hs]
  have hA := inIV_sqrt (inIV_sub (inIV_mul hoi hom) (inIV_sq hdA)) (rad_pos _ _ _ _ _ _ hoi hom hdA hvA)
  have hB := inIV_sqrt (inIV_sub (inIV_mul hoj hom) (inIV_sq hdB)) (rad_pos _ _ _ _ _ _ hoj hom hdB hvB)
  have hdp := inIV_divPos (inIV_sub (inIV_mul hA hB) (inIV_mul hdA hdB)) hom hvm
  have hpos_val : 0 ≤ (Real.sqrt (Oi * Om - dA * dA) * Real.sqrt (Oj * Om - dB * dB) - dA * dB) / Om := by
    have hnn : (0 : ℝ) ≤ ((ivDivPos (ivSub (ivMul (ivSqrt (ivSub (ivMul oi_iv om_iv) (ivSq dA_iv)))
      (ivSqrt (ivSub (ivMul oj_iv om_iv) (ivSq dB_iv)))) (ivMul dA_iv dB_iv)) om_iv).l : ℤ) := by exact_mod_cast hnonneg
    nlinarith [hdp.1, hs]
  have hnnA : 0 ≤ 1 - cA ^ 2 := by rw [← sq_abs cA]; nlinarith [abs_nonneg cA, hcA_abs]
  have hnnB : 0 ≤ 1 - cB ^ 2 := by rw [← sq_abs cB]; nlinarith [abs_nonneg cB, hcB_abs]
  have heqA : Oi * Om - dA * dA = (Ri * Rm) ^ 2 * (1 - cA ^ 2) := by rw [← hsqi, ← hsqm, hdA_eq]; ring
  have heqB : Oj * Om - dB * dB = (Rj * Rm) ^ 2 * (1 - cB ^ 2) := by rw [← hsqj, ← hsqm, hdB_eq]; ring
  have hnum : (Real.sqrt (Oi * Om - dA * dA) * Real.sqrt (Oj * Om - dB * dB) - dA * dB) / Om =
      (Real.sqrt (1 - cA ^ 2) * Real.sqrt (1 - cB ^ 2) - cA * cB) * (Ri * Rj) := by
    rw [heqA, heqB, Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_mul (sq_nonneg _) _,
      Real.sqrt_sq (mul_pos hRi hRm).le, Real.sqrt_sq (mul_pos hRj hRm).le, ← hsqm, hdA_eq, hdB_eq]
    field_simp [hRm.ne']
  have hle_d : (Real.sqrt (Oi * Om - dA * dA) * Real.sqrt (Oj * Om - dB * dB) - dA * dB) / Om ≤ de := by
    rw [hnum, ← hge_le]; exact mul_le_mul_of_nonneg_right hpd (mul_pos hRi hRj).le
  exact cosh5Real_mono hpos_val hle_d

private lemma phiJ2R_v_eq (act0 act1 act2 : Bool) (a : Fin 3 → ℝ) :
    (phiJ2R act0 act1 act2).v a - (ERR_V : ℝ) / S_val =
      ((∑ i : Fin 3, (2 * p11Real (a i) + p11Real (2 * (a i) ^ 2 - 1))) - (360 : ℝ) / S_val) +
      (4 * p11Real (a 0 * a 1) * (phiEdgeJ2R 0 act0).v a - (576 : ℝ) / S_val) +
      (4 * p11Real (a 0 * a 2) * (phiEdgeJ2R 1 act1).v a - (576 : ℝ) / S_val) +
      (4 * p11Real (a 1 * a 2) * (phiEdgeJ2R 2 act2).v a - (576 : ℝ) / S_val) := by
  unfold phiJ2R baseJ2R j2rAdd j2rSub j2rSc j2rMul j2rConst j2rVar j2rChain
  simp [Fin.sum_univ_three, ERR_V]; ring

private lemma hp11_nonneg_abs {s : ℝ} (hsb : |s| ≤ 1) : 0 ≤ p11Real s := by
  have hb := (abs_sub_le_iff.1 (p11_bound hsb)).1
  have : 0 < softSeven s - (40 : ℝ) / S_val := by
    unfold softSeven
    have : Real.exp (-1 / 2) ≤ Real.exp (s / 2) := Real.exp_le_exp.2 (by linarith [(abs_le.1 hsb).1])
    have h1 : (1 : ℝ) < 2 * Real.exp (-1 / 2) := by
      have hxp := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
      linarith
    have hss : (40 : ℝ) / S_val < 1 / 10 := by unfold S_val; norm_num
    linarith
  linarith

private lemma checkPhi_hJ2 {b : Box3} {act0 act1 act2 : Bool}
    (hgb : checkPhiGuards b = true)
    (h0 : act0 = true → validSqrt (phiEdgeRadA b 0) = true ∧ validSqrt (phiEdgeRadB b 0) = true)
    (h1 : act1 = true → validSqrt (phiEdgeRadA b 1) = true ∧ validSqrt (phiEdgeRadB b 1) = true)
    (h2 : act2 = true → validSqrt (phiEdgeRadA b 2) = true ∧ validSqrt (phiEdgeRadB b 2) = true) :
    HasJ2On (BoxSet b) (phiJ2R act0 act1 act2) := by
  unfold phiJ2R
  have hs0 := hasJ2_mul (hasJ2_var (BoxSet b) 0) (hasJ2_var (BoxSet b) 1)
  have hs1 := hasJ2_mul (hasJ2_var (BoxSet b) 0) (hasJ2_var (BoxSet b) 2)
  have hs2 := hasJ2_mul (hasJ2_var (BoxSet b) 1) (hasJ2_var (BoxSet b) 2)
  exact hasJ2_add (hasJ2_base _) (hasJ2_add
    (hasJ2_sc 4 (hasJ2_mul (hasJ2_p11 hs0) (hasJ2_phiEdge 0 act0 hgb h0)))
    (hasJ2_add (hasJ2_sc 4 (hasJ2_mul (hasJ2_p11 hs1) (hasJ2_phiEdge 1 act1 hgb h1)))
               (hasJ2_sc 4 (hasJ2_mul (hasJ2_p11 hs2) (hasJ2_phiEdge 2 act2 hgb h2)))))

private lemma checkPhi_inJ2 {b : Box3} {act0 act1 act2 : Bool}
    (hg : checkPhiGuards b = true)
    (h0 : act0 = true → validSqrt (phiEdgeRadA b 0) = true ∧ validSqrt (phiEdgeRadB b 0) = true)
    (h1 : act1 = true → validSqrt (phiEdgeRadA b 1) = true ∧ validSqrt (phiEdgeRadB b 1) = true)
    (h2 : act2 = true → validSqrt (phiEdgeRadA b 2) = true ∧ validSqrt (phiEdgeRadB b 2) = true)
    {x : Fin 3 → ℝ} (hx : InBox b x) :
    InJ2 (buildPhiJ2 b act0 act1 act2) (phiJ2R act0 act1 act2) x := by
  have h4 : InIV (ivC (4 * S_val)) 4 := inIV_c _ _ (by push_cast; ring)
  have ha0 := inJ2_var0 hx.1; have ha1 := inJ2_var1 hx.2.1; have ha2 := inJ2_var2 hx.2.2
  have hs0 := inJ2_mul ha0 ha1; have hs1 := inJ2_mul ha0 ha2; have hs2 := inJ2_mul ha1 ha2
  exact inJ2_add (inJ2_base hx) (inJ2_add
    (inJ2_sc h4 (inJ2_mul (inJ2_p11 hs0) (inJ2_phiEdge 0 act0 hg h0 hx)))
    (inJ2_add (inJ2_sc h4 (inJ2_mul (inJ2_p11 hs1) (inJ2_phiEdge 1 act1 hg h1 hx)))
               (inJ2_sc h4 (inJ2_mul (inJ2_p11 hs2) (inJ2_phiEdge 2 act2 hg h2 hx)))))

private lemma phiEdgeActive_b {b m : Box3} {e : Nat} (h : phiEdgeActive b m e = true) :
    validSqrt (phiEdgeRadA b e) = true ∧ validSqrt (phiEdgeRadB b e) = true := by
  unfold phiEdgeActive at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1.1.1, h.1.1.1.2⟩

private lemma phiEdgeActive_m {b m : Box3} {e : Nat} (h : phiEdgeActive b m e = true) :
    validSqrt (phiEdgeRadA m e) = true ∧ validSqrt (phiEdgeRadB m e) = true := by
  unfold phiEdgeActive at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1.2, h.1.2⟩

private lemma phiEdgeActive_l {b m : Box3} {e : Nat} (h : phiEdgeActive b m e = true) :
    0 ≤ (phiEdgeVal b e).l := by
  unfold phiEdgeActive at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

private lemma checkPhi_combine_energy {a d : Fin 3 → ℝ}
    {sr0 sr1 sr2 phiV e0v e1v e2v errV S : ℝ}
    (hs0 : sr0 = a 0 * a 1) (hs1 : sr1 = a 0 * a 2) (hs2 : sr2 = a 1 * a 2)
    (hphi_eq : phiV - errV / S =
      ((∑ i : Fin 3, (2 * p11Real (a i) + p11Real (2 * (a i) ^ 2 - 1))) - (360 : ℝ) / S) +
      (4 * p11Real sr0 * e0v - (576 : ℝ) / S) +
      (4 * p11Real sr1 * e1v - (576 : ℝ) / S) +
      (4 * p11Real sr2 * e2v - (576 : ℝ) / S))
    (hv_low : ∑ i : Fin 3, (2 * p11Real (a i) + p11Real (2 * (a i) ^ 2 - 1)) - (360 : ℝ) / S ≤
      ∑ i : Fin 3, (2 * softSeven (a i) + softSeven (2 * (a i) ^ 2 - 1)))
    (he0_low : 4 * p11Real sr0 * cosh5Real (d 0) - (576 : ℝ) / S ≤ 4 * softSeven sr0 * Real.cosh (d 0 / 2))
    (he1_low : 4 * p11Real sr1 * cosh5Real (d 1) - (576 : ℝ) / S ≤ 4 * softSeven sr1 * Real.cosh (d 1 / 2))
    (he2_low : 4 * p11Real sr2 * cosh5Real (d 2) - (576 : ℝ) / S ≤ 4 * softSeven sr2 * Real.cosh (d 2 / 2))
    (hm0 : 4 * p11Real sr0 * e0v ≤ 4 * p11Real sr0 * cosh5Real (d 0))
    (hm1 : 4 * p11Real sr1 * e1v ≤ 4 * p11Real sr1 * cosh5Real (d 1))
    (hm2 : 4 * p11Real sr2 * e2v ≤ 4 * p11Real sr2 * cosh5Real (d 2)) :
    phiV - errV / S ≤ trueEnergy a d := by
  have htrue_exp : trueEnergy a d =
      (∑ i : Fin 3, (2 * softSeven (a i) + softSeven (2 * (a i) ^ 2 - 1))) +
      4 * softSeven sr0 * Real.cosh (d 0 / 2) + 4 * softSeven sr1 * Real.cosh (d 1 / 2) + 4 * softSeven sr2 * Real.cosh (d 2 / 2) := by
    unfold trueEnergy; simp [Fin.sum_univ_three, i1, i2, hs0, hs1, hs2]; ring
  linarith only [hphi_eq, htrue_exp, hv_low, he0_low, he1_low, he2_low, hm0, hm1, hm2]

private lemma checkPhi_hphi_le {b : Box3} {act0 act1 act2 : Bool}
    (ha0 : act0 = phiEdgeActive b (midBox b) 0)
    (ha1 : act1 = phiEdgeActive b (midBox b) 1)
    (ha2 : act2 = phiEdgeActive b (midBox b) 2)
    (hok : checkPhiOk b = true)
    {a d g : Fin 3 → ℝ} (ha : InBox b a) (hf : Feasible a d g) :
    (phiJ2R act0 act1 act2).v a - (ERR_V : ℝ) / S_val ≤ trueEnergy a d := by
  have hs := S_posR
  unfold checkPhiOk at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok_o0, hok_o1⟩, hok_o2⟩, hp0⟩, hp1⟩, hp2⟩, hd0l⟩, hd0h⟩, hd1l⟩, hd1h⟩, hd2l⟩, hd2h⟩, hc0h⟩, hc1h⟩, hc2h⟩, hs0l⟩, hs0h⟩, hs1l⟩, hs1h⟩, hs2l⟩, hs2h⟩
  have hao := feasible_abs_bounds hf
  have hR0 := Real.sqrt_pos.2 (feasible_abs_a_lt_1 hf 0).2
  have hR1 := Real.sqrt_pos.2 (feasible_abs_a_lt_1 hf 1).2
  have hR2 := Real.sqrt_pos.2 (feasible_abs_a_lt_1 hf 2).2
  set R0 := Real.sqrt (1 - (a 0) ^ 2); set R1 := Real.sqrt (1 - (a 1) ^ 2); set R2 := Real.sqrt (1 - (a 2) ^ 2)
  set O0 := 1 - a 0 * a 0; set O1 := 1 - a 1 * a 1; set O2 := 1 - a 2 * a 2
  set sr0 := a 0 * a 1; set sr1 := a 0 * a 2; set sr2 := a 1 * a 2
  set dr0 := sevenCut - sr0; set dr1 := sevenCut - sr1; set dr2 := sevenCut - sr2
  set C0 := dr0 / (R0 * R1); set C1 := dr1 / (R0 * R2); set C2 := dr2 / (R1 * R2)
  have hO0 : 0 < O0 ∧ R0 * R0 = O0 := ⟨by nlinarith [sq_nonneg (a 0), (feasible_abs_a_lt_1 hf 0).2], by have hsq := Real.mul_self_sqrt (feasible_abs_a_lt_1 hf 0).2.le; dsimp [R0, O0]; linarith [show (a 0)^2 = a 0 * a 0 by ring]⟩
  have hO1 : 0 < O1 ∧ R1 * R1 = O1 := ⟨by nlinarith [sq_nonneg (a 1), (feasible_abs_a_lt_1 hf 1).2], by have hsq := Real.mul_self_sqrt (feasible_abs_a_lt_1 hf 1).2.le; dsimp [R1, O1]; linarith [show (a 1)^2 = a 1 * a 1 by ring]⟩
  have hO2 : 0 < O2 ∧ R2 * R2 = O2 := ⟨by nlinarith [sq_nonneg (a 2), (feasible_abs_a_lt_1 hf 2).2], by have hsq := Real.mul_self_sqrt (feasible_abs_a_lt_1 hf 2).2.le; dsimp [R2, O2]; linarith [show (a 2)^2 = a 2 * a 2 by ring]⟩
  have hiv_r0 := inIV_sqrt (by simpa [sq] using inIV_sub inIV_S (inIV_sq ha.1)) (feasible_abs_a_lt_1 hf 0).2.le
  have hiv_r1 := inIV_sqrt (by simpa [sq] using inIV_sub inIV_S (inIV_sq ha.2.1)) (feasible_abs_a_lt_1 hf 1).2.le
  have hiv_r2 := inIV_sqrt (by simpa [sq] using inIV_sub inIV_S (inIV_sq ha.2.2)) (feasible_abs_a_lt_1 hf 2).2.le
  have hiv_o0 := inIV_sub inIV_S (inIV_sq ha.1); have hiv_o1 := inIV_sub inIV_S (inIV_sq ha.2.1); have hiv_o2 := inIV_sub inIV_S (inIV_sq ha.2.2)
  have hiv_d0 := inIV_sub inIV_Q (inIV_mul ha.1 ha.2.1); have hiv_d1 := inIV_sub inIV_Q (inIV_mul ha.1 ha.2.2); have hiv_d2 := inIV_sub inIV_Q (inIV_mul ha.2.1 ha.2.2)
  have hiv_c0 := inIV_divPos hiv_d0 (inIV_mul hiv_r0 hiv_r1) hp0; have hiv_c1 := inIV_divPos hiv_d1 (inIV_mul hiv_r0 hiv_r2) hp1; have hiv_c2 := inIV_divPos hiv_d2 (inIV_mul hiv_r1 hiv_r2) hp2
  have hC_bnd : (|g 0| ≤ C0 ∧ C0 ≤ 1) ∧ (|g 1| ≤ C1 ∧ C1 ≤ 1) ∧ (|g 2| ≤ C2 ∧ C2 ≤ 1) := by
    have aux : ∀ {e : Fin 3} {c_iv : IV} {P dr : ℝ}, 0 < P → |g e| * P = d e → a (i1 e) * a (i2 e) + d e ≤ sevenCut →
        dr = sevenCut - a (i1 e) * a (i2 e) → InIV c_iv (dr / P) → c_iv.h ≤ S_val → |g e| ≤ dr / P ∧ dr / P ≤ 1 := fun hP hg_e hcap hdr hciv hch =>
      ⟨(le_div_iff₀ hP).2 (by linarith), le_of_mul_le_mul_left (by rw [mul_one]; exact le_trans hciv.2 (Int.cast_le.2 hch)) hs⟩
    exact ⟨aux (mul_pos hR0 hR1) (by simpa [i1, i2] using hf.g_abs 0) (by simpa [i1, i2] using hf.capD 0) rfl hiv_c0 hc0h,
      aux (mul_pos hR0 hR2) (by simpa [i1, i2] using hf.g_abs 1) (by simpa [i1, i2] using hf.capD 1) rfl hiv_c1 hc1h,
      aux (mul_pos hR1 hR2) (by simpa [i1, i2] using hf.g_abs 2) (by simpa [i1, i2] using hf.capD 2) rfl hiv_c2 hc2h⟩
  have hC0_abs : |C0| ≤ 1 := abs_le.2 ⟨by linarith [abs_nonneg (g 0), hC_bnd.1.1], hC_bnd.1.2⟩
  have hC1_abs : |C1| ≤ 1 := abs_le.2 ⟨by linarith [abs_nonneg (g 1), hC_bnd.2.1.1], hC_bnd.2.1.2⟩
  have hC2_abs : |C2| ≤ 1 := abs_le.2 ⟨by linarith [abs_nonneg (g 2), hC_bnd.2.2.1], hC_bnd.2.2.2⟩
  have hgd1 : 1 - g 1 ^ 2 - g 0 ^ 2 - g 2 ^ 2 + 2 * g 1 * g 0 * g 2 = 0 := by linarith [hf.g_det]
  have hgd2 : 1 - g 2 ^ 2 - g 0 ^ 2 - g 1 ^ 2 + 2 * g 2 * g 0 * g 1 = 0 := by linarith [hf.g_det]
  have hce0 : (phiEdgeJ2R 0 act0).v a ≤ cosh5Real (d 0) := by
    by_cases h0 : act0 = true
    · have ha0' : phiEdgeActive b (midBox b) 0 = true := ha0 ▸ h0
      have hpt := phiEdgeActive_b ha0'; have hl := phiEdgeActive_l ha0'
      simp only [h0, phiEdgeJ2R, phiEdgeJ2RCore, j2rChain, j2rMul, j2rSub, j2rConst, j2rVar, div_eq_mul_inv, ↓reduceIte]
      simpa [O0, O1, O2, sr0, sr1, sr2, dr0, dr1, dr2, one_div, div_eq_mul_inv] using phiEdgeCore_cosh_le hiv_o0 hiv_o1 hiv_o2 hiv_d1 hiv_d2
        (by simpa [phiEdgeRadA, ↓reduceIte] using hpt.1) (by simpa [phiEdgeRadB, ↓reduceIte] using hpt.2) hok_o2
        (by simpa [phiEdgeVal, phiEdgeRadA, phiEdgeRadB, ↓reduceIte] using hl)
        hR0 hR1 hR2 hO0.2 hO1.2 hO2.2
        (by dsimp [C1, sr1, dr1]; field_simp [(mul_pos hR0 hR2).ne'])
        (by dsimp [C2, sr2, dr2]; field_simp [(mul_pos hR1 hR2).ne'])
        hC1_abs hC2_abs
        (planar_delta_lower hf.g_det hC_bnd.2.1.1 hC_bnd.2.2.1 hC_bnd.2.1.2 hC_bnd.2.2.2)
        (by simpa [i1, i2] using hf.g_abs 0)
    · have hbf := Bool.eq_false_iff.2 h0
      rw [hbf]; simp only [phiEdgeJ2R, Bool.not_false, ↓reduceIte, j2rConst]
      have hc0 : cosh5Real 0 = 1 := by unfold cosh5Real; simp [Finset.sum_range_succ]
      exact hc0.symm.le.trans (cosh5Real_mono le_rfl (hf.d_nn 0))
  have hce1 : (phiEdgeJ2R 1 act1).v a ≤ cosh5Real (d 1) := by
    by_cases h1 : act1 = true
    · have ha1' : phiEdgeActive b (midBox b) 1 = true := ha1 ▸ h1
      have hpt := phiEdgeActive_b ha1'; have hl := phiEdgeActive_l ha1'
      simp only [h1, phiEdgeJ2R, phiEdgeJ2RCore, j2rChain, j2rMul, j2rSub, j2rConst, j2rVar, div_eq_mul_inv, ↓reduceIte]
      simpa [O0, O1, O2, sr0, sr1, sr2, dr0, dr1, dr2, one_div, div_eq_mul_inv] using phiEdgeCore_cosh_le hiv_o0 hiv_o2 hiv_o1 hiv_d0 hiv_d2
        (by simpa [phiEdgeRadA, ↓reduceIte] using hpt.1) (by simpa [phiEdgeRadB, ↓reduceIte] using hpt.2) hok_o1
        (by simpa [phiEdgeVal, phiEdgeRadA, phiEdgeRadB, ↓reduceIte] using hl)
        hR0 hR2 hR1 hO0.2 hO2.2 hO1.2
        (by dsimp [C0, sr0, dr0]; field_simp [(mul_pos hR0 hR1).ne'])
        (by dsimp [C2, sr2, dr2]; field_simp [(mul_pos hR1 hR2).ne'])
        hC0_abs hC2_abs
        (planar_delta_lower hgd1 hC_bnd.1.1 hC_bnd.2.2.1 hC_bnd.1.2 hC_bnd.2.2.2)
        (by simpa [i1, i2] using hf.g_abs 1)
    · have hbf := Bool.eq_false_iff.2 h1
      rw [hbf]; simp only [phiEdgeJ2R, Bool.not_false, ↓reduceIte, j2rConst]
      have hc0 : cosh5Real 0 = 1 := by unfold cosh5Real; simp [Finset.sum_range_succ]
      exact hc0.symm.le.trans (cosh5Real_mono le_rfl (hf.d_nn 1))
  have hce2 : (phiEdgeJ2R 2 act2).v a ≤ cosh5Real (d 2) := by
    by_cases h2 : act2 = true
    · have ha2' : phiEdgeActive b (midBox b) 2 = true := ha2 ▸ h2
      have hpt := phiEdgeActive_b ha2'; have hl := phiEdgeActive_l ha2'
      simp only [h2, phiEdgeJ2R, phiEdgeJ2RCore, j2rChain, j2rMul, j2rSub, j2rConst, j2rVar, div_eq_mul_inv]
      simpa [O0, O1, O2, sr0, sr1, sr2, dr0, dr1, dr2, one_div, div_eq_mul_inv] using phiEdgeCore_cosh_le hiv_o1 hiv_o2 hiv_o0 hiv_d0 hiv_d1
        (by simpa [phiEdgeRadA, ↓reduceIte] using hpt.1) (by simpa [phiEdgeRadB, ↓reduceIte] using hpt.2) hok_o0
        (by simpa [phiEdgeVal, phiEdgeRadA, phiEdgeRadB, ↓reduceIte] using hl)
        hR1 hR2 hR0 hO1.2 hO2.2 hO0.2
        (by dsimp [C0, sr0, dr0]; field_simp [(mul_pos hR0 hR1).ne'])
        (by dsimp [C1, sr1, dr1]; field_simp [(mul_pos hR0 hR2).ne'])
        hC0_abs hC1_abs
        (planar_delta_lower hgd2 hC_bnd.1.1 hC_bnd.2.1.1 hC_bnd.1.2 hC_bnd.2.1.2)
        (by simpa [i1, i2] using hf.g_abs 2)
    · have hbf := Bool.eq_false_iff.2 h2
      rw [hbf]; simp only [phiEdgeJ2R, Bool.not_false, ↓reduceIte, j2rConst]
      have hc0 : cosh5Real 0 = 1 := by unfold cosh5Real; simp [Finset.sum_range_succ]
      exact hc0.symm.le.trans (cosh5Real_mono le_rfl (hf.d_nn 2))
  have hsr0 : |sr0| ≤ 1 := by simpa [i1, i2, sr0] using (hao.2 0).1
  have hsr1 : |sr1| ≤ 1 := by simpa [i1, i2, sr1] using (hao.2 1).1
  have hsr2 : |sr2| ≤ 1 := by simpa [i1, i2, sr2] using (hao.2 2).1
  have hp0_nn : 0 ≤ p11Real sr0 := hp11_nonneg_abs hsr0
  have hp1_nn : 0 ≤ p11Real sr1 := hp11_nonneg_abs hsr1
  have hp2_nn : 0 ≤ p11Real sr2 := hp11_nonneg_abs hsr2
  have he0_low := edge_poly_lower hsr0 (hao.2 0).2
  have he1_low := edge_poly_lower hsr1 (hao.2 1).2
  have he2_low := edge_poly_lower hsr2 (hao.2 2).2
  have hm0 := mul_le_mul_of_nonneg_left hce0 (mul_nonneg zero_le_four hp0_nn)
  have hm1 := mul_le_mul_of_nonneg_left hce1 (mul_nonneg zero_le_four hp1_nn)
  have hm2 := mul_le_mul_of_nonneg_left hce2 (mul_nonneg zero_le_four hp2_nn)
  have hv_low := vertex_poly_lower hao.1
  have hphi_eq := phiJ2R_v_eq act0 act1 act2 a
  exact checkPhi_combine_energy rfl rfl rfl hphi_eq hv_low he0_low he1_low he2_low hm0 hm1 hm2

lemma checkPhi_sound {b : Box3} {lam0 lam1 : ℤ} (hb : checkPhi b lam0 lam1 = true)
    {a d g : Fin 3 → ℝ} (ha : InBox b a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d := by
  have hs := S_posR; have hne := hs.ne'
  unfold checkPhi at hb
  set m := midBox b
  set act0 := phiEdgeActive b m 0; set act1 := phiEdgeActive b m 1; set act2 := phiEdgeActive b m 2
  simp only [Bool.and_eq_true] at hb
  rcases hb with ⟨⟨⟨hok, hgb⟩, hgm⟩, htay⟩
  have hm_inBox : InBox m (midPt b) := ⟨by simp [InIV, m, midBox, midPt, mul_div_cancel₀ _ hne],
    by simp [InIV, m, midBox, midPt, mul_div_cancel₀ _ hne], by simp [InIV, m, midBox, midPt, mul_div_cancel₀ _ hne]⟩
  have hJ2 := checkPhi_hJ2 hgb (fun h => phiEdgeActive_b (show phiEdgeActive b m 0 = true from h))
    (fun h => phiEdgeActive_b (show phiEdgeActive b m 1 = true from h))
    (fun h => phiEdgeActive_b (show phiEdgeActive b m 2 = true from h))
  have hmid := checkPhi_inJ2 hgm (fun h => phiEdgeActive_m (show phiEdgeActive b m 0 = true from h))
    (fun h => phiEdgeActive_m (show phiEdgeActive b m 1 = true from h))
    (fun h => phiEdgeActive_m (show phiEdgeActive b m 2 = true from h)) hm_inBox
  have hbox : ∀ x ∈ BoxSet b, InJ2 (buildPhiJ2 b act0 act1 act2) (phiJ2R act0 act1 act2) x :=
    fun x hx => checkPhi_inJ2 hgb (fun h => phiEdgeActive_b (show phiEdgeActive b m 0 = true from h))
      (fun h => phiEdgeActive_b (show phiEdgeActive b m 1 = true from h))
      (fun h => phiEdgeActive_b (show phiEdgeActive b m 2 = true from h)) hx
  have ht := evalTaylorCheck_sound hJ2 hmid hbox htay ha hf.ord
  have hphi_le := checkPhi_hphi_le rfl rfl rfl hok ha hf
  have hT := T_hi_ge
  have : (S_val : ℝ) * sevenBudget < (S_val : ℝ) * trueEnergy a d := by
    calc (S_val : ℝ) * sevenBudget ≤ T_iv.h := hT
      _ < (S_val : ℝ) * (phiJ2R act0 act1 act2).v a - (ERR_V : ℝ) := ht
      _ = (S_val : ℝ) * ((phiJ2R act0 act1 act2).v a - (ERR_V : ℝ) / S_val) := by field_simp [hne]
      _ ≤ (S_val : ℝ) * trueEnergy a d := mul_le_mul_of_nonneg_left hphi_le hs.le
  exact lt_of_mul_lt_mul_left this hs.le

inductive LTree where
  | leaf (mode : Nat) (lam0 lam1 : ℤ)
  | node (v : Nat) (m : ℤ) (l r : LTree)

def checkLeaf (b : Box3) (mode : Nat) (lam0 lam1 : ℤ) : Bool :=
  if mode = 1 then checkPlan b
  else if mode = 2 then checkDet b lam0 lam1
  else checkPhi b lam0 lam1

def checkLTree (b : Box3) : LTree → Bool
  | .leaf mode lam0 lam1 => checkLeaf b mode lam0 lam1
  | .node v m l r => checkLTree (setHi b v m) l && checkLTree (setLo b v m) r

lemma checkLeaf_sound {b : Box3} {mode : Nat} {lam0 lam1 : ℤ} (h : checkLeaf b mode lam0 lam1 = true)
    {a d g : Fin 3 → ℝ} (ha : InBox b a) (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d := by
  unfold checkLeaf at h
  split_ifs at h with h1 h2
  · exact False.elim (checkPlan_sound h ha hf)
  · exact checkDet_sound h ha hf
  · exact checkPhi_sound h ha hf

lemma checkLTree_sound_aux : ∀ (t : LTree) {b : Box3}, checkLTree b t = true →
    ∀ {a d g : Fin 3 → ℝ}, InBox b a → Feasible a d g → sevenBudget < trueEnergy a d
  | .leaf mode lam0 lam1, b, ht, a, d, g, ha, hf => checkLeaf_sound ht ha hf
  | .node v m l r, b, ht, a, d, g, ha, hf => by
    unfold checkLTree at ht
    simp only [Bool.and_eq_true] at ht
    rcases inBox_split ha v m with hl | hr
    · exact checkLTree_sound_aux l ht.1 hl hf
    · exact checkLTree_sound_aux r ht.2 hr hf

lemma checkLTree_sound {t : LTree} (ht : checkLTree rootBox t = true)
    {a d g : Fin 3 → ℝ} (hf : Feasible a d g) : sevenBudget < trueEnergy a d :=
  checkLTree_sound_aux t ht (inBox_root hf.capA) hf

end Sphere.Work.M630
