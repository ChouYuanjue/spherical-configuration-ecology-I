import SphereTasks.Part6
import SphereTasks.Common
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

def S_nat : ℕ := 17592186044416
def S_val : ℤ := 17592186044416
def KS_val : ℤ := 4294967296

lemma S_posZ : (0 : ℤ) < S_val := by decide
lemma S_posR : (0 : ℝ) < S_val := by unfold S_val; norm_num
lemma S_nat_eq : (S_nat : ℝ) = (S_val : ℝ) := by unfold S_nat S_val; norm_num
lemma KS_posR : (0 : ℝ) < KS_val := by unfold KS_val; norm_num

def fdivLo (a b : ℤ) : ℤ := a / b
def fdivHi (a b : ℤ) : ℤ := -((-a) / b)

structure IV where
  l : ℤ
  h : ℤ
  deriving DecidableEq, Repr

def ivC (c : ℤ) : IV := ⟨c, c⟩
def ivAdd (a b : IV) : IV := ⟨a.l + b.l, a.h + b.h⟩
def ivSub (a b : IV) : IV := ⟨a.l - b.h, a.h - b.l⟩
def ivNeg (a : IV) : IV := ⟨-a.h, -a.l⟩
def ivClamp (a : IV) (lo hi : ℤ) : IV := ⟨max lo a.l, min hi a.h⟩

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

lemma inIV_clamp {a : IV} {lo hi : ℤ} {x : ℝ} (hx : InIV a x)
    (hlo : (lo : ℝ) ≤ (S_val : ℝ) * x) (hhi : (S_val : ℝ) * x ≤ (hi : ℝ)) :
    InIV (ivClamp a lo hi) x := by
  unfold InIV ivClamp; dsimp only; push_cast
  exact ⟨max_le hlo hx.1, le_min hhi hx.2⟩

lemma inIV_add {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) : InIV (ivAdd a b) (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp [ivAdd] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma inIV_sub {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) : InIV (ivSub a b) (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp [ivSub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma inIV_neg {a : IV} {x : ℝ} (hx : InIV a x) : InIV (ivNeg a) (-x) := by
  refine ⟨?_, ?_⟩ <;> simp [ivNeg] <;> linarith [hx.1, hx.2]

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

lemma inIV_divConst {a : IV} {x : ℝ} {k : ℤ} (hk : 0 < k) (hx : InIV a x) :
    InIV (ivDivPos a (ivC (k * S_val))) (x / (k : ℝ)) := by
  have hb : InIV (ivC (k * S_val)) (k : ℝ) := by refine ⟨?_, ?_⟩ <;> simp [ivC, mul_comm]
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
      have hx0' : x ≤ 0 := by by_contra hxpos; push Not at hxpos; linarith [mul_pos hs hxpos, hx.2]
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
      nlinarith [hsq, show (0 : ℝ) ≤ (ivSqrtHi (a.h.toNat * S_nat) : ℤ) by positivity]

def PI_IV : IV := ⟨55267482437722, 55267482437723⟩
def Q_IV : IV := ⟨fdivLo (222001 * S_val) 1000000, fdivHi (222001 * S_val) 1000000⟩
def T_IV : IV := ⟨fdivLo (395959 * S_val) 10000, fdivHi (395959 * S_val) 10000⟩

lemma inIV_PI : InIV PI_IV Real.pi := by
  have hlo : (PI_IV.l : ℝ) / S_val < (3.14159265358979323846 : ℝ) := by unfold PI_IV S_val; norm_num
  have hhi : (3.14159265358979323847 : ℝ) < (PI_IV.h : ℝ) / S_val := by unfold PI_IV S_val; norm_num
  have h1 : (PI_IV.l : ℝ) / S_val ≤ Real.pi := le_of_lt (lt_trans hlo Real.pi_gt_d20)
  have h2 : Real.pi ≤ (PI_IV.h : ℝ) / S_val := le_of_lt (lt_trans Real.pi_lt_d20 hhi)
  have hS := S_posR
  exact ⟨by have := (div_le_iff₀ hS).mp h1; linarith, by have := (le_div_iff₀ hS).mp h2; linarith⟩

lemma inIV_Q : InIV Q_IV sevenCut := by
  unfold InIV Q_IV fdivLo fdivHi S_val sevenCut; constructor <;> norm_num

lemma sevenBudget_le_T : (S_val : ℝ) * sevenBudget ≤ (T_IV.h : ℝ) := by
  unfold T_IV fdivHi S_val sevenBudget; norm_num

def fhHorner (x : IV) : ℕ → ℕ → IV
  | 0, _ => ivC S_val
  | n + 1, k => ivAdd (ivC S_val) (ivDivPos (ivMul x (fhHorner x n (k + 1))) (ivC ((2 * (k : ℤ)) * S_val)))

noncomputable def fhHornerR (t : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, k => 1 + t * fhHornerR t n (k + 1) / (2 * (k : ℝ))

lemma inIV_fhHorner {x : IV} {t : ℝ} (hx : InIV x t) (n k : ℕ) (hk : 0 < k) :
    InIV (fhHorner x n k) (fhHornerR t n k) := by
  induction n generalizing k with
  | zero => exact inIV_S
  | succ n ih =>
    unfold fhHorner fhHornerR
    apply inIV_add inIV_S
    have hnext := ih (k + 1) (Nat.succ_pos k)
    have hkZ : (0 : ℤ) < 2 * (k : ℤ) := by nlinarith
    simpa [Int.cast_natCast, Int.cast_mul] using inIV_divConst hkZ (inIV_mul hx hnext)

noncomputable def expHalfSum (n : ℕ) (t : ℝ) : ℝ := ∑ m ∈ Finset.range n, (t / 2) ^ m / (m.factorial : ℝ)

lemma fhHornerR_11 (t : ℝ) : fhHornerR t 11 1 = expHalfSum 12 t := by
  simp [fhHornerR, expHalfSum, Finset.sum_range_succ, Nat.factorial]; ring

lemma p11_bound {t : ℝ} (ht : |t| ≤ 1) :
    |softSeven t - 2 * expHalfSum 12 t| ≤ (40 : ℝ) / (S_val : ℝ) := by
  have hx : |t / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith
  have hb := Real.exp_bound hx (by decide : 0 < 12)
  have hp : softSeven t - 2 * expHalfSum 12 t =
      2 * (Real.exp (t / 2) - ∑ m ∈ Finset.range 12, (t / 2) ^ m / (m.factorial : ℝ)) := by
    unfold softSeven expHalfSum; ring
  rw [hp, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have hpow : |t / 2| ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := by
    apply pow_le_pow_left₀ (abs_nonneg _); rw [abs_div, abs_two]; linarith
  have hfac : (12 : ℕ).succ / ((12 : ℕ).factorial * (12 : ℝ)) > 0 := by positivity
  calc 2 * |Real.exp (t / 2) - ∑ m ∈ Finset.range 12, (t / 2) ^ m / (m.factorial : ℝ)|
      ≤ 2 * (|t / 2| ^ 12 * ((12 : ℕ).succ / ((12 : ℕ).factorial * (12 : ℝ)))) := by linarith
    _ ≤ 2 * ((1 / 2 : ℝ) ^ 12 * ((12 : ℕ).succ / ((12 : ℕ).factorial * (12 : ℝ)))) := by gcongr
    _ ≤ (40 : ℝ) / (S_val : ℝ) := by unfold S_val; norm_num [Nat.factorial]

def fh (t : IV) : IV :=
  let t' := ivClamp t (-S_val) S_val
  if t'.l > t'.h then ⟨0, 0⟩
  else
    let p := fhHorner t' 11 1
    ⟨2 * p.l - 40, 2 * p.h + 40⟩

lemma inIV_fh {t : IV} {x : ℝ} (ht : InIV t x) (hx : |x| ≤ 1) : InIV (fh t) (softSeven x) := by
  have hax := abs_le.1 hx
  have hlo : (-S_val : ℝ) ≤ (S_val : ℝ) * x :=
    calc (-S_val : ℝ) = (S_val : ℝ) * (-1) := by ring
      _ ≤ (S_val : ℝ) * x := mul_le_mul_of_nonneg_left hax.1 S_posR.le
  have hhi : (S_val : ℝ) * x ≤ (S_val : ℝ) :=
    calc (S_val : ℝ) * x ≤ (S_val : ℝ) * 1 := mul_le_mul_of_nonneg_left hax.2 S_posR.le
      _ = (S_val : ℝ) := mul_one _
  have hc := inIV_clamp ht (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  have hle : (ivClamp t (-S_val) S_val).l ≤ (ivClamp t (-S_val) S_val).h := by
    exact_mod_cast le_trans hc.1 hc.2
  have hp := inIV_fhHorner hc 11 1 (by decide)
  rw [fhHornerR_11] at hp
  have hb := abs_sub_le_iff.1 (p11_bound hx)
  have hS := S_posR
  have h2p := inIV_add hp hp
  unfold fh; dsimp only; rw [ite_eq_right_iff.mpr fun h => absurd hle (not_le.mpr h)]
  have hsm : (S_val : ℝ) * (40 / (S_val : ℝ)) = 40 := by field_simp [hS.ne']
  have hm1 : 2 * ((S_val : ℝ) * expHalfSum 12 x) - 40 ≤ (S_val : ℝ) * softSeven x := by
    have hm := mul_le_mul_of_nonneg_left (by linarith [hb.2]) hS.le
    nlinarith [hm, hsm]
  have hm2 : (S_val : ℝ) * softSeven x ≤ 2 * ((S_val : ℝ) * expHalfSum 12 x) + 40 := by
    have hm := mul_le_mul_of_nonneg_left (by linarith [hb.1]) hS.le
    nlinarith [hm, hsm]
  refine ⟨?_, ?_⟩ <;> dsimp only [InIV, ivAdd] at h2p ⊢ <;> push_cast at h2p ⊢ <;> linarith [h2p.1, h2p.2, hm1, hm2]

noncomputable def evenCos (k : ℕ) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * y ^ (2 * i) / ((2 * i).factorial : ℝ)

noncomputable def oddSin (k : ℕ) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * y ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)

private lemma evenCos_zero (k : ℕ) : evenCos (k + 1) 0 = 1 := by
  induction k with
  | zero => simp [evenCos]
  | succ k ih =>
    unfold evenCos at ih ⊢
    rw [Finset.sum_range_succ, ih]; simp

private lemma oddSin_zero (k : ℕ) : oddSin k 0 = 0 := by
  induction k with
  | zero => simp [oddSin]
  | succ k ih =>
    unfold oddSin at ih ⊢
    rw [Finset.sum_range_succ, ih]; simp

private lemma hasDerivAt_evenCos_term (i : ℕ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ (i + 1) * t ^ (2 * (i + 1)) / (((2 * (i + 1)).factorial : ℕ) : ℝ))
      (-((-1 : ℝ) ^ i * y ^ (2 * i + 1) / (((2 * i + 1).factorial : ℕ) : ℝ))) y := by
  have hp : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ (i + 1) * t ^ (2 * i + 2) / (((2 * i + 2).factorial : ℕ) : ℝ))
      ((-1 : ℝ) ^ (i + 1) * (((2 * i + 2 : ℕ) : ℝ) * y ^ (2 * i + 1)) / (((2 * i + 2).factorial : ℕ) : ℝ)) y :=
    ((hasDerivAt_pow (2 * i + 2) y).const_mul ((-1 : ℝ) ^ (i + 1))).div_const _
  have hfun : (fun t : ℝ => (-1 : ℝ) ^ (i + 1) * t ^ (2 * (i + 1)) / (((2 * (i + 1)).factorial : ℕ) : ℝ)) =
      fun t : ℝ => (-1 : ℝ) ^ (i + 1) * t ^ (2 * i + 2) / (((2 * i + 2).factorial : ℕ) : ℝ) := by
    simp only [mul_add, mul_one]
  rw [hfun]
  convert hp using 1
  have hfac : ((2 * i + 2).factorial : ℝ) = ((2 * i + 2 : ℕ) : ℝ) * ((2 * i + 1).factorial : ℝ) := by
    rw [show 2 * i + 2 = (2 * i + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hc1 : ((2 * i + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc2 : ((2 * i + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [pow_succ, hfac]; field_simp; ring

private lemma hasDerivAt_oddSin_term (i : ℕ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ i * t ^ (2 * i + 1) / (((2 * i + 1).factorial : ℕ) : ℝ))
      ((-1 : ℝ) ^ i * y ^ (2 * i) / (((2 * i).factorial : ℕ) : ℝ)) y := by
  have hp : HasDerivAt (fun t : ℝ => t ^ (2 * i + 1)) (((2 * i + 1 : ℕ) : ℝ) * y ^ (2 * i)) y := by
    simpa using hasDerivAt_pow (2 * i + 1) y
  convert ((hp.const_mul ((-1 : ℝ) ^ i)).div_const (((2 * i + 1).factorial : ℕ) : ℝ)) using 1
  have hfac : ((2 * i + 1).factorial : ℝ) = ((2 * i + 1 : ℕ) : ℝ) * ((2 * i).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hc1 : ((2 * i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc2 : ((2 * i).factorial : ℝ) ≠ 0 := by positivity
  rw [hfac]; field_simp

private lemma hasDerivAt_evenCos (k : ℕ) (y : ℝ) :
    HasDerivAt (evenCos (k + 1)) (-oddSin k y) y := by
  induction k with
  | zero =>
    have h1 : evenCos (0 + 1) = fun _ => (1 : ℝ) := by ext t; simp [evenCos]
    have h2 : -oddSin 0 y = (0 : ℝ) := by simp [oddSin]
    rw [h1, h2]; exact hasDerivAt_const y (1 : ℝ)
  | succ k ih =>
    have hsplit : evenCos (k + 2) = fun t => evenCos (k + 1) t +
        (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / (((2 * (k + 1)).factorial : ℕ) : ℝ) := by
      ext t; exact Finset.sum_range_succ _ (k + 1)
    rw [hsplit]
    convert ih.add (hasDerivAt_evenCos_term k y) using 1
    unfold oddSin; rw [Finset.sum_range_succ]; ring

private lemma hasDerivAt_oddSin (k : ℕ) (y : ℝ) :
    HasDerivAt (oddSin k) (evenCos k y) y := by
  induction k with
  | zero =>
    have h1 : oddSin 0 = fun _ => (0 : ℝ) := by ext t; simp [oddSin]
    have h2 : evenCos 0 y = (0 : ℝ) := by simp [evenCos]
    rw [h1, h2]; exact hasDerivAt_const y (0 : ℝ)
  | succ k ih =>
    have hsplit : oddSin (k + 1) = fun t => oddSin k t +
        (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (((2 * k + 1).factorial : ℕ) : ℝ) := by
      ext t; exact Finset.sum_range_succ _ k
    rw [hsplit]
    convert ih.add (hasDerivAt_oddSin_term k y) using 1
    unfold evenCos; rw [Finset.sum_range_succ]

private lemma mono_diff {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t ≥ 0, 0 ≤ g t)
    (hf0 : f 0 = 0) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ f y := by
  have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hf t).deriv]; rw [interior_Ici] at ht; exact hg t (le_of_lt ht))
  simpa [hf0] using hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy

private lemma taylor_trig_sandwich (n : ℕ) :
    (∀ y ≥ 0, Real.cos y ≤ evenCos (2 * n + 1) y) ∧
    (∀ y ≥ 0, Real.sin y ≤ oddSin (2 * n + 1) y) ∧
    (∀ y ≥ 0, evenCos (2 * n + 2) y ≤ Real.cos y) ∧
    (∀ y ≥ 0, oddSin (2 * n + 2) y ≤ Real.sin y) := by
  induction n with
  | zero =>
    have hC1 : ∀ y ≥ 0, Real.cos y ≤ evenCos 1 y := fun y _ => by
      simpa [evenCos] using Real.cos_le_one y
    have hS1 : ∀ y ≥ 0, Real.sin y ≤ oddSin 1 y := fun y hy => by
      have h := mono_diff (fun t => (hasDerivAt_oddSin 1 t).sub (Real.hasDerivAt_sin t))
        (fun t ht => by show 0 ≤ evenCos 1 t - Real.cos t; linarith [hC1 t ht])
        (by simp [oddSin]) hy
      exact sub_nonneg.mp h
    have hC2 : ∀ y ≥ 0, evenCos 2 y ≤ Real.cos y := fun y hy => by
      have h := mono_diff (fun t => (Real.hasDerivAt_cos t).sub (hasDerivAt_evenCos 1 t))
        (fun t ht => by show 0 ≤ -Real.sin t - -oddSin 1 t; linarith [hS1 t ht])
        (by show Real.cos 0 - evenCos 2 0 = 0; rw [Real.cos_zero, evenCos_zero 1]; ring) hy
      exact sub_nonneg.mp h
    have hS2 : ∀ y ≥ 0, oddSin 2 y ≤ Real.sin y := fun y hy => by
      have h := mono_diff (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_oddSin 2 t))
        (fun t ht => by show 0 ≤ Real.cos t - evenCos 2 t; linarith [hC2 t ht])
        (by simp [oddSin]) hy
      exact sub_nonneg.mp h
    exact ⟨hC1, hS1, hC2, hS2⟩
  | succ n ih =>
    rcases ih with ⟨_, _, _, hS_lo⟩
    have hC1 : ∀ y ≥ 0, Real.cos y ≤ evenCos (2 * (n + 1) + 1) y := fun y hy => by
      have h := mono_diff (fun t => (hasDerivAt_evenCos (2 * n + 2) t).sub (Real.hasDerivAt_cos t))
        (fun t ht => by show 0 ≤ -oddSin (2 * n + 2) t - -Real.sin t; linarith [hS_lo t ht])
        (by show evenCos (2 * n + 3) 0 - Real.cos 0 = 0
            rw [show 2 * n + 3 = (2 * n + 2) + 1 by omega, evenCos_zero, Real.cos_zero, sub_self]) hy
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
      exact sub_nonneg.mp h
    have hS1 : ∀ y ≥ 0, Real.sin y ≤ oddSin (2 * (n + 1) + 1) y := fun y hy => by
      have h := mono_diff (fun t => (hasDerivAt_oddSin (2 * n + 3) t).sub (Real.hasDerivAt_sin t))
        (fun t ht => by
          show 0 ≤ evenCos (2 * n + 3) t - Real.cos t
          rw [← show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
          linarith [hC1 t ht])
        (by show oddSin (2 * n + 3) 0 - Real.sin 0 = 0; rw [oddSin_zero, Real.sin_zero, sub_self]) hy
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
      exact sub_nonneg.mp h
    have hC2 : ∀ y ≥ 0, evenCos (2 * (n + 1) + 2) y ≤ Real.cos y := fun y hy => by
      have h := mono_diff (fun t => (Real.hasDerivAt_cos t).sub (hasDerivAt_evenCos (2 * n + 3) t))
        (fun t ht => by
          show 0 ≤ -Real.sin t - -oddSin (2 * n + 3) t
          rw [← show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
          linarith [hS1 t ht])
        (by show Real.cos 0 - evenCos (2 * n + 4) 0 = 0
            rw [Real.cos_zero, show 2 * n + 4 = (2 * n + 3) + 1 by omega, evenCos_zero, sub_self]) hy
      rw [show 2 * (n + 1) + 2 = 2 * n + 4 by omega]
      exact sub_nonneg.mp h
    have hS2 : ∀ y ≥ 0, oddSin (2 * (n + 1) + 2) y ≤ Real.sin y := fun y hy => by
      have h := mono_diff (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_oddSin (2 * n + 4) t))
        (fun t ht => by
          show 0 ≤ Real.cos t - evenCos (2 * n + 4) t
          rw [← show 2 * (n + 1) + 2 = 2 * n + 4 by omega]
          linarith [hC2 t ht])
        (by show Real.sin 0 - oddSin (2 * n + 4) 0 = 0; rw [Real.sin_zero, oddSin_zero, sub_self]) hy
      rw [show 2 * (n + 1) + 2 = 2 * n + 4 by omega]
      exact sub_nonneg.mp h
    exact ⟨hC1, hS1, hC2, hS2⟩

lemma cos_evenCos11_bound {y : ℝ} (hy0 : 0 ≤ y) (hy2 : y ≤ 2) :
    |Real.cos y - evenCos 11 y| ≤ (1 : ℝ) / (S_val : ℝ) := by
  have hup := (taylor_trig_sandwich 5).1 y hy0
  have hlo := (taylor_trig_sandwich 5).2.2.1 y hy0
  have hsplit : evenCos 12 y = evenCos 11 y - y ^ 22 / ((22 : ℕ).factorial : ℝ) := by
    unfold evenCos; rw [Finset.sum_range_succ]; norm_num; ring
  have hy22 : y ^ 22 ≤ (2 : ℝ) ^ 22 := pow_le_pow_left₀ hy0 hy2 22
  have hnum : (2 : ℝ) ^ 22 / ((22 : ℕ).factorial : ℝ) ≤ (1 : ℝ) / (S_val : ℝ) := by
    unfold S_val; norm_num [Nat.factorial]
  rw [hsplit] at hlo
  rw [abs_sub_le_iff]
  constructor
  · linarith
  · have hp : (0 : ℝ) < ((22 : ℕ).factorial : ℝ) := by positivity
    have h2 : y ^ 22 / ((22 : ℕ).factorial : ℝ) ≤ (1 : ℝ) / (S_val : ℝ) :=
      le_trans (div_le_div_of_nonneg_right hy22 hp.le) hnum
    linarith

def cosHorner (x2 : IV) : ℕ → ℕ → IV
  | 0, _ => ivC S_val
  | n + 1, k => ivSub (ivC S_val) (ivDivPos (ivMul x2 (cosHorner x2 n (k + 1))) (ivC (((2 * (k : ℤ)) * (2 * (k : ℤ) - 1)) * S_val)))

noncomputable def cosHornerR (y2 : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, k => 1 - y2 * cosHornerR y2 n (k + 1) / (((2 * k : ℤ) * (2 * k - 1) : ℤ) : ℝ)

lemma inIV_cosHorner {x2 : IV} {y2 : ℝ} (hx : InIV x2 y2) (n k : ℕ) (hk : 0 < k) :
    InIV (cosHorner x2 n k) (cosHornerR y2 n k) := by
  induction n generalizing k with
  | zero => exact inIV_S
  | succ n ih =>
    unfold cosHorner cosHornerR
    apply inIV_sub inIV_S
    have hkZ : (0 : ℤ) < (2 * (k : ℤ)) * (2 * (k : ℤ) - 1) := by nlinarith
    exact inIV_divConst hkZ (inIV_mul hx (ih (k + 1) (Nat.succ_pos k)))

lemma cosHornerR_10 (y : ℝ) : cosHornerR (y * y) 10 1 = evenCos 11 y := by
  simp [cosHornerR, evenCos, Finset.sum_range_succ, Nat.factorial]; ring

def cp_pt (x : ℤ) : IV :=
  let twoS := 2 * S_val
  let halfS := S_val / 2
  let r0 := x % twoS
  let r1 := if S_val < r0 then twoS - r0 else r0
  let neg := halfS < r1
  let r := if neg then S_val - r1 else r1
  let y := ivSq (ivMul PI_IV (ivC r))
  let p := cosHorner y 10 1
  let v := ivClamp ⟨p.l - 2, p.h + 2⟩ (-S_val) S_val
  if neg then ivNeg v else v

section
attribute [local irreducible] PI_IV cosHorner ivClamp ivNeg ivSq ivMul ivC

lemma inIV_cp_pt (x : ℤ) : InIV (cp_pt x) (Real.cos (Real.pi * ((x : ℝ) / S_val))) := by
  have hS := S_posR
  let twoS := 2 * S_val
  let halfS := S_val / 2
  let r0 := x % twoS
  let r1 := if S_val < r0 then twoS - r0 else r0
  let neg := halfS < r1
  let r := if neg then S_val - r1 else r1
  have hr0_nn : 0 ≤ r0 := Int.emod_nonneg x (by unfold twoS S_val; decide)
  have hr0_lt : r0 < twoS := Int.emod_lt_of_pos x (by unfold twoS S_val; decide)
  have hq : x = twoS * (x / twoS) + r0 := (Int.mul_ediv_add_emod x twoS).symm
  have hcos_mod : Real.cos (Real.pi * ((x : ℝ) / S_val)) = Real.cos (Real.pi * ((r0 : ℝ) / S_val)) := by
    have heq : Real.pi * ((x : ℝ) / S_val) = Real.pi * ((r0 : ℝ) / S_val) + ((x / twoS : ℤ) : ℝ) * (2 * Real.pi) := by
      have hqR : (x : ℝ) = 2 * (S_val : ℝ) * (x / twoS : ℤ) + r0 := by exact_mod_cast hq
      rw [hqR]; field_simp [hS.ne']; ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  have hcos_r1 : Real.cos (Real.pi * ((r0 : ℝ) / S_val)) = Real.cos (Real.pi * ((r1 : ℝ) / S_val)) := by
    dsimp only [r1]; split_ifs
    · have heq : Real.pi * ((r0 : ℝ) / S_val) = 2 * Real.pi - Real.pi * (((twoS - r0 : ℤ) : ℝ) / S_val) := by
        unfold twoS; push_cast; field_simp [hS.ne']; ring
      rw [heq, Real.cos_two_pi_sub]
    · rfl
  have hr1_nn : 0 ≤ r1 := by dsimp only [r1]; split_ifs <;> omega
  have hr1_le : r1 ≤ S_val := by dsimp only [r1]; unfold twoS at hr0_lt; split_ifs <;> omega
  have hcos_r : Real.cos (Real.pi * ((r1 : ℝ) / S_val)) =
      if neg then -Real.cos (Real.pi * ((r : ℝ) / S_val)) else Real.cos (Real.pi * ((r : ℝ) / S_val)) := by
    dsimp only [r, neg]; split_ifs
    · have heq : Real.pi * ((r1 : ℝ) / S_val) = Real.pi - Real.pi * (((S_val - r1 : ℤ) : ℝ) / S_val) := by
        push_cast; field_simp [hS.ne']; ring
      rw [heq, Real.cos_pi_sub]
    · rfl
  have hr_nn : 0 ≤ r := by dsimp only [r, neg]; split_ifs <;> omega
  have hr_le : r ≤ halfS := by dsimp only [r, neg]; unfold halfS S_val at *; split_ifs <;> omega
  let yy : ℝ := Real.pi * ((r : ℝ) / S_val)
  have hyy0 : 0 ≤ yy := mul_nonneg Real.pi_pos.le (div_nonneg (by exact_mod_cast hr_nn) hS.le)
  have hyy2 : yy ≤ 2 := by
    have hrS : (r : ℝ) / S_val ≤ 1 / 2 := by
      dsimp only [halfS] at hr_le; unfold S_val at hr_le ⊢
      have : (r : ℝ) ≤ 8796093022208 := by exact_mod_cast hr_le
      norm_num; linarith
    have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_d20]
    calc yy = Real.pi * ((r : ℝ) / S_val) := rfl
      _ ≤ 4 * (1 / 2) := mul_le_mul hpi hrS (div_nonneg (by exact_mod_cast hr_nn) hS.le) (by norm_num)
      _ = 2 := by norm_num
  have hir : InIV (ivC r) ((r : ℝ) / S_val) := inIV_c r ((r : ℝ) / S_val) (by field_simp [hS.ne'])
  have hiy2 : InIV (ivSq (ivMul PI_IV (ivC r))) (yy * yy) := inIV_sq (inIV_mul inIV_PI hir)
  have hp := inIV_cosHorner hiy2 10 1 (by decide)
  rw [cosHornerR_10 yy] at hp
  have hbd := abs_sub_le_iff.1 (cos_evenCos11_bound hyy0 hyy2)
  have h1S : (S_val : ℝ) * (1 / (S_val : ℝ)) = 1 := by field_simp [hS.ne']
  set ch := cosHorner (ivSq (ivMul PI_IV (ivC r))) 10 1
  have hv_unc : InIV ⟨ch.l - 2, ch.h + 2⟩ (Real.cos yy) := by
    refine ⟨?_, ?_⟩ <;> dsimp only
    · have hm : (S_val : ℝ) * (evenCos 11 yy - 1 / (S_val : ℝ)) ≤ (S_val : ℝ) * Real.cos yy :=
        mul_le_mul_of_nonneg_left (by linarith [hbd.2]) hS.le
      push_cast; linarith [hp.1, hm, h1S]
    · have hm : (S_val : ℝ) * Real.cos yy ≤ (S_val : ℝ) * (evenCos 11 yy + 1 / (S_val : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hbd.1]) hS.le
      push_cast; linarith [hp.2, hm, h1S]
  have hv_cl : InIV (ivClamp ⟨ch.l - 2, ch.h + 2⟩ (-S_val) S_val) (Real.cos yy) := by
    apply inIV_clamp hv_unc
    · have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos yy) hS.le; push_cast; linarith
    · have := mul_le_mul_of_nonneg_left (Real.cos_le_one yy) hS.le; linarith
  have hcp : cp_pt x = if neg then ivNeg (ivClamp ⟨ch.l - 2, ch.h + 2⟩ (-S_val) S_val)
      else ivClamp ⟨ch.l - 2, ch.h + 2⟩ (-S_val) S_val := rfl
  rw [hcp, hcos_mod, hcos_r1, hcos_r]
  by_cases hneg : neg
  · simp only [hneg, ↓reduceIte]; exact inIV_neg hv_cl
  · simp only [hneg, ↓reduceIte]; exact hv_cl

end

private def cospiStep (a acc : IV) (k : ℤ) : IV :=
  let pt := k * S_val
  if a.l ≤ pt ∧ pt ≤ a.h then
    if k % 2 = 0 then ⟨acc.l, max acc.h S_val⟩
    else ⟨min acc.l (-S_val), acc.h⟩
  else acc

private lemma cospiStep_l_le (a acc : IV) (k : ℤ) : (cospiStep a acc k).l ≤ acc.l := by
  unfold cospiStep; dsimp only; split_ifs <;> simp

private lemma cospiStep_h_ge (a acc : IV) (k : ℤ) : acc.h ≤ (cospiStep a acc k).h := by
  unfold cospiStep; dsimp only; split_ifs <;> simp

private lemma foldl_cospiStep_l_le (a init : IV) (ks : List ℤ) :
    (ks.foldl (cospiStep a) init).l ≤ init.l := by
  induction ks generalizing init with
  | nil => exact le_rfl
  | cons k ks ih => exact le_trans (ih _) (cospiStep_l_le a init k)

private lemma foldl_cospiStep_h_ge (a init : IV) (ks : List ℤ) :
    init.h ≤ (ks.foldl (cospiStep a) init).h := by
  induction ks generalizing init with
  | nil => exact le_rfl
  | cons k ks ih => exact le_trans (cospiStep_h_ge a init k) (ih _)

private lemma foldl_cospiStep_mem (a init : IV) (ks : List ℤ) {k : ℤ}
    (hk : k ∈ ks) (hl : a.l ≤ k * S_val) (hh : k * S_val ≤ a.h) :
    (k % 2 = 0 → S_val ≤ (ks.foldl (cospiStep a) init).h) ∧
    (k % 2 ≠ 0 → (ks.foldl (cospiStep a) init).l ≤ -S_val) := by
  induction ks generalizing init with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hk'
    · have hst : cospiStep a init k =
          if k % 2 = 0 then ⟨init.l, max init.h S_val⟩ else ⟨min init.l (-S_val), init.h⟩ := by
        unfold cospiStep; dsimp only; simp only [hl, hh, and_self, ↓reduceIte]
      constructor
      · intro he
        have hstep : S_val ≤ (cospiStep a init k).h := by rw [hst]; simp [he]
        exact le_trans hstep (foldl_cospiStep_h_ge a _ xs)
      · intro ho
        have hstep : (cospiStep a init k).l ≤ -S_val := by rw [hst]; simp [ho]
        exact le_trans (foldl_cospiStep_l_le a _ xs) hstep
    · exact ih _ hk'

def cospi (a : IV) : IV :=
  if a.h - a.l ≥ 2 * S_val ∨ a.l < -4 * S_val ∨ 4 * S_val < a.h then ⟨-S_val, S_val⟩
  else
    let cl := cp_pt a.l
    let ch := cp_pt a.h
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).foldl (cospiStep a) ⟨min cl.l ch.l, max cl.h ch.h⟩

private lemma cos_pi_int_add (n : ℤ) (δ : ℝ) :
    Real.cos (Real.pi * ((n : ℝ) + δ)) = if n % 2 = 0 then Real.cos (Real.pi * δ) else -Real.cos (Real.pi * δ) := by
  have heq : Real.pi * ((n : ℝ) + δ) = Real.pi * δ + (n : ℝ) * Real.pi := by ring
  rw [heq]
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : (2 * m) % 2 = 0 := by omega
    simp only [hm, ↓reduceIte]
    have hp : ((2 * m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [hp, Real.cos_add_int_mul_two_pi]
  · have hm : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte]
    have hp : ((2 * m + 1 : ℤ) : ℝ) * Real.pi = Real.pi + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [hp, ← add_assoc, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]

private lemma cos_anti_unit {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi) :
    Real.cos y ≤ Real.cos x :=
  Real.strictAntiOn_cos.antitoneOn ⟨hx, le_trans hxy hy⟩ ⟨le_trans hx hxy, hy⟩ hxy

private lemma cos_pi_between {n : ℤ} {u v t : ℝ}
    (hu : (n : ℝ) ≤ u) (hut : u ≤ t) (htv : t ≤ v) (hv : v ≤ (n : ℝ) + 1) :
    min (Real.cos (Real.pi * u)) (Real.cos (Real.pi * v)) ≤ Real.cos (Real.pi * t) ∧
    Real.cos (Real.pi * t) ≤ max (Real.cos (Real.pi * u)) (Real.cos (Real.pi * v)) := by
  have hpi := Real.pi_pos
  have h0u : 0 ≤ Real.pi * (u - n) := mul_nonneg hpi.le (by linarith)
  have hut' : Real.pi * (u - n) ≤ Real.pi * (t - n) := mul_le_mul_of_nonneg_left (by linarith) hpi.le
  have htv' : Real.pi * (t - n) ≤ Real.pi * (v - n) := mul_le_mul_of_nonneg_left (by linarith) hpi.le
  have hdv1 : v - (n : ℝ) ≤ 1 := by linarith
  have hvpi : Real.pi * (v - n) ≤ Real.pi := mul_le_of_le_one_right hpi.le hdv1
  have a1 : Real.cos (Real.pi * (v - n)) ≤ Real.cos (Real.pi * (t - n)) :=
    cos_anti_unit (le_trans h0u hut') htv' hvpi
  have a2 : Real.cos (Real.pi * (t - n)) ≤ Real.cos (Real.pi * (u - n)) :=
    cos_anti_unit h0u hut' (le_trans htv' hvpi)
  have cu := cos_pi_int_add n (u - n)
  rw [add_sub_cancel] at cu
  have ct := cos_pi_int_add n (t - n)
  rw [add_sub_cancel] at ct
  have cv := cos_pi_int_add n (v - n)
  rw [add_sub_cancel] at cv
  rw [cu, ct, cv]; split_ifs
  · exact ⟨le_trans (min_le_right _ _) a1, le_trans a2 (le_max_left _ _)⟩
  · exact ⟨le_trans (min_le_left _ _) (neg_le_neg a2), le_trans (neg_le_neg a1) (le_max_right _ _)⟩

private lemma int_mem_m4_p4 (k : ℤ) (hk1 : -4 ≤ k) (hk2 : k ≤ 4) :
    k ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ) := by
  have : k = -4 ∨ k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

section
attribute [local irreducible] cp_pt cosHorner PI_IV cospiStep S_val ivC

private lemma cospi_core_aux (a cl ch res : IV) (θ : ℝ) (h : InIV a θ)
    (hlo4 : -4 * S_val ≤ a.l) (hhi4 : a.h ≤ 4 * S_val)
    (hcl : InIV cl (Real.cos (Real.pi * ((a.l : ℝ) / S_val))))
    (hch : InIV ch (Real.cos (Real.pi * ((a.h : ℝ) / S_val))))
    (hrll : res.l ≤ cl.l) (hrlh : res.l ≤ ch.l)
    (hrhl : cl.h ≤ res.h) (hrhh : ch.h ≤ res.h)
    (hmem : ∀ k : ℤ, -4 ≤ k → k ≤ 4 → a.l ≤ k * S_val → k * S_val ≤ a.h →
        (k % 2 = 0 → S_val ≤ res.h) ∧ (k % 2 ≠ 0 → res.l ≤ -S_val)) :
    InIV res (Real.cos (Real.pi * θ)) := by
  have hS := S_posR
  have ha_l_le : (a.l : ℝ) / S_val ≤ θ := (div_le_iff₀ hS).mpr (by rw [mul_comm]; exact h.1)
  have ha_h_ge : θ ≤ (a.h : ℝ) / S_val := (le_div_iff₀ hS).mpr (by rw [mul_comm]; exact h.2)
  set n : ℤ := ⌊θ⌋
  have hn_le : (n : ℝ) ≤ θ := Int.floor_le θ
  have hn_lt : θ < (n : ℝ) + 1 := Int.lt_floor_add_one θ
  have hn_ge4 : -4 ≤ n := by
    have hloR : (-4 : ℝ) * S_val ≤ a.l := by exact_mod_cast hlo4
    have : (-4 : ℝ) ≤ (a.l : ℝ) / S_val := (le_div_iff₀ hS).mpr hloR
    exact Int.le_floor.mpr (le_trans this ha_l_le)
  have hn_le4 : n ≤ 4 := by
    have hhiR : (a.h : ℝ) ≤ 4 * S_val := by exact_mod_cast hhi4
    have hlt5 : θ < (4 : ℤ) + 1 := lt_of_le_of_lt (le_trans ha_h_ge ((div_le_iff₀ hS).mpr hhiR)) (by norm_num)
    exact Int.le_of_lt_add_one (Int.floor_lt.mpr (by exact_mod_cast hlt5))
  set u := max ((a.l : ℝ) / S_val) n
  set v := min ((a.h : ℝ) / S_val) (n + 1)
  have hbet := cos_pi_between (u := u) (v := v) (le_max_right _ _) (max_le ha_l_le hn_le) (le_min ha_h_ge hn_lt.le) (min_le_right _ _)
  have hpt_in : ∀ w : ℝ, (w = (a.l : ℝ) / S_val ∨ w = (a.h : ℝ) / S_val ∨
      (∃ k : ℤ, -4 ≤ k ∧ k ≤ 4 ∧ a.l ≤ k * S_val ∧ k * S_val ≤ a.h ∧ w = (k : ℝ))) →
      (res.l : ℝ) ≤ (S_val : ℝ) * Real.cos (Real.pi * w) ∧ (S_val : ℝ) * Real.cos (Real.pi * w) ≤ (res.h : ℝ) := by
    intro w hw
    rcases hw with rfl | rfl | ⟨k, hk1, hk2b, hkl, hkh, rfl⟩
    · exact ⟨le_trans (by exact_mod_cast hrll) hcl.1, le_trans hcl.2 (by exact_mod_cast hrhl)⟩
    · exact ⟨le_trans (by exact_mod_cast hrlh) hch.1, le_trans hch.2 (by exact_mod_cast hrhh)⟩
    · have hcosk : Real.cos (Real.pi * (k : ℝ)) = if k % 2 = 0 then 1 else -1 := by
        simpa using cos_pi_int_add k 0
      have hm := hmem k hk1 hk2b hkl hkh
      rw [hcosk]; split_ifs with hk2
      · have hloS : (res.l : ℝ) ≤ S_val := by
          have hc1 : (cl.l : ℝ) ≤ S_val := by
            have := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi * ((a.l : ℝ) / S_val))) hS.le
            linarith [hcl.1]
          exact le_trans (by exact_mod_cast hrll) hc1
        have hhiS : (S_val : ℝ) ≤ res.h := by exact_mod_cast hm.1 hk2
        exact ⟨by linarith, by linarith⟩
      · have hhiS : (-S_val : ℝ) ≤ res.h := by
          have hc2 : (-S_val : ℝ) ≤ cl.h := by
            have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.pi * ((a.l : ℝ) / S_val))) hS.le
            linarith [hcl.2]
          exact le_trans hc2 (by exact_mod_cast hrhl)
        have hloS : (res.l : ℝ) ≤ (-S_val : ℝ) := by exact_mod_cast hm.2 hk2
        exact ⟨by linarith, by linarith⟩
  have hu_in : (res.l : ℝ) ≤ (S_val : ℝ) * Real.cos (Real.pi * u) ∧ (S_val : ℝ) * Real.cos (Real.pi * u) ≤ (res.h : ℝ) := by
    rcases le_total ((a.l : ℝ) / S_val) n with hle | hge
    · have hu_eq : u = n := max_eq_right hle
      rw [hu_eq]
      have hkl : a.l ≤ n * S_val := by exact_mod_cast (div_le_iff₀ hS).mp hle
      have hkh : n * S_val ≤ a.h := by
        have : (n : ℝ) ≤ (a.h : ℝ) / S_val := le_trans hn_le ha_h_ge
        exact_mod_cast (le_div_iff₀ hS).mp this
      exact hpt_in n (Or.inr (Or.inr ⟨n, hn_ge4, hn_le4, hkl, hkh, rfl⟩))
    · have hu_eq : u = (a.l : ℝ) / S_val := max_eq_left hge
      rw [hu_eq]
      exact hpt_in ((a.l : ℝ) / S_val) (Or.inl rfl)
  have hv_in : (res.l : ℝ) ≤ (S_val : ℝ) * Real.cos (Real.pi * v) ∧ (S_val : ℝ) * Real.cos (Real.pi * v) ≤ (res.h : ℝ) := by
    rcases le_total ((n : ℝ) + 1) ((a.h : ℝ) / S_val) with hle | hge
    · have hv_eq : v = (n : ℝ) + 1 := min_eq_right hle
      rw [hv_eq]
      have hn3 : n + 1 ≤ 4 := by
        have hhiR : (a.h : ℝ) ≤ 4 * S_val := by exact_mod_cast hhi4
        have : (n : ℝ) + 1 ≤ 4 := le_trans hle ((div_le_iff₀ hS).mpr hhiR)
        exact_mod_cast (show ((n + 1 : ℤ) : ℝ) ≤ ((4 : ℤ) : ℝ) by push_cast; exact this)
      have hkl : a.l ≤ (n + 1) * S_val := by
        have : (a.l : ℝ) / S_val ≤ (n : ℝ) + 1 := le_trans ha_l_le hn_lt.le
        exact_mod_cast (div_le_iff₀ hS).mp this
      have hkh : (n + 1) * S_val ≤ a.h := by exact_mod_cast (le_div_iff₀ hS).mp hle
      have hn1_ge : -4 ≤ n + 1 := by omega
      rw [show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; rfl]
      exact hpt_in ((n + 1 : ℤ) : ℝ) (Or.inr (Or.inr ⟨n + 1, hn1_ge, hn3, hkl, hkh, rfl⟩))
    · have hv_eq : v = (a.h : ℝ) / S_val := min_eq_left hge
      rw [hv_eq]
      exact hpt_in ((a.h : ℝ) / S_val) (Or.inr (Or.inl rfl))
  refine ⟨?_, ?_⟩
  · rcases min_le_iff.mp hbet.1 with hm1 | hm1
    · exact le_trans hu_in.1 (mul_le_mul_of_nonneg_left hm1 hS.le)
    · exact le_trans hv_in.1 (mul_le_mul_of_nonneg_left hm1 hS.le)
  · rcases le_max_iff.mp hbet.2 with hm2 | hm2
    · exact le_trans (mul_le_mul_of_nonneg_left hm2 hS.le) hu_in.2
    · exact le_trans (mul_le_mul_of_nonneg_left hm2 hS.le) hv_in.2

lemma inIV_cospi {a : IV} {θ : ℝ} (h : InIV a θ) : InIV (cospi a) (Real.cos (Real.pi * θ)) := by
  have hS := S_posR
  unfold cospi
  split_ifs with hfb
  · exact ⟨by have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.pi * θ)) hS.le; push_cast; linarith,
           by have := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi * θ)) hS.le; push_cast; linarith⟩
  · push Not at hfb
    rcases hfb with ⟨_, hlo4, hhi4⟩
    set cl := cp_pt a.l
    set ch := cp_pt a.h
    set init : IV := ⟨min cl.l ch.l, max cl.h ch.h⟩
    set ks : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
    exact cospi_core_aux a cl ch (ks.foldl (cospiStep a) init) θ h hlo4 hhi4
      (inIV_cp_pt a.l) (inIV_cp_pt a.h)
      ((foldl_cospiStep_l_le a init ks).trans (min_le_left _ _))
      ((foldl_cospiStep_l_le a init ks).trans (min_le_right _ _))
      ((le_max_left _ _).trans (foldl_cospiStep_h_ge a init ks))
      ((le_max_right _ _).trans (foldl_cospiStep_h_ge a init ks))
      (fun k hk1 hk2 hkl hkh => foldl_cospiStep_mem a init ks (int_mem_m4_p4 k hk1 hk2) hkl hkh)

end

def sinpi (a : IV) : IV := cospi (ivSub (ivC (S_val / 2)) a)

lemma inIV_sinpi {a : IV} {θ : ℝ} (h : InIV a θ) : InIV (sinpi a) (Real.sin (Real.pi * θ)) := by
  have hs : InIV (ivC (S_val / 2)) (1 / 2 : ℝ) := by
    apply inIV_c; unfold S_val; norm_num
  have hc := inIV_cospi (inIV_sub hs h)
  have heq : Real.pi * (1 / 2 - θ) = Real.pi / 2 - Real.pi * θ := by ring
  rw [heq, Real.cos_pi_div_two_sub] at hc
  exact hc

noncomputable def epairR (p c cs : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) / 2 * (softSeven (p * cs + c) + softSeven (p * cs - c))

def epair (p c cs : IV) (mult : ℤ) : IV :=
  let s := ivMul p cs
  let sum := ivAdd (fh (ivAdd s c)) (fh (ivSub s c))
  ivMul (ivC (mult * (S_val / 2))) sum

private lemma abs_pcs_le_one {b1 b2 r1 r2 cs : ℝ}
    (hb1 : b1 ^ 2 + r1 ^ 2 = 1) (hb2 : b2 ^ 2 + r2 ^ 2 = 1) (hcs : |cs| ≤ 1) :
    |r1 * r2 * cs + b1 * b2| ≤ 1 ∧ |r1 * r2 * cs - b1 * b2| ≤ 1 := by
  have hcs2 : cs ^ 2 ≤ 1 := by rw [← sq_abs cs]; nlinarith [abs_nonneg cs]
  have h1 : (r1 * r2 * cs + b1 * b2) ^ 2 ≤ 1 := by
    have id : (r1 ^ 2 + b1 ^ 2) * (r2 ^ 2 + b2 ^ 2) - (r1 * r2 * cs + b1 * b2) ^ 2 =
        (r1 * b2 - b1 * r2 * cs) ^ 2 + (r1 ^ 2 + b1 ^ 2) * r2 ^ 2 * (1 - cs ^ 2) := by ring
    rw [show r1 ^ 2 + b1 ^ 2 = 1 by linarith, show r2 ^ 2 + b2 ^ 2 = 1 by linarith] at id
    nlinarith [sq_nonneg (r1 * b2 - b1 * r2 * cs), sq_nonneg r2]
  have h2 : (r1 * r2 * cs - b1 * b2) ^ 2 ≤ 1 := by
    have id : (r1 ^ 2 + b1 ^ 2) * (r2 ^ 2 + b2 ^ 2) - (r1 * r2 * cs - b1 * b2) ^ 2 =
        (r1 * b2 + b1 * r2 * cs) ^ 2 + (r1 ^ 2 + b1 ^ 2) * r2 ^ 2 * (1 - cs ^ 2) := by ring
    rw [show r1 ^ 2 + b1 ^ 2 = 1 by linarith, show r2 ^ 2 + b2 ^ 2 = 1 by linarith] at id
    nlinarith [sq_nonneg (r1 * b2 + b1 * r2 * cs), sq_nonneg r2]
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

lemma inIV_epair {pIV cIV csIV : IV} {b1 b2 r1 r2 cs : ℝ} {m : ℕ}
    (hb1 : b1 ^ 2 + r1 ^ 2 = 1) (hb2 : b2 ^ 2 + r2 ^ 2 = 1) (hcs : |cs| ≤ 1)
    (hp : InIV pIV (r1 * r2)) (hc : InIV cIV (b1 * b2)) (hcsIV : InIV csIV cs) :
    InIV (epair pIV cIV csIV (m : ℤ)) (epairR (r1 * r2) (b1 * b2) cs m) := by
  have habs := abs_pcs_le_one hb1 hb2 hcs
  have hs := inIV_mul hp hcsIV
  have hf1 := inIV_fh (inIV_add hs hc) habs.1
  have hf2 := inIV_fh (inIV_sub hs hc) habs.2
  have hsum := inIV_add hf1 hf2
  have hm : InIV (ivC ((m : ℤ) * (S_val / 2))) ((m : ℝ) / 2) := by
    apply inIV_c; unfold S_val; push_cast; ring
  exact inIV_mul hm hsum

-- Exact 4x4 Quadratic Form & Shifted Cholesky Gershgorin Certificate
def edgeI1 : Fin 10 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]
def edgeI2 : Fin 10 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]

noncomputable def edgeQuadR (edgeLo : Fin 10 → ℤ) (u : Fin 4 → ℝ) : ℝ :=
  let ū : Fin 5 → ℝ := ![0, u 0, u 1, u 2, u 3]
  ∑ e : Fin 10, (edgeLo e : ℝ) * (ū (edgeI2 e) - ū (edgeI1 e)) ^ 2

def mEntry (edgeLo : Fin 10 → ℤ) (a b : Fin 4) : ℤ :=
  match a, b with
  | 0, 0 => edgeLo 0 + edgeLo 4 + edgeLo 5 + edgeLo 6
  | 1, 1 => edgeLo 1 + edgeLo 4 + edgeLo 7 + edgeLo 8
  | 2, 2 => edgeLo 2 + edgeLo 5 + edgeLo 7 + edgeLo 9
  | 3, 3 => edgeLo 3 + edgeLo 6 + edgeLo 8 + edgeLo 9
  | 0, 1 => -edgeLo 4 | 1, 0 => -edgeLo 4
  | 0, 2 => -edgeLo 5 | 2, 0 => -edgeLo 5
  | 0, 3 => -edgeLo 6 | 3, 0 => -edgeLo 6
  | 1, 2 => -edgeLo 7 | 2, 1 => -edgeLo 7
  | 1, 3 => -edgeLo 8 | 3, 1 => -edgeLo 8
  | 2, 3 => -edgeLo 9 | 3, 2 => -edgeLo 9
  | _, _ => 0

def uEntry (uOff : Fin 6 → ℤ) (k a : Fin 4) : ℤ :=
  match k, a with
  | 0, 0 => KS_val | 0, 1 => uOff 0 | 0, 2 => uOff 1 | 0, 3 => uOff 2
  | 1, 1 => KS_val | 1, 2 => uOff 3 | 1, 3 => uOff 4
  | 2, 2 => KS_val | 2, 3 => uOff 5
  | 3, 3 => KS_val
  | _, _ => 0

def rEntry (edgeLo : Fin 10 → ℤ) (pInt : Fin 4 → ℤ) (uOff : Fin 6 → ℤ) (a b : Fin 4) : ℤ :=
  KS_val * KS_val * mEntry edgeLo a b - ∑ k : Fin 4, pInt k * uEntry uOff k a * uEntry uOff k b

def checkPD4 (edgeLo : Fin 10 → ℤ) (pInt : Fin 4 → ℤ) (uOff : Fin 6 → ℤ) : Bool :=
  let pOk := (0 ≤ pInt 0) && (0 ≤ pInt 1) && (0 ≤ pInt 2) && (0 ≤ pInt 3)
  let r0 := Int.natAbs (rEntry edgeLo pInt uOff 0 1) + Int.natAbs (rEntry edgeLo pInt uOff 0 2) + Int.natAbs (rEntry edgeLo pInt uOff 0 3) ≤ rEntry edgeLo pInt uOff 0 0
  let r1 := Int.natAbs (rEntry edgeLo pInt uOff 1 0) + Int.natAbs (rEntry edgeLo pInt uOff 1 2) + Int.natAbs (rEntry edgeLo pInt uOff 1 3) ≤ rEntry edgeLo pInt uOff 1 1
  let r2 := Int.natAbs (rEntry edgeLo pInt uOff 2 0) + Int.natAbs (rEntry edgeLo pInt uOff 2 1) + Int.natAbs (rEntry edgeLo pInt uOff 2 3) ≤ rEntry edgeLo pInt uOff 2 2
  let r3 := Int.natAbs (rEntry edgeLo pInt uOff 3 0) + Int.natAbs (rEntry edgeLo pInt uOff 3 1) + Int.natAbs (rEntry edgeLo pInt uOff 3 2) ≤ rEntry edgeLo pInt uOff 3 3
  pOk && decide (r0 ∧ r1 ∧ r2 ∧ r3)

private lemma rEntry_symm (e : Fin 10 → ℤ) (p : Fin 4 → ℤ) (u : Fin 6 → ℤ) (a b : Fin 4) :
    rEntry e p u a b = rEntry e p u b a := by
  fin_cases a <;> fin_cases b <;> simp [rEntry, mEntry, uEntry, Fin.sum_univ_four] <;> ring

private lemma pair_gersh_sq (r x y : ℝ) :
    |r| * x ^ 2 + |r| * y ^ 2 + 2 * r * x * y = |r| * (if 0 ≤ r then (x + y) ^ 2 else (x - y) ^ 2) := by
  rcases le_or_gt 0 r with h | h
  · simp only [h, ↓reduceIte, abs_of_nonneg h]; ring
  · simp only [h.not_ge, ↓reduceIte, abs_of_neg h]; ring

private lemma mEntry_simp (edgeLo : Fin 10 → ℤ) :
    mEntry edgeLo 0 0 = edgeLo 0 + edgeLo 4 + edgeLo 5 + edgeLo 6 ∧
    mEntry edgeLo 1 1 = edgeLo 1 + edgeLo 4 + edgeLo 7 + edgeLo 8 ∧
    mEntry edgeLo 2 2 = edgeLo 2 + edgeLo 5 + edgeLo 7 + edgeLo 9 ∧
    mEntry edgeLo 3 3 = edgeLo 3 + edgeLo 6 + edgeLo 8 + edgeLo 9 ∧
    mEntry edgeLo 0 1 = -edgeLo 4 ∧ mEntry edgeLo 1 0 = -edgeLo 4 ∧
    mEntry edgeLo 0 2 = -edgeLo 5 ∧ mEntry edgeLo 2 0 = -edgeLo 5 ∧
    mEntry edgeLo 0 3 = -edgeLo 6 ∧ mEntry edgeLo 3 0 = -edgeLo 6 ∧
    mEntry edgeLo 1 2 = -edgeLo 7 ∧ mEntry edgeLo 2 1 = -edgeLo 7 ∧
    mEntry edgeLo 1 3 = -edgeLo 8 ∧ mEntry edgeLo 3 1 = -edgeLo 8 ∧
    mEntry edgeLo 2 3 = -edgeLo 9 ∧ mEntry edgeLo 3 2 = -edgeLo 9 := by
  repeat' apply And.intro
  all_goals rfl

private lemma edgeQuadR_eq_mEntry (edgeLo : Fin 10 → ℤ) (u : Fin 4 → ℝ) :
    edgeQuadR edgeLo u = ∑ a : Fin 4, ∑ b : Fin 4, (mEntry edgeLo a b : ℝ) * u a * u b := by
  rcases mEntry_simp edgeLo with ⟨h00, h11, h22, h33, h01, h10, h02, h20, h03, h30, h12, h21, h13, h31, h23, h32⟩
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]
  rw [h00, h11, h22, h33, h01, h10, h02, h20, h03, h30, h12, h21, h13, h31, h23, h32]
  simp only [edgeQuadR, edgeI1, edgeI2, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  push_cast; ring

private lemma rEntry_quad_decomp (edgeLo : Fin 10 → ℤ) (pInt : Fin 4 → ℤ) (uOff : Fin 6 → ℤ) (u : Fin 4 → ℝ) :
    (KS_val : ℝ) ^ 2 * edgeQuadR edgeLo u =
      (∑ k : Fin 4, (pInt k : ℝ) * (∑ a : Fin 4, (uEntry uOff k a : ℝ) * u a) ^ 2) +
      ∑ a : Fin 4, ∑ b : Fin 4, (rEntry edgeLo pInt uOff a b : ℝ) * u a * u b := by
  rw [edgeQuadR_eq_mEntry]
  simp only [rEntry, Fin.sum_univ_four, Int.cast_sub, Int.cast_mul, Int.cast_add]
  ring

private lemma natAbs_cast (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl

private lemma quad_gersh_decomp (R : Fin 4 → Fin 4 → ℝ) (hsym : ∀ a b, R a b = R b a) (u : Fin 4 → ℝ) :
    ∑ a : Fin 4, ∑ b : Fin 4, R a b * u a * u b =
      (R 0 0 - |R 0 1| - |R 0 2| - |R 0 3|) * u 0 ^ 2 +
      (R 1 1 - |R 0 1| - |R 1 2| - |R 1 3|) * u 1 ^ 2 +
      (R 2 2 - |R 0 2| - |R 1 2| - |R 2 3|) * u 2 ^ 2 +
      (R 3 3 - |R 0 3| - |R 1 3| - |R 2 3|) * u 3 ^ 2 +
      (|R 0 1| * (u 0 ^ 2 + u 1 ^ 2) + 2 * R 0 1 * u 0 * u 1) +
      (|R 0 2| * (u 0 ^ 2 + u 2 ^ 2) + 2 * R 0 2 * u 0 * u 2) +
      (|R 0 3| * (u 0 ^ 2 + u 3 ^ 2) + 2 * R 0 3 * u 0 * u 3) +
      (|R 1 2| * (u 1 ^ 2 + u 2 ^ 2) + 2 * R 1 2 * u 1 * u 2) +
      (|R 1 3| * (u 1 ^ 2 + u 3 ^ 2) + 2 * R 1 3 * u 1 * u 3) +
      (|R 2 3| * (u 2 ^ 2 + u 3 ^ 2) + 2 * R 2 3 * u 2 * u 3) := by
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, hsym 1 0, hsym 2 0, hsym 2 1, hsym 3 0, hsym 3 1, hsym 3 2]
  ring

lemma pd4_sound {edgeLo : Fin 10 → ℤ} {pInt : Fin 4 → ℤ} {uOff : Fin 6 → ℤ}
    (hok : checkPD4 edgeLo pInt uOff = true) (u : Fin 4 → ℝ) :
    0 ≤ edgeQuadR edgeLo u := by
  have hp0 : (0 : ℝ) ≤ pInt 0 := by unfold checkPD4 at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact_mod_cast hok.1.1.1.1
  have hp1 : (0 : ℝ) ≤ pInt 1 := by unfold checkPD4 at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact_mod_cast hok.1.1.1.2
  have hp2 : (0 : ℝ) ≤ pInt 2 := by unfold checkPD4 at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact_mod_cast hok.1.1.2
  have hp3 : (0 : ℝ) ≤ pInt 3 := by unfold checkPD4 at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact_mod_cast hok.1.2
  have hr : Int.natAbs (rEntry edgeLo pInt uOff 0 1) + Int.natAbs (rEntry edgeLo pInt uOff 0 2) + Int.natAbs (rEntry edgeLo pInt uOff 0 3) ≤ rEntry edgeLo pInt uOff 0 0 ∧
      Int.natAbs (rEntry edgeLo pInt uOff 1 0) + Int.natAbs (rEntry edgeLo pInt uOff 1 2) + Int.natAbs (rEntry edgeLo pInt uOff 1 3) ≤ rEntry edgeLo pInt uOff 1 1 ∧
      Int.natAbs (rEntry edgeLo pInt uOff 2 0) + Int.natAbs (rEntry edgeLo pInt uOff 2 1) + Int.natAbs (rEntry edgeLo pInt uOff 2 3) ≤ rEntry edgeLo pInt uOff 2 2 ∧
      Int.natAbs (rEntry edgeLo pInt uOff 3 0) + Int.natAbs (rEntry edgeLo pInt uOff 3 1) + Int.natAbs (rEntry edgeLo pInt uOff 3 2) ≤ rEntry edgeLo pInt uOff 3 3 := by
    unfold checkPD4 at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2
  let R (a b : Fin 4) : ℝ := (rEntry edgeLo pInt uOff a b : ℝ)
  have hsym : ∀ a b, R a b = R b a := fun a b => by dsimp only [R]; exact_mod_cast rEntry_symm edgeLo pInt uOff a b
  have hdiag0 : |R 0 1| + |R 0 2| + |R 0 3| ≤ R 0 0 := by
    have hZ : (((Int.natAbs (rEntry edgeLo pInt uOff 0 1) + Int.natAbs (rEntry edgeLo pInt uOff 0 2) + Int.natAbs (rEntry edgeLo pInt uOff 0 3) : ℕ) : ℤ) : ℝ) ≤ R 0 0 := by
      dsimp only [R]; exact_mod_cast hr.1
    push_cast at hZ; exact hZ
  have hdiag1 : |R 1 0| + |R 1 2| + |R 1 3| ≤ R 1 1 := by
    have hZ : (((Int.natAbs (rEntry edgeLo pInt uOff 1 0) + Int.natAbs (rEntry edgeLo pInt uOff 1 2) + Int.natAbs (rEntry edgeLo pInt uOff 1 3) : ℕ) : ℤ) : ℝ) ≤ R 1 1 := by
      dsimp only [R]; exact_mod_cast hr.2.1
    push_cast at hZ; exact hZ
  have hdiag2 : |R 2 0| + |R 2 1| + |R 2 3| ≤ R 2 2 := by
    have hZ : (((Int.natAbs (rEntry edgeLo pInt uOff 2 0) + Int.natAbs (rEntry edgeLo pInt uOff 2 1) + Int.natAbs (rEntry edgeLo pInt uOff 2 3) : ℕ) : ℤ) : ℝ) ≤ R 2 2 := by
      dsimp only [R]; exact_mod_cast hr.2.2.1
    push_cast at hZ; exact hZ
  have hdiag3 : |R 3 0| + |R 3 1| + |R 3 2| ≤ R 3 3 := by
    have hZ : (((Int.natAbs (rEntry edgeLo pInt uOff 3 0) + Int.natAbs (rEntry edgeLo pInt uOff 3 1) + Int.natAbs (rEntry edgeLo pInt uOff 3 2) : ℕ) : ℤ) : ℝ) ≤ R 3 3 := by
      dsimp only [R]; exact_mod_cast hr.2.2.2
    push_cast at hZ; exact hZ
  rw [hsym 1 0] at hdiag1; rw [hsym 2 0, hsym 2 1] at hdiag2; rw [hsym 3 0, hsym 3 1, hsym 3 2] at hdiag3
  have hM : (KS_val : ℝ) ^ 2 * edgeQuadR edgeLo u =
      (∑ k : Fin 4, (pInt k : ℝ) * (∑ a : Fin 4, (uEntry uOff k a : ℝ) * u a) ^ 2) +
      (R 0 0 - |R 0 1| - |R 0 2| - |R 0 3|) * u 0 ^ 2 +
      (R 1 1 - |R 0 1| - |R 1 2| - |R 1 3|) * u 1 ^ 2 +
      (R 2 2 - |R 0 2| - |R 1 2| - |R 2 3|) * u 2 ^ 2 +
      (R 3 3 - |R 0 3| - |R 1 3| - |R 2 3|) * u 3 ^ 2 +
      (|R 0 1| * (u 0 ^ 2 + u 1 ^ 2) + 2 * R 0 1 * u 0 * u 1) +
      (|R 0 2| * (u 0 ^ 2 + u 2 ^ 2) + 2 * R 0 2 * u 0 * u 2) +
      (|R 0 3| * (u 0 ^ 2 + u 3 ^ 2) + 2 * R 0 3 * u 0 * u 3) +
      (|R 1 2| * (u 1 ^ 2 + u 2 ^ 2) + 2 * R 1 2 * u 1 * u 2) +
      (|R 1 3| * (u 1 ^ 2 + u 3 ^ 2) + 2 * R 1 3 * u 1 * u 3) +
      (|R 2 3| * (u 2 ^ 2 + u 3 ^ 2) + 2 * R 2 3 * u 2 * u 3) := by
    have hq := quad_gersh_decomp R hsym u
    rw [rEntry_quad_decomp edgeLo pInt uOff u]
    have hq' : ∑ a : Fin 4, ∑ b : Fin 4, (rEntry edgeLo pInt uOff a b : ℝ) * u a * u b = _ := hq
    rw [hq']; ring
  rw [show |R 0 1| * (u 0 ^ 2 + u 1 ^ 2) + 2 * R 0 1 * u 0 * u 1 = |R 0 1| * (if 0 ≤ R 0 1 then (u 0 + u 1) ^ 2 else (u 0 - u 1) ^ 2) by
      linear_combination pair_gersh_sq (R 0 1) (u 0) (u 1)] at hM
  rw [show |R 0 2| * (u 0 ^ 2 + u 2 ^ 2) + 2 * R 0 2 * u 0 * u 2 = |R 0 2| * (if 0 ≤ R 0 2 then (u 0 + u 2) ^ 2 else (u 0 - u 2) ^ 2) by
      linear_combination pair_gersh_sq (R 0 2) (u 0) (u 2)] at hM
  rw [show |R 0 3| * (u 0 ^ 2 + u 3 ^ 2) + 2 * R 0 3 * u 0 * u 3 = |R 0 3| * (if 0 ≤ R 0 3 then (u 0 + u 3) ^ 2 else (u 0 - u 3) ^ 2) by
      linear_combination pair_gersh_sq (R 0 3) (u 0) (u 3)] at hM
  rw [show |R 1 2| * (u 1 ^ 2 + u 2 ^ 2) + 2 * R 1 2 * u 1 * u 2 = |R 1 2| * (if 0 ≤ R 1 2 then (u 1 + u 2) ^ 2 else (u 1 - u 2) ^ 2) by
      linear_combination pair_gersh_sq (R 1 2) (u 1) (u 2)] at hM
  rw [show |R 1 3| * (u 1 ^ 2 + u 3 ^ 2) + 2 * R 1 3 * u 1 * u 3 = |R 1 3| * (if 0 ≤ R 1 3 then (u 1 + u 3) ^ 2 else (u 1 - u 3) ^ 2) by
      linear_combination pair_gersh_sq (R 1 3) (u 1) (u 3)] at hM
  rw [show |R 2 3| * (u 2 ^ 2 + u 3 ^ 2) + 2 * R 2 3 * u 2 * u 3 = |R 2 3| * (if 0 ≤ R 2 3 then (u 2 + u 3) ^ 2 else (u 2 - u 3) ^ 2) by
      linear_combination pair_gersh_sq (R 2 3) (u 2) (u 3)] at hM
  have hnn : 0 ≤ (KS_val : ℝ) ^ 2 * edgeQuadR edgeLo u := by
    rw [hM]
    have hc : 0 ≤ ∑ k : Fin 4, (pInt k : ℝ) * (∑ a : Fin 4, (uEntry uOff k a : ℝ) * u a) ^ 2 := by
      rw [Fin.sum_univ_four]
      exact add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg hp0 (sq_nonneg _)) (mul_nonneg hp1 (sq_nonneg _)))
        (mul_nonneg hp2 (sq_nonneg _))) (mul_nonneg hp3 (sq_nonneg _))
    have d0 : 0 ≤ (R 0 0 - |R 0 1| - |R 0 2| - |R 0 3|) * u 0 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have d1 : 0 ≤ (R 1 1 - |R 0 1| - |R 1 2| - |R 1 3|) * u 1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have d2 : 0 ≤ (R 2 2 - |R 0 2| - |R 1 2| - |R 2 3|) * u 2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have d3 : 0 ≤ (R 3 3 - |R 0 3| - |R 1 3| - |R 2 3|) * u 3 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have p01 : 0 ≤ |R 0 1| * (if 0 ≤ R 0 1 then (u 0 + u 1) ^ 2 else (u 0 - u 1) ^ 2) :=
      mul_nonneg (abs_nonneg _) (by split_ifs <;> positivity)
    have p02 : 0 ≤ |R 0 2| * (if 0 ≤ R 0 2 then (u 0 + u 2) ^ 2 else (u 0 - u 2) ^ 2) :=
      mul_nonneg (abs_nonneg _) (by split_ifs <;> positivity)
    have p03 : 0 ≤ |R 0 3| * (if 0 ≤ R 0 3 then (u 0 + u 3) ^ 2 else (u 0 - u 3) ^ 2) :=
      mul_nonneg (abs_nonneg _) (by split_ifs <;> positivity)
    have p12 : 0 ≤ |R 1 2| * (if 0 ≤ R 1 2 then (u 1 + u 2) ^ 2 else (u 1 - u 2) ^ 2) :=
      mul_nonneg (abs_nonneg _) (by split_ifs <;> positivity)
    have p13 : 0 ≤ |R 1 3| * (if 0 ≤ R 1 3 then (u 1 + u 3) ^ 2 else (u 1 - u 3) ^ 2) :=
      mul_nonneg (abs_nonneg _) (by split_ifs <;> positivity)
    have p23 : 0 ≤ |R 2 3| * (if 0 ≤ R 2 3 then (u 2 + u 3) ^ 2 else (u 2 - u 3) ^ 2) :=
      mul_nonneg (abs_nonneg _) (by split_ifs <;> positivity)
    linarith
  exact nonneg_of_mul_nonneg_right hnn (pow_pos KS_posR 2)

end Sphere.Work.M631
