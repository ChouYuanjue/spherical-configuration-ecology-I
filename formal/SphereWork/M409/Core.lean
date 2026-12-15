import SphereTasks.Part1B
import SphereTasks.Part4
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace Sphere.Work.M409

open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

/-! ## Exact S = 2^90 interval arithmetic -/

def S_nat : ℕ := 1237940039285380274899124224
def S_val : ℤ := 1237940039285380274899124224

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
def ivMin (a b : IV) : IV := ⟨min a.l b.l, min a.h b.h⟩
def ivMax0 (a : IV) : IV := ⟨max 0 a.l, max 0 a.h⟩

def ivMul (a b : IV) : IV :=
  let p1 := a.l * b.l
  let p2 := a.l * b.h
  let p3 := a.h * b.l
  let p4 := a.h * b.h
  ⟨fdivLo (min (min p1 p2) (min p3 p4)) S_val, fdivHi (max (max p1 p2) (max p3 p4)) S_val⟩

def ivDivPos (a b : IV) : IV :=
  let p1 := a.l * S_val
  let p2 := a.h * S_val
  let c1 := fdivLo p1 b.l; let c2 := fdivLo p1 b.h; let c3 := fdivLo p2 b.l; let c4 := fdivLo p2 b.h
  let d1 := fdivHi p1 b.l; let d2 := fdivHi p1 b.h; let d3 := fdivHi p2 b.l; let d4 := fdivHi p2 b.h
  ⟨min (min c1 c2) (min c3 c4), max (max d1 d2) (max d3 d4)⟩

private def sqrtSteps : List ℕ := [79228162514264337593543950336, 39614081257132168796771975168, 19807040628566084398385987584, 9903520314283042199192993792, 4951760157141521099596496896, 2475880078570760549798248448, 1237940039285380274899124224, 618970019642690137449562112, 309485009821345068724781056, 154742504910672534362390528, 77371252455336267181195264, 38685626227668133590597632, 19342813113834066795298816, 9671406556917033397649408, 4835703278458516698824704, 2417851639229258349412352, 1208925819614629174706176, 604462909807314587353088, 302231454903657293676544, 151115727451828646838272, 75557863725914323419136, 37778931862957161709568, 18889465931478580854784, 9444732965739290427392, 4722366482869645213696, 2361183241434822606848, 1180591620717411303424, 590295810358705651712, 295147905179352825856, 147573952589676412928, 73786976294838206464, 36893488147419103232, 18446744073709551616, 9223372036854775808, 4611686018427387904, 2305843009213693952, 1152921504606846976, 576460752303423488, 288230376151711744, 144115188075855872, 72057594037927936, 36028797018963968, 18014398509481984, 9007199254740992, 4503599627370496, 2251799813685248, 1125899906842624, 562949953421312, 281474976710656, 140737488355328, 70368744177664, 35184372088832, 17592186044416, 8796093022208, 4398046511104, 2199023255552, 1099511627776, 549755813888, 274877906944, 137438953472, 68719476736, 34359738368, 17179869184, 8589934592, 4294967296, 2147483648, 1073741824, 536870912, 268435456, 134217728, 67108864, 33554432, 16777216, 8388608, 4194304, 2097152, 1048576, 524288, 262144, 131072, 65536, 32768, 16384, 8192, 4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1]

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

lemma inIV_add {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) : InIV (ivAdd a b) (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp [ivAdd] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma inIV_sub {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) : InIV (ivSub a b) (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp [ivSub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma inIV_neg {a : IV} {x : ℝ} (hx : InIV a x) : InIV (ivNeg a) (-x) := by
  refine ⟨?_, ?_⟩ <;> simp [ivNeg] <;> linarith [hx.1, hx.2]

lemma inIV_min {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) : InIV (ivMin a b) (min x y) := by
  have hs := S_posR
  unfold InIV ivMin
  push_cast
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy]
    exact ⟨le_trans (min_le_left _ _) hx.1, le_min hx.2 (le_trans (mul_le_mul_of_nonneg_left hxy hs.le) hy.2)⟩
  · rw [min_eq_right hxy]
    exact ⟨le_trans (min_le_right _ _) hy.1, le_min (le_trans (mul_le_mul_of_nonneg_left hxy hs.le) hx.2) hy.2⟩

lemma inIV_max0 {a : IV} {x : ℝ} (hx : InIV a x) : InIV (ivMax0 a) (max x 0) := by
  have hs := S_posR
  unfold InIV ivMax0
  push_cast
  rcases le_total 0 x with hx0 | hx0
  · rw [max_eq_left hx0]
    exact ⟨max_le (mul_nonneg hs.le hx0) hx.1, le_trans hx.2 (le_max_right _ _)⟩
  · rw [max_eq_right hx0]
    exact ⟨by rw [mul_zero]; exact max_le le_rfl (le_trans hx.1 (mul_nonpos_of_nonneg_of_nonpos hs.le hx0)),
           by rw [mul_zero]; exact le_max_left _ _⟩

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
      · have ha' : al ≤ 0 := le_of_not_ge ha
        exact le_trans (min_le_of_left_le (min_le_right _ _)) (le_trans (mul_le_mul_of_nonpos_left hv2 ha') h1)
    · by_cases ha : 0 ≤ ah
      · exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_left hv2 ha) (le_max_of_le_right (le_max_right _ _)))
      · have ha' : ah ≤ 0 := le_of_not_ge ha
        exact le_trans h2 (le_trans (mul_le_mul_of_nonpos_left hv1 ha') (le_max_of_le_right (le_max_left _ _)))
  · have hv' : v ≤ 0 := le_of_not_ge hv
    have h1 : ah * v ≤ u * v := mul_le_mul_of_nonpos_right hu2 hv'
    have h2 : u * v ≤ al * v := mul_le_mul_of_nonpos_right hu1 hv'
    constructor
    · by_cases ha : 0 ≤ ah
      · exact le_trans (min_le_of_right_le (min_le_left _ _)) (le_trans (mul_le_mul_of_nonneg_left hv1 ha) h1)
      · have ha' : ah ≤ 0 := le_of_not_ge ha
        exact le_trans (min_le_of_right_le (min_le_right _ _)) (le_trans (mul_le_mul_of_nonpos_left hv2 ha') h1)
    · by_cases ha : 0 ≤ al
      · exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_left hv2 ha) (le_max_of_le_left (le_max_right _ _)))
      · have ha' : al ≤ 0 := le_of_not_ge ha
        exact le_trans h2 (le_trans (mul_le_mul_of_nonpos_left hv1 ha') (le_max_of_le_left (le_max_left _ _)))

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

/-! ## Reference profile checking in Bool & kernel verification -/

structure CaseSpec where
  N : ℕ
  k : ℕ
  tauNum : ℤ
  tauDen : ℤ
  isCubic : Bool
  cNum : ℤ
  aNum : ℤ
  bNum : ℤ
  pDen : ℤ
  capR : ℕ
  capHNum : ℤ
  capHDen : ℤ
  tail : ℕ
  deriving Repr

def caseList : List CaseSpec := [
  ⟨7, 1, 127, 200, true, -150, -890, 60, 1000, 0, 0, 1, 9⟩,
  ⟨7, 2, 57, 100, true, -150, -965, -15, 1000, 0, 0, 1, 7⟩,
  ⟨8, 1, 121, 200, true, -100, -765, 185, 1000, 0, 0, 1, 12⟩,
  ⟨8, 2, 21, 40, true, -100, -765, 160, 1000, 0, 0, 1, 12⟩,
  ⟨8, 3, 12, 25, true, -100, -765, 135, 1000, 0, 0, 1, 11⟩,
  ⟨8, 4, 89, 200, true, -100, -765, 110, 1000, 0, 0, 1, 11⟩,
  ⟨8, 5, 83, 200, true, -250, -765, 85, 1000, 0, 0, 1, 11⟩,
  ⟨8, 6, 79, 200, true, -250, -765, 85, 1000, 0, 0, 1, 11⟩,
  ⟨8, 8, 9, 25, true, -250, -790, 35, 1000, 0, 0, 1, 10⟩,
  ⟨8, 10, 17, 50, true, -250, -790, -65, 1000, 0, 0, 1, 8⟩,
  ⟨8, 12, 17, 50, true, -250, -990, -390, 1000, 0, 0, 1, 5⟩,
  ⟨7, 3, 11, 20, false, 0, -1000, -110, 1000, 0, 0, 1, 6⟩,
  ⟨7, 4, 19, 40, false, 0, -1000, -140, 1000, 0, 0, 1, 6⟩,
  ⟨7, 5, 21, 50, false, 0, -1000, -175, 1000, 0, 0, 1, 6⟩,
  ⟨7, 6, 3, 8, false, 0, -1000, -210, 1000, 0, 0, 1, 6⟩,
  ⟨7, 7, 17, 50, false, 0, -1000, -250, 1000, 0, 0, 1, 5⟩,
  ⟨7, 8, 61, 200, false, 0, -1000, -285, 1000, 0, 0, 1, 5⟩,
  ⟨7, 9, 7, 25, false, 0, -1000, -345, 1000, 0, 0, 1, 5⟩,
  ⟨7, 10, 7, 25, false, 0, -1000, -515, 1000, 0, 0, 1, 4⟩,
  ⟨7, 3, 30227, 80000, true, -400, -865, 35, 1000, 3, 153, 200, 11⟩,
  ⟨7, 6, 177, 625, true, -800, -865, 35, 1000, 4, 17, 25, 13⟩,
  ⟨7, 10, 89, 320, true, -950, -865, 35, 1000, 5, 13, 20, 4⟩,
  ⟨7, 15, 6907, 25000, true, -950, -865, 35, 1000, 6, 63, 100, 4⟩,
  ⟨8, 3, 8723, 20000, true, -300, -765, 160, 1000, 3, 79, 100, 15⟩,
  ⟨8, 6, 671, 1875, true, -575, -765, 135, 1000, 4, 18, 25, 19⟩,
  ⟨8, 10, 10769, 32000, true, -950, -815, 110, 1000, 5, 137, 200, 9⟩,
  ⟨8, 15, 8467, 25000, true, -950, -815, 110, 1000, 6, 67, 100, 4⟩,
  ⟨8, 21, 26709, 80000, true, -950, -815, 110, 1000, 7, 131, 200, 4⟩
]

def Q7_iv : List (ℤ × IV) :=
  let s7 := ivSqrt (ivZ 7)
  let s21 := ivSqrt (ivZ 21)
  let x := ivDivPos (ivSub s7 (ivZ 1)) (ivZ 6)
  let y := ivDivPos (ivSub (ivNeg s7) (ivZ 1)) (ivZ 6)
  let t3 := ivDivPos (ivSub (ivMul (ivZ 3) (ivMul x x)) (ivZ 1)) (ivZ 2)
  let t4 := ivDivPos (ivSub (ivMul (ivZ 3) (ivMul y y)) (ivZ 1)) (ivZ 2)
  let t5 := ivAdd (ivRat (-1) 6) (ivDivPos s21 (ivZ 12))
  let t6 := ivSub (ivRat (-1) 6) (ivDivPos s21 (ivZ 6))
  [(3, x), (3, y), (3, t3), (3, t4), (6, t5), (3, t6)]

def Q8_iv : List (ℤ × IV) :=
  let s2 := ivSqrt (ivZ 2)
  let t1 := ivDivPos (ivSub (ivZ (-1)) s2) (ivZ 3)
  let t2 := ivRat (-1) 3
  let t3 := ivDivPos (ivAdd (ivZ (-1)) s2) (ivZ 3)
  let t4 := ivRat 1 3
  [(8, t1), (4, t2), (8, t3), (8, t4)]

def refMIV (Q : List (ℤ × IV)) (n : ℕ) : IV :=
  sumIV (Q.map fun (m, t) => ivMul (ivZ m) (ivPow (ivAdd (ivZ 1) t) n))

def evPolyIV (p : List IV) (t : IV) : IV :=
  p.reverse.foldl (fun acc c => ivAdd (ivMul acc t) c) (ivC 0)

def hermiteIV (n : ℕ) (a b : IV) : List IV :=
  let fa := ivPow (ivAdd (ivZ 1) a) n
  let fb := ivPow (ivAdd (ivZ 1) b) n
  let da := ivMul (ivZ n) (ivPow (ivAdd (ivZ 1) a) (n - 1))
  let db := ivMul (ivZ n) (ivPow (ivAdd (ivZ 1) b) (n - 1))
  let w := ivSub b a
  let w2 := ivMul w w
  let d2 := ivDivPos (ivSub (ivSub fb fa) (ivMul da w)) w2
  let d3 := ivDivPos (ivSub (ivSub db da) (ivMul (ivZ 2) (ivMul d2 w))) w2
  let a2 := ivMul a a
  let two_a_b := ivAdd (ivMul (ivZ 2) a) b
  let a2_2ab := ivAdd a2 (ivMul (ivZ 2) (ivMul a b))
  let a2b := ivMul a2 b
  let c0 := ivAdd (ivSub fa (ivMul da a)) (ivSub (ivMul d2 a2) (ivMul d3 a2b))
  let c1 := ivAdd (ivSub da (ivMul (ivZ 2) (ivMul d2 a))) (ivMul d3 a2_2ab)
  let c2 := ivSub d2 (ivMul d3 two_a_b)
  [c0, c1, c2, d3]

def quadIV (n : ℕ) (b : IV) : List IV :=
  let ob := ivPow (ivAdd (ivZ 1) b) (n - 2)
  let B := ivMul (ivZ (n - 1)) ob
  let C := ivMul ob (ivAdd (ivZ 1) (ivMul (ivZ (2 - (n : ℤ))) b))
  [C, ivAdd B C, B]

def defectDenomIV (c : IV) : IV :=
  let al := ivSub (ivMul (ivZ 2) c) (ivZ 1)
  let be := ivSub (ivMul (ivZ 2) c) (ivMul c c)
  ivAdd (ivRat 4 5) (ivAdd (ivMul (ivRat 4 9) (ivMul al al))
      (ivMul (ivRat 5 9) (ivPow (ivSub (ivRat 3 5) be) 2)))

def defectIV (N : ℕ) (r : ℕ) (h c : IV) : IV :=
  let al := ivSub (ivMul (ivZ 2) c) (ivZ 1)
  let hmc := ivSub h c
  let C := ivSub (ivAdd (ivMul (ivMul (ivZ r) (ivAdd h (ivZ 1))) (ivMul hmc hmc))
      (ivMul (ivRat N 3) al)) (ivMul (ivZ N) (ivMul c c))
  let Cp := ivMax0 C
  ivDivPos (ivMul Cp Cp) (defectDenomIV c)

def checkCubicStep (N k : ℕ) (Q : List (ℤ × IV)) (tau a b D : IV) (n : ℕ) : Bool :=
  let p := hermiteIV n a b
  let p0 := p.getD 0 (ivC 0)
  let p1 := p.getD 1 (ivC 0)
  let p2 := p.getD 2 (ivC 0)
  let p3 := p.getD 3 (ivC 0)
  let gamma := ivMin (ivMin (ivDivPos p1 (ivZ 3)) (ivDivPos p2 (ivZ 3))) p3
  let base0 := ivZ (N * (N - 1) / 2)
  let base1 := ivRat (-(N : ℤ)) 2
  let base2 := ivRat ((N : ℤ) * N - 3 * N) 6
  let base3 := ivRat (-(N : ℤ)) 2
  let bsum := sumIV [ivMul p0 base0, ivMul p1 base1, ivMul p2 base2, ivMul p3 base3]
  let remTau := ivSub (ivPow (ivAdd (ivZ 1) tau) n) (evPolyIV p tau)
  let lb := ivAdd bsum (ivAdd (ivMul gamma D) (ivMul (ivZ k) remTau))
  0 < p1.l && 0 < p2.l && 0 < p3.l && 0 < gamma.l && (refMIV Q n).h < lb.l

def checkQuadStep (N k : ℕ) (Q : List (ℤ × IV)) (tau b : IV) (n : ℕ) : Bool :=
  let p := quadIV n b
  let p0 := p.getD 0 (ivC 0)
  let p1 := p.getD 1 (ivC 0)
  let p2 := p.getD 2 (ivC 0)
  let base0 := ivZ (N * (N - 1) / 2)
  let base1 := ivRat (-(N : ℤ)) 2
  let base2 := ivRat ((N : ℤ) * N - 3 * N) 6
  let bsum := sumIV [ivMul p0 base0, ivMul p1 base1, ivMul p2 base2]
  let remTau := ivSub (ivPow (ivAdd (ivZ 1) tau) n) (evPolyIV p tau)
  let lb := ivAdd bsum (ivMul (ivZ k) remTau)
  0 < p1.l && 0 < p2.l && (refMIV Q n).h < lb.l

def checkOneCase (sp : CaseSpec) : Bool :=
  (sp.N == 7 || sp.N == 8) &&
  0 < sp.k && 0 < sp.tauDen && 0 < sp.pDen && 0 < sp.capHDen &&
  let Q := if sp.N == 7 then Q7_iv else Q8_iv
  let tau := ivRat sp.tauNum sp.tauDen
  let c := ivRat sp.cNum sp.pDen
  let a := ivRat sp.aNum sp.pDen
  let b := ivRat sp.bNum sp.pDen
  let r := if sp.capR == 0 then 2 else sp.capR
  let h := if sp.capR == 0 then ivSqrt (ivDivPos (ivAdd (ivZ 1) tau) (ivZ 2)) else ivRat sp.capHNum sp.capHDen
  let qOk := Q.all fun (_, t) => 0 ≤ (ivAdd (ivZ 1) t).l && t.h < tau.l
  let basic := 0 < tau.l && tau.h < S_val && b.h < tau.l && qOk
  let tailOk := (refMIV Q sp.tail).h < (ivMul (ivZ sp.k) (ivPow (ivAdd (ivZ 1) tau) sp.tail)).l
  if sp.isCubic then
    let w := ivSub b a
    let w2 := ivMul w w
    let denom := defectDenomIV c
    let cOk := 0 < w.l && 0 < w2.l && 0 < denom.l && (-sp.pDen ≤ sp.aNum) && (sp.aNum < sp.bNum) &&
      (-sp.pDen ≤ sp.cNum) && (c.h ≤ h.l) && (0 ≤ h.l) && (h.h ≤ S_val) && 4 ≤ sp.tail
    let D := defectIV sp.N r h c
    let L3 := ivAdd (ivRat (sp.N * (sp.N - 1) - 7 * sp.N + sp.N * sp.N) 2) D
    let m3Ok := sp.N == 8 || (refMIV Q 3).h < L3.l
    let steps := (List.range sp.tail).drop 4 |>.all (checkCubicStep sp.N sp.k Q tau a b D)
    basic && tailOk && cOk && m3Ok && steps
  else
    let qdomOk := (-sp.pDen ≤ sp.bNum) && 3 ≤ sp.tail
    let steps := (List.range sp.tail).drop 3 |>.all (checkQuadStep sp.N sp.k Q tau b)
    basic && tailOk && qdomOk && steps

def checkAllCases : Bool := caseList.all checkOneCase

lemma allCases_ok : checkAllCases = true := by decide +kernel

end Sphere.Work.M409
