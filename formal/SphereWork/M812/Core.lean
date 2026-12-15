import SphereTasks.Part8AB
import SphereTasks.Common
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace Sphere.Work.M812

open Sphere Sphere.Tasks
open scoped Topology

def S_nat : ℕ := 268435456
def S_val : ℤ := 268435456

lemma S_posZ : (0 : ℤ) < S_val := by decide
lemma S_posR : (0 : ℝ) < S_val := by unfold S_val; norm_num
lemma S_nat_eq : (S_nat : ℝ) = (S_val : ℝ) := by unfold S_nat S_val; norm_num

def fdivLo (a b : ℤ) : ℤ := a / b
def fdivHi (a b : ℤ) : ℤ := -((-a) / b)

structure IV where
  l : ℤ
  h : ℤ
  deriving DecidableEq, Repr, Inhabited

def ivC (c : ℤ) : IV := ⟨c, c⟩
def ivAdd (a b : IV) : IV := ⟨a.l + b.l, a.h + b.h⟩
def ivSub (a b : IV) : IV := ⟨a.l - b.h, a.h - b.l⟩
def ivNeg (a : IV) : IV := ⟨-a.h, -a.l⟩

def ivMul (a b : IV) : IV :=
  let p1 := a.l * b.l
  let p2 := a.l * b.h
  let p3 := a.h * b.l
  let p4 := a.h * b.h
  ⟨fdivLo (min (min p1 p2) (min p3 p4)) S_val, fdivHi (max (max p1 p2) (max p3 p4)) S_val⟩

def ivSq (a : IV) : IV :=
  if 0 ≤ a.l then ⟨fdivLo (a.l * a.l) S_val, fdivHi (a.h * a.h) S_val⟩
  else if a.h ≤ 0 then ⟨fdivLo (a.h * a.h) S_val, fdivHi (a.l * a.l) S_val⟩
  else
    let m := max (-a.l) a.h
    ⟨0, fdivHi (m * m) S_val⟩

def ivInv (b : IV) : IV :=
  ⟨fdivLo (S_val * S_val) b.h, fdivHi (S_val * S_val) b.l⟩

private def sqrtSteps : List ℕ :=
  [2147483648, 1073741824, 536870912, 268435456, 134217728,
   67108864, 33554432, 16777216, 8388608, 4194304, 2097152, 1048576, 524288,
   262144, 131072, 65536, 32768, 16384, 8192, 4096, 2048,
   1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1]

def fastSqrt (n : ℕ) : ℕ :=
  sqrtSteps.foldl (fun y b => let c := y + b; if c * c ≤ n then c else y) 0

def ivSqrtLo (n : ℕ) : ℕ :=
  let y := fastSqrt n
  if y * y ≤ n then y else 0

def ivSqrtHi (n : ℕ) : ℕ :=
  let y := fastSqrt n + 1
  if n < y * y then y else n + 1

lemma ivSqrtLo_sq_le (n : ℕ) : ivSqrtLo n ^ 2 ≤ n := by
  unfold ivSqrtLo; dsimp only; split_ifs with h <;> simp [sq, *]

lemma lt_ivSqrtHi_sq (n : ℕ) : n < ivSqrtHi n ^ 2 := by
  unfold ivSqrtHi; dsimp only; split_ifs with h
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

lemma inIV_zero : InIV (ivC 0) 0 := by simp [InIV, ivC]
lemma inIV_one : InIV (ivC S_val) 1 := by simp [InIV, ivC]
lemma inIV_two : InIV (ivC (2 * S_val)) 2 := inIV_c (2 * S_val) 2 (by push_cast; ring)
lemma inIV_four : InIV (ivC (4 * S_val)) 4 := inIV_c (4 * S_val) 4 (by push_cast; ring)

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
  · dsimp only
    set m : ℤ := max (-a.l) a.h
    have hm1 : (-a.l : ℝ) ≤ m := by exact_mod_cast le_max_left (-a.l) a.h
    have hm2 : (a.h : ℝ) ≤ m := by exact_mod_cast le_max_right (-a.l) a.h
    have habs : |((S_val : ℝ) * x)| ≤ m := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsqm : ((S_val : ℝ) * x) * ((S_val : ℝ) * x) ≤ (m : ℝ) * m := by
      have : |((S_val : ℝ) * x)| ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at this; nlinarith
    have hfh := le_fdivHi (a := m * m) S_posZ
    push_cast at hfh
    exact ⟨mul_nonneg hs.le (mul_self_nonneg x), le_of_mul_le_mul_left (by linarith) hs⟩

lemma ivSq_l_nonneg (a : IV) : 0 ≤ (ivSq a).l := by
  unfold ivSq
  split_ifs with h1 h2
  · exact Int.ediv_nonneg (mul_self_nonneg a.l) S_posZ.le
  · exact Int.ediv_nonneg (mul_self_nonneg a.h) S_posZ.le
  · exact le_rfl

lemma inIV_inv {b : IV} {y : ℝ} (hy : InIV b y) (hb : 0 < b.l) : InIV (ivInv b) y⁻¹ := by
  have hs := S_posR
  have hblR : (0 : ℝ) < b.l := by exact_mod_cast hb
  have hbhZ : (0 : ℤ) < b.h := lt_of_lt_of_le hb (by exact_mod_cast (le_trans hy.1 hy.2))
  have hbhR : (0 : ℝ) < b.h := by exact_mod_cast hbhZ
  have hypos : 0 < y := pos_of_mul_pos_right (lt_of_lt_of_le hblR hy.1) hs.le
  have hyne : y ≠ 0 := ne_of_gt hypos
  have hfl := fdivLo_le (a := S_val * S_val) hbhZ
  have hfh := le_fdivHi (a := S_val * S_val) hb
  push_cast at hfl hfh
  unfold InIV ivInv; dsimp only
  refine ⟨?_, ?_⟩
  · have h1 : (fdivLo (S_val * S_val) b.h : ℝ) * ((S_val : ℝ) * y) ≤ (fdivLo (S_val * S_val) b.h : ℝ) * b.h := by
      have hn : 0 ≤ (fdivLo (S_val * S_val) b.h : ℝ) := by
        exact_mod_cast Int.ediv_nonneg (mul_self_nonneg S_val) hbhZ.le
      exact mul_le_mul_of_nonneg_left hy.2 hn
    have h2 : (fdivLo (S_val * S_val) b.h : ℝ) * ((S_val : ℝ) * y) ≤ (S_val : ℝ) * y⁻¹ * ((S_val : ℝ) * y) := by
      calc (fdivLo (S_val * S_val) b.h : ℝ) * ((S_val : ℝ) * y)
          ≤ (fdivLo (S_val * S_val) b.h : ℝ) * b.h := h1
        _ ≤ (S_val : ℝ) * S_val := hfl
        _ = (S_val : ℝ) * y⁻¹ * ((S_val : ℝ) * y) := by field_simp [hyne]
    exact le_of_mul_le_mul_right h2 (mul_pos hs hypos)
  · have h1 : (fdivHi (S_val * S_val) b.l : ℝ) * b.l ≤ (fdivHi (S_val * S_val) b.l : ℝ) * ((S_val : ℝ) * y) := by
      have hn : (0 : ℝ) ≤ fdivHi (S_val * S_val) b.l := by
        have hpos : (0 : ℝ) < (S_val : ℝ) * S_val := mul_pos hs hs
        nlinarith [hfh, hblR]
      exact mul_le_mul_of_nonneg_left hy.1 hn
    have h2 : (S_val : ℝ) * y⁻¹ * ((S_val : ℝ) * y) ≤ (fdivHi (S_val * S_val) b.l : ℝ) * ((S_val : ℝ) * y) := by
      calc (S_val : ℝ) * y⁻¹ * ((S_val : ℝ) * y)
          = (S_val : ℝ) * S_val := by field_simp [hyne]
        _ ≤ (fdivHi (S_val * S_val) b.l : ℝ) * b.l := hfh
        _ ≤ (fdivHi (S_val * S_val) b.l : ℝ) * ((S_val : ℝ) * y) := h1
    exact le_of_mul_le_mul_right h2 (mul_pos hs hypos)

lemma inIV_sqrt {a : IV} {x : ℝ} (hx : InIV a x) (hx0 : 0 ≤ x) : InIV (ivSqrt a) (Real.sqrt x) := by
  have hs := S_posR
  have hsq : (S_val : ℝ) * Real.sqrt x ≥ 0 := mul_nonneg hs.le (Real.sqrt_nonneg x)
  unfold InIV ivSqrt
  constructor <;> dsimp only
  · split_ifs with hl
    · simp; exact hsq
    · have hl0 : 0 < a.l := lt_of_not_ge hl
      have hmr : ((ivSqrtLo (a.l.toNat * S_nat) : ℝ) ^ 2) ≤ ((a.l.toNat * S_nat : ℕ) : ℝ) := by
        exact_mod_cast ivSqrtLo_sq_le _
      have hto : ((a.l.toNat : ℕ) : ℝ) = (a.l : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hl0)
      have hcalc : ((a.l.toNat * S_nat : ℕ) : ℝ) = (a.l : ℝ) * (S_val : ℝ) := by push_cast; rw [hto, S_nat_eq]
      rw [hcalc] at hmr
      have hsq_le : (ivSqrtLo (a.l.toNat * S_nat) : ℝ) ^ 2 ≤ ((S_val : ℝ) * Real.sqrt x) ^ 2 :=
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

lemma pos_of_inIV_pos {I : IV} {x : ℝ} (hx : InIV I x) (hl : 0 < I.l) : 0 < x := by
  have hlR : (0 : ℝ) < (I.l : ℝ) := by exact_mod_cast hl
  have hs := S_posR
  nlinarith [hx.1]

def sq3IV : IV := ivSqrt (ivC (3 * S_val))
def sq7IV : IV := ivSqrt (ivC (7 * S_val))
def sq14IV : IV := ivSqrt (ivC (14 * S_val))
def sixInvIV : IV := ivInv (ivC (6 * S_val))
def threeInvIV : IV := ivInv (ivC (3 * S_val))
def halfIV : IV := ivC (S_val / 2)

lemma inIV_sq3 : InIV sq3IV (Real.sqrt 3) :=
  inIV_sqrt (inIV_c (3 * S_val) 3 (by push_cast; ring)) (by norm_num)
lemma inIV_sq7 : InIV sq7IV (Real.sqrt 7) :=
  inIV_sqrt (inIV_c (7 * S_val) 7 (by push_cast; ring)) (by norm_num)
lemma inIV_sq14 : InIV sq14IV (Real.sqrt 14) :=
  inIV_sqrt (inIV_c (14 * S_val) 14 (by push_cast; ring)) (by norm_num)
lemma inIV_sixInv : InIV sixInvIV ((6 : ℝ)⁻¹) :=
  inIV_inv (inIV_c (6 * S_val) 6 (by push_cast; ring)) (by unfold S_val; decide)
lemma inIV_threeInv : InIV threeInvIV ((3 : ℝ)⁻¹) :=
  inIV_inv (inIV_c (3 * S_val) 3 (by push_cast; ring)) (by unfold S_val; decide)
lemma inIV_half : InIV halfIV (1 / 2 : ℝ) :=
  inIV_c (S_val / 2) (1 / 2) (by unfold S_val; norm_num)

/-! ## 2-Jet Interval Arithmetic and Smooth RJet Functions -/

structure J where
  v : IV
  d : IV
  h : IV
  deriving DecidableEq, Repr, Inhabited

def jC (c : IV) : J := ⟨c, ivC 0, ivC 0⟩
def jVar (t : IV) : J := ⟨t, ivC S_val, ivC 0⟩
def jAdd (a b : J) : J := ⟨ivAdd a.v b.v, ivAdd a.d b.d, ivAdd a.h b.h⟩
def jSub (a b : J) : J := ⟨ivSub a.v b.v, ivSub a.d b.d, ivSub a.h b.h⟩
def jNeg (a : J) : J := ⟨ivNeg a.v, ivNeg a.d, ivNeg a.h⟩

def jMul (a b : J) : J :=
  ⟨ivMul a.v b.v,
   ivAdd (ivMul a.d b.v) (ivMul a.v b.d),
   ivAdd (ivAdd (ivMul a.h b.v) (ivMul (ivC (2 * S_val)) (ivMul a.d b.d))) (ivMul a.v b.h)⟩

def jSq (a : J) : J :=
  ⟨ivSq a.v, ivMul (ivC (2 * S_val)) (ivMul a.d a.v),
   ivMul (ivC (2 * S_val)) (ivAdd (ivMul a.h a.v) (ivSq a.d))⟩

def jInv (a : J) : J :=
  let v := ivInv a.v
  let v2 := ivSq v
  let v3 := ivMul v2 v
  ⟨v, ivNeg (ivMul a.d v2), ivSub (ivMul (ivMul (ivC (2 * S_val)) (ivSq a.d)) v3) (ivMul a.h v2)⟩

def jSqrt (a : J) : J :=
  let v := ivSqrt a.v
  let tv := ivMul (ivC (2 * S_val)) v
  let fv3 := ivMul (ivMul (ivC (4 * S_val)) (ivSq v)) v
  ⟨v, ivMul a.d (ivInv tv), ivSub (ivMul a.h (ivInv tv)) (ivMul (ivSq a.d) (ivInv fv3))⟩

abbrev RJet := (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)

noncomputable def rC (x : ℝ) : RJet := (fun _ => x, fun _ => 0, fun _ => 0)
noncomputable def rVar : RJet := (id, fun _ => 1, fun _ => 0)
noncomputable def rAdd (a b : RJet) : RJet :=
  (fun t => a.1 t + b.1 t, fun t => a.2.1 t + b.2.1 t, fun t => a.2.2 t + b.2.2 t)
noncomputable def rSub (a b : RJet) : RJet :=
  (fun t => a.1 t - b.1 t, fun t => a.2.1 t - b.2.1 t, fun t => a.2.2 t - b.2.2 t)
noncomputable def rNeg (a : RJet) : RJet :=
  (fun t => -a.1 t, fun t => -a.2.1 t, fun t => -a.2.2 t)
noncomputable def rMul (a b : RJet) : RJet :=
  (fun t => a.1 t * b.1 t,
   fun t => a.2.1 t * b.1 t + a.1 t * b.2.1 t,
   fun t => a.2.2 t * b.1 t + 2 * (a.2.1 t * b.2.1 t) + a.1 t * b.2.2 t)
noncomputable def rSq (a : RJet) : RJet :=
  (fun t => a.1 t * a.1 t, fun t => 2 * (a.2.1 t * a.1 t),
   fun t => 2 * (a.2.2 t * a.1 t + a.2.1 t * a.2.1 t))
noncomputable def rInv (a : RJet) : RJet :=
  (fun t => (a.1 t)⁻¹,
   fun t => -(a.2.1 t * ((a.1 t)⁻¹ * (a.1 t)⁻¹)),
   fun t => 2 * (a.2.1 t * a.2.1 t) * ((a.1 t)⁻¹ * (a.1 t)⁻¹ * (a.1 t)⁻¹) - a.2.2 t * ((a.1 t)⁻¹ * (a.1 t)⁻¹))
noncomputable def rSqrt (a : RJet) : RJet :=
  (fun t => Real.sqrt (a.1 t),
   fun t => a.2.1 t * (2 * Real.sqrt (a.1 t))⁻¹,
   fun t => a.2.2 t * (2 * Real.sqrt (a.1 t))⁻¹ -
     (a.2.1 t * a.2.1 t) * (4 * (Real.sqrt (a.1 t) * Real.sqrt (a.1 t)) * Real.sqrt (a.1 t))⁻¹)

def HasJ (j : J) (r : RJet) (t : ℝ) : Prop :=
  HasDerivAt r.1 (r.2.1 t) t ∧ HasDerivAt r.2.1 (r.2.2 t) t ∧
  InIV j.v (r.1 t) ∧ InIV j.d (r.2.1 t) ∧ InIV j.h (r.2.2 t)

lemma hasJ_c {c : IV} {x : ℝ} (hc : InIV c x) (t : ℝ) : HasJ (jC c) (rC x) t :=
  ⟨hasDerivAt_const t x, hasDerivAt_const t 0, hc, inIV_zero, inIV_zero⟩

lemma hasJ_var {I : IV} {t : ℝ} (ht : InIV I t) : HasJ (jVar I) rVar t :=
  ⟨hasDerivAt_id t, hasDerivAt_const t (1 : ℝ), ht, inIV_one, inIV_zero⟩

lemma hasJ_add {a b : J} {ra rb : RJet} {t : ℝ} (ha : HasJ a ra t) (hb : HasJ b rb t) :
    HasJ (jAdd a b) (rAdd ra rb) t :=
  ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, inIV_add ha.2.2.1 hb.2.2.1,
   inIV_add ha.2.2.2.1 hb.2.2.2.1, inIV_add ha.2.2.2.2 hb.2.2.2.2⟩

lemma hasJ_sub {a b : J} {ra rb : RJet} {t : ℝ} (ha : HasJ a ra t) (hb : HasJ b rb t) :
    HasJ (jSub a b) (rSub ra rb) t :=
  ⟨ha.1.sub hb.1, ha.2.1.sub hb.2.1, inIV_sub ha.2.2.1 hb.2.2.1,
   inIV_sub ha.2.2.2.1 hb.2.2.2.1, inIV_sub ha.2.2.2.2 hb.2.2.2.2⟩

lemma hasJ_neg {a : J} {ra : RJet} {t : ℝ} (ha : HasJ a ra t) :
    HasJ (jNeg a) (rNeg ra) t :=
  ⟨ha.1.neg, ha.2.1.neg, inIV_neg ha.2.2.1, inIV_neg ha.2.2.2.1, inIV_neg ha.2.2.2.2⟩

private lemma hasDerivAt_fun_neg {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => -f y) (-f') x := h.neg

private lemma hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y * g y) (f' * g x + f x * g') x := hf.mul hg

private lemma hasDerivAt_sqrt_of_pos {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hx : 0 < f x) :
    HasDerivAt (fun z => Real.sqrt (f z)) (f' / (2 * Real.sqrt (f x))) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hf_slope : Filter.Tendsto (slope f x) (𝓝[≠] x) (𝓝 f') :=
    hasDerivAt_iff_tendsto_slope.mp hf
  have hcont_f : Filter.Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev_pos : ∀ᶠ z in 𝓝[≠] x, 0 < f z := hcont_f.eventually (lt_mem_nhds hx)
  have hev_ne : ∀ᶠ z in 𝓝[≠] x, z ≠ x := eventually_nhdsWithin_of_forall fun _ hz => hz
  have hden : Filter.Tendsto (fun z => Real.sqrt (f z) + Real.sqrt (f x)) (𝓝[≠] x)
      (𝓝 (2 * Real.sqrt (f x))) := by
    have hc1 : Filter.Tendsto (fun z => Real.sqrt (f z)) (𝓝[≠] x) (𝓝 (Real.sqrt (f x))) :=
      hf.continuousAt.sqrt.tendsto.mono_left nhdsWithin_le_nhds
    have hs : Filter.Tendsto (fun z => Real.sqrt (f z) + Real.sqrt (f x)) (𝓝[≠] x)
        (𝓝 (Real.sqrt (f x) + Real.sqrt (f x))) :=
      hc1.add tendsto_const_nhds
    simpa [two_mul] using hs
  have hdiv : Filter.Tendsto (fun z => slope f x z / (Real.sqrt (f z) + Real.sqrt (f x)))
      (𝓝[≠] x) (𝓝 (f' / (2 * Real.sqrt (f x)))) :=
    hf_slope.div hden (by positivity)
  refine hdiv.congr' ?_
  filter_upwards [hev_pos, hev_ne] with z hfz hzx
  rw [slope_def_field, slope_def_field]
  have hsqz : Real.sqrt (f z) ^ 2 = f z := Real.sq_sqrt hfz.le
  have hsqx : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hx.le
  have hsum_pos : 0 < Real.sqrt (f z) + Real.sqrt (f x) :=
    add_pos (Real.sqrt_pos.mpr hfz) (Real.sqrt_pos.mpr hx)
  have hzx_sub : z - x ≠ 0 := sub_ne_zero.mpr hzx
  field_simp [hsum_pos.ne', hzx_sub]
  linarith [hsqz, hsqx]

lemma hasJ_mul {a b : J} {ra rb : RJet} {t : ℝ} (ha : HasJ a ra t) (hb : HasJ b rb t) :
    HasJ (jMul a b) (rMul ra rb) t := by
  refine ⟨ha.1.mul hb.1, ?_, inIV_mul ha.2.2.1 hb.2.2.1,
    inIV_add (inIV_mul ha.2.2.2.1 hb.2.2.1) (inIV_mul ha.2.2.1 hb.2.2.2.1),
    inIV_add (inIV_add (inIV_mul ha.2.2.2.2 hb.2.2.1)
      (inIV_mul inIV_two (inIV_mul ha.2.2.2.1 hb.2.2.2.1))) (inIV_mul ha.2.2.1 hb.2.2.2.2)⟩
  have h1 := (ha.2.1.mul hb.1).add (ha.1.mul hb.2.1)
  exact h1.congr_deriv (by dsimp only [rMul]; ring)

lemma hasJ_sq {a : J} {ra : RJet} {t : ℝ} (ha : HasJ a ra t) :
    HasJ (jSq a) (rSq ra) t := by
  refine ⟨(ha.1.mul ha.1).congr_deriv (by dsimp only [rSq]; ring),
    ((ha.2.1.mul ha.1).const_mul 2).congr_deriv (by dsimp only [rSq]),
    inIV_sq ha.2.2.1, inIV_mul inIV_two (inIV_mul ha.2.2.2.1 ha.2.2.1),
    inIV_mul inIV_two (inIV_add (inIV_mul ha.2.2.2.2 ha.2.2.1) (inIV_sq ha.2.2.2.1))⟩

lemma hasJ_inv {a : J} {ra : RJet} {t : ℝ} (ha : HasJ a ra t) (hpos : 0 < a.v.l) :
    HasJ (jInv a) (rInv ra) t := by
  have htp : 0 < ra.1 t := pos_of_inIV_pos ha.2.2.1 hpos
  have hne : ra.1 t ≠ 0 := htp.ne'
  have hi1 : HasDerivAt (fun y => (ra.1 y)⁻¹) (-(ra.2.1 t * ((ra.1 t)⁻¹ * (ra.1 t)⁻¹))) t := by
    refine (HasDerivAt.inv ha.1 hne).congr_deriv ?_
    rw [div_eq_mul_inv, sq, mul_inv]; ring
  have hi2 : HasDerivAt (fun y => -(ra.2.1 y * ((ra.1 y)⁻¹ * (ra.1 y)⁻¹)))
      (2 * (ra.2.1 t * ra.2.1 t) * ((ra.1 t)⁻¹ * (ra.1 t)⁻¹ * (ra.1 t)⁻¹) -
        ra.2.2 t * ((ra.1 t)⁻¹ * (ra.1 t)⁻¹)) t :=
    (hasDerivAt_fun_neg (hasDerivAt_fun_mul ha.2.1 (hasDerivAt_fun_mul hi1 hi1))).congr_deriv (by ring)
  have hiv := inIV_inv ha.2.2.1 hpos
  have hiv2 := inIV_sq hiv
  have hiv3 := inIV_mul hiv2 hiv
  exact ⟨hi1, hi2, hiv, inIV_neg (inIV_mul ha.2.2.2.1 hiv2),
    inIV_sub (inIV_mul (inIV_mul inIV_two (inIV_sq ha.2.2.2.1)) hiv3) (inIV_mul ha.2.2.2.2 hiv2)⟩

lemma hasJ_sqrt {a : J} {ra : RJet} {t : ℝ} (ha : HasJ a ra t)
    (hpos : 0 < a.v.l)
    (htv : 0 < (ivMul (ivC (2 * S_val)) (ivSqrt a.v)).l)
    (hfv : 0 < (ivMul (ivMul (ivC (4 * S_val)) (ivSq (ivSqrt a.v))) (ivSqrt a.v)).l) :
    HasJ (jSqrt a) (rSqrt ra) t := by
  have htp : 0 < ra.1 t := pos_of_inIV_pos ha.2.2.1 hpos
  have hne : ra.1 t ≠ 0 := htp.ne'
  have hspos : 0 < Real.sqrt (ra.1 t) := Real.sqrt_pos.mpr htp
  have hsne : Real.sqrt (ra.1 t) ≠ 0 := hspos.ne'
  have h2ne : (2 : ℝ) * Real.sqrt (ra.1 t) ≠ 0 := mul_ne_zero two_ne_zero hsne
  have hs1 : HasDerivAt (fun y => Real.sqrt (ra.1 y)) (ra.2.1 t * (2 * Real.sqrt (ra.1 t))⁻¹) t :=
    (hasDerivAt_sqrt_of_pos ha.1 htp).congr_deriv (by rw [div_eq_mul_inv])
  have hs2 : HasDerivAt (fun y => ra.2.1 y * (2 * Real.sqrt (ra.1 y))⁻¹)
      (ra.2.2 t * (2 * Real.sqrt (ra.1 t))⁻¹ -
        (ra.2.1 t * ra.2.1 t) * (4 * (Real.sqrt (ra.1 t) * Real.sqrt (ra.1 t)) * Real.sqrt (ra.1 t))⁻¹) t := by
    have h2s : HasDerivAt (fun y => 2 * Real.sqrt (ra.1 y)) (2 * (ra.2.1 t * (2 * Real.sqrt (ra.1 t))⁻¹)) t :=
      hs1.const_mul 2
    have hinv := HasDerivAt.inv h2s h2ne
    exact (hasDerivAt_fun_mul ha.2.1 hinv).congr_deriv (by
      simp only [Pi.inv_apply]
      field_simp [hsne, h2ne]
      ring)
  have hiv := inIV_sqrt ha.2.2.1 htp.le
  have htv_iv := inIV_mul inIV_two hiv
  have hfv_iv := inIV_mul (inIV_mul inIV_four (inIV_sq hiv)) hiv
  exact ⟨hs1, hs2, hiv, inIV_mul ha.2.2.2.1 (inIV_inv htv_iv htv),
    inIV_sub (inIV_mul ha.2.2.2.2 (inIV_inv htv_iv htv)) (inIV_mul (inIV_sq ha.2.2.2.1) (inIV_inv hfv_iv hfv))⟩

/-! ## Modular coordinate J / RJet definitions & exact linkage -/

def jDenInv (t : IV) : J := jInv (jAdd (jC (ivC S_val)) (jSq (jVar t)))
def jCAlg (t : IV) : J := jMul (jSub (jC (ivC S_val)) (jSq (jVar t))) (jDenInv t)
def jSAlg (t : IV) : J := jMul (jMul (jC (ivC (2 * S_val))) (jVar t)) (jDenInv t)
def jX0 (t : IV) : J := jMul (jSub (jMul (jNeg (jCAlg t)) (jC sq14IV)) (jC (ivC S_val))) (jC sixInvIV)
def jY0 (t : IV) : J := jMul (jMul (jNeg (jSAlg t)) (jC sq7IV)) (jC threeInvIV)
def jX1 (t : IV) : J := jMul (jSub (jMul (jMul (jAdd (jCAlg t) (jMul (jSAlg t) (jC sq3IV))) (jC halfIV)) (jC sq14IV)) (jC (ivC S_val))) (jC sixInvIV)
def jY1 (t : IV) : J := jMul (jMul (jMul (jSub (jSAlg t) (jMul (jCAlg t) (jC sq3IV))) (jC halfIV)) (jC sq7IV)) (jC threeInvIV)
def jX2 (t : IV) : J := jMul (jSub (jMul (jMul (jSub (jCAlg t) (jMul (jSAlg t) (jC sq3IV))) (jC halfIV)) (jC sq14IV)) (jC (ivC S_val))) (jC sixInvIV)
def jY2 (t : IV) : J := jMul (jMul (jMul (jAdd (jSAlg t) (jMul (jCAlg t) (jC sq3IV))) (jC halfIV)) (jC sq7IV)) (jC threeInvIV)
def jZArg0 (t : IV) : J := jSub (jSub (jC (ivC S_val)) (jMul (jX0 t) (jX0 t))) (jMul (jY0 t) (jY0 t))
def jZArg1 (t : IV) : J := jSub (jSub (jC (ivC S_val)) (jMul (jX1 t) (jX1 t))) (jMul (jY1 t) (jY1 t))
def jZArg2 (t : IV) : J := jSub (jSub (jC (ivC S_val)) (jMul (jX2 t) (jX2 t))) (jMul (jY2 t) (jY2 t))

def sqrtArgOk (a : IV) : Bool :=
  decide (0 < a.l) &&
  decide (0 < (ivMul (ivC (2 * S_val)) (ivSqrt a)).l) &&
  decide (0 < (ivMul (ivMul (ivC (4 * S_val)) (ivSq (ivSqrt a))) (ivSqrt a)).l)

def shellsJOk (t : IV) : Bool :=
  sqrtArgOk (jZArg0 t).v && sqrtArgOk (jZArg1 t).v && sqrtArgOk (jZArg2 t).v

def shellsJ (t : IV) : List (J × ℤ) :=
  let two := jC (ivC (2 * S_val))
  let one := jC (ivC S_val)
  let x0 := jX0 t; let y0 := jY0 t; let z0 := jSqrt (jZArg0 t)
  let x1 := jX1 t; let y1 := jY1 t; let z1 := jSqrt (jZArg1 t)
  let x2 := jX2 t; let y2 := jY2 t; let z2 := jSqrt (jZArg2 t)
  let d0 := jSub (jMul two (jAdd (jMul x0 x0) (jMul y0 y0))) one
  let d1 := jSub (jMul two (jAdd (jMul x1 x1) (jMul y1 y1))) one
  let d2 := jSub (jMul two (jAdd (jMul x2 x2) (jMul y2 y2))) one
  let a10 := jAdd (jMul x1 x0) (jMul y1 y0); let b10 := jMul z1 z0
  let a20 := jAdd (jMul x2 x0) (jMul y2 y0); let b20 := jMul z2 z0
  let a21 := jAdd (jMul x2 x1) (jMul y2 y1); let b21 := jMul z2 z1
  [(x0, 2), (d0, 1), (x1, 2), (d1, 1), (x2, 2), (d2, 1),
   (jAdd a10 b10, 2), (jSub a10 b10, 2),
   (jAdd a20 b20, 2), (jSub a20 b20, 2),
   (jAdd a21 b21, 2), (jSub a21 b21, 2)]

noncomputable def rDenInv : RJet := rInv (rAdd (rC 1) (rSq rVar))
noncomputable def rCAlg : RJet := rMul (rSub (rC 1) (rSq rVar)) rDenInv
noncomputable def rSAlg : RJet := rMul (rMul (rC 2) rVar) rDenInv
noncomputable def rX0 : RJet := rMul (rSub (rMul (rNeg rCAlg) (rC (Real.sqrt 14))) (rC 1)) (rC ((6 : ℝ)⁻¹))
noncomputable def rY0 : RJet := rMul (rMul (rNeg rSAlg) (rC (Real.sqrt 7))) (rC ((3 : ℝ)⁻¹))
noncomputable def rX1 : RJet := rMul (rSub (rMul (rMul (rAdd rCAlg (rMul rSAlg (rC (Real.sqrt 3)))) (rC (1 / 2))) (rC (Real.sqrt 14))) (rC 1)) (rC ((6 : ℝ)⁻¹))
noncomputable def rY1 : RJet := rMul (rMul (rMul (rSub rSAlg (rMul rCAlg (rC (Real.sqrt 3)))) (rC (1 / 2))) (rC (Real.sqrt 7))) (rC ((3 : ℝ)⁻¹))
noncomputable def rX2 : RJet := rMul (rSub (rMul (rMul (rSub rCAlg (rMul rSAlg (rC (Real.sqrt 3)))) (rC (1 / 2))) (rC (Real.sqrt 14))) (rC 1)) (rC ((6 : ℝ)⁻¹))
noncomputable def rY2 : RJet := rMul (rMul (rMul (rAdd rSAlg (rMul rCAlg (rC (Real.sqrt 3)))) (rC (1 / 2))) (rC (Real.sqrt 7))) (rC ((3 : ℝ)⁻¹))
noncomputable def rZArg0 : RJet := rSub (rSub (rC 1) (rMul rX0 rX0)) (rMul rY0 rY0)
noncomputable def rZArg1 : RJet := rSub (rSub (rC 1) (rMul rX1 rX1)) (rMul rY1 rY1)
noncomputable def rZArg2 : RJet := rSub (rSub (rC 1) (rMul rX2 rX2)) (rMul rY2 rY2)

noncomputable def rShell0 : RJet := rX0
noncomputable def rShell11 : RJet :=
  rSub (rAdd (rMul rX2 rX1) (rMul rY2 rY1)) (rMul (rSqrt rZArg2) (rSqrt rZArg1))

noncomputable def shellsRJet : List (RJet × ℤ) :=
  let two := rC 2
  let one := rC 1
  let z0 := rSqrt rZArg0; let z1 := rSqrt rZArg1; let z2 := rSqrt rZArg2
  let d0 := rSub (rMul two (rAdd (rMul rX0 rX0) (rMul rY0 rY0))) one
  let d1 := rSub (rMul two (rAdd (rMul rX1 rX1) (rMul rY1 rY1))) one
  let d2 := rSub (rMul two (rAdd (rMul rX2 rX2) (rMul rY2 rY2))) one
  let a10 := rAdd (rMul rX1 rX0) (rMul rY1 rY0); let b10 := rMul z1 z0
  let a20 := rAdd (rMul rX2 rX0) (rMul rY2 rY0); let b20 := rMul z2 z0
  [(rShell0, 2), (d0, 1), (rX1, 2), (d1, 1), (rX2, 2), (d2, 1),
   (rAdd a10 b10, 2), (rSub a10 b10, 2),
   (rAdd a20 b20, 2), (rSub a20 b20, 2),
   (rAdd (rAdd (rMul rX2 rX1) (rMul rY2 rY1)) (rMul z2 z1), 2), (rShell11, 2)]

lemma hasJ_denInv {t : IV} {v : ℝ} (hv : InIV t v) : HasJ (jDenInv t) rDenInv v := by
  have h1 : 0 < (jAdd (jC (ivC S_val)) (jSq (jVar t))).v.l := by
    unfold jAdd jC jSq jVar ivAdd ivC; dsimp only
    have := ivSq_l_nonneg t
    have := S_posZ
    omega
  exact hasJ_inv (hasJ_add (hasJ_c inIV_one v) (hasJ_sq (hasJ_var hv))) h1

lemma hasJ_cAlg {t : IV} {v : ℝ} (hv : InIV t v) : HasJ (jCAlg t) rCAlg v :=
  hasJ_mul (hasJ_sub (hasJ_c inIV_one v) (hasJ_sq (hasJ_var hv))) (hasJ_denInv hv)

lemma hasJ_sAlg {t : IV} {v : ℝ} (hv : InIV t v) : HasJ (jSAlg t) rSAlg v :=
  hasJ_mul (hasJ_mul (hasJ_c inIV_two v) (hasJ_var hv)) (hasJ_denInv hv)

lemma hasJ_x0 {t : IV} {v : ℝ} (hv : InIV t v) : HasJ (jX0 t) rX0 v :=
  hasJ_mul (hasJ_sub (hasJ_mul (hasJ_neg (hasJ_cAlg hv)) (hasJ_c inIV_sq14 v)) (hasJ_c inIV_one v)) (hasJ_c inIV_sixInv v)
lemma hasJ_y0 {t : IV} {v : ℝ} (hv : InIV t v) : HasJ (jY0 t) rY0 v :=
  hasJ_mul (hasJ_mul (hasJ_neg (hasJ_sAlg hv)) (hasJ_c inIV_sq7 v)) (hasJ_c inIV_threeInv v)
lemma hasJ_x1 {t : IV} {v : ℝ} (hv : InIV t v) : HasJ (jX1 t) rX1 v :=
  hasJ_mul (hasJ_sub (hasJ_mul (hasJ_mul (hasJ_add (hasJ_cAlg hv) (hasJ_mul (hasJ_sAlg hv) (hasJ_c inIV_sq3 v))) (hasJ_c inIV_half v)) (hasJ_c inIV_sq14 v)) (hasJ_c inIV_one v)) (hasJ_c inIV_sixInv v)
lemma hasJ_y1 {t : IV} {v : ℝ} (hv : InIV t v) : HasJ (jY1 t) rY1 v :=
  hasJ_mul (hasJ_mul (hasJ_mul (hasJ_sub (hasJ_sAlg hv) (hasJ_mul (hasJ_cAlg hv) (hasJ_c inIV_sq3 v))) (hasJ_c inIV_half v)) (hasJ_c inIV_sq7 v)) (hasJ_c inIV_threeInv v)
lemma hasJ_x2 {t : IV} {v : ℝ} (hv : InIV t v) : HasJ (jX2 t) rX2 v :=
  hasJ_mul (hasJ_sub (hasJ_mul (hasJ_mul (hasJ_sub (hasJ_cAlg hv) (hasJ_mul (hasJ_sAlg hv) (hasJ_c inIV_sq3 v))) (hasJ_c inIV_half v)) (hasJ_c inIV_sq14 v)) (hasJ_c inIV_one v)) (hasJ_c inIV_sixInv v)
lemma hasJ_y2 {t : IV} {v : ℝ} (hv : InIV t v) : HasJ (jY2 t) rY2 v :=
  hasJ_mul (hasJ_mul (hasJ_mul (hasJ_add (hasJ_sAlg hv) (hasJ_mul (hasJ_cAlg hv) (hasJ_c inIV_sq3 v))) (hasJ_c inIV_half v)) (hasJ_c inIV_sq7 v)) (hasJ_c inIV_threeInv v)

lemma hasJ_zArg0 {t : IV} {v : ℝ} (hv : InIV t v) : HasJ (jZArg0 t) rZArg0 v :=
  hasJ_sub (hasJ_sub (hasJ_c inIV_one v) (hasJ_mul (hasJ_x0 hv) (hasJ_x0 hv))) (hasJ_mul (hasJ_y0 hv) (hasJ_y0 hv))
lemma hasJ_zArg1 {t : IV} {v : ℝ} (hv : InIV t v) : HasJ (jZArg1 t) rZArg1 v :=
  hasJ_sub (hasJ_sub (hasJ_c inIV_one v) (hasJ_mul (hasJ_x1 hv) (hasJ_x1 hv))) (hasJ_mul (hasJ_y1 hv) (hasJ_y1 hv))
lemma hasJ_zArg2 {t : IV} {v : ℝ} (hv : InIV t v) : HasJ (jZArg2 t) rZArg2 v :=
  hasJ_sub (hasJ_sub (hasJ_c inIV_one v) (hasJ_mul (hasJ_x2 hv) (hasJ_x2 hv))) (hasJ_mul (hasJ_y2 hv) (hasJ_y2 hv))

lemma sqrtArgOk_elim {a : IV} (h : sqrtArgOk a = true) :
    0 < a.l ∧ 0 < (ivMul (ivC (2 * S_val)) (ivSqrt a)).l ∧
    0 < (ivMul (ivMul (ivC (4 * S_val)) (ivSq (ivSqrt a))) (ivSqrt a)).l := by
  unfold sqrtArgOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma shellsJ_hasJ {t : IV} (hok : shellsJOk t = true) {v : ℝ} (hv : InIV t v) :
    List.Forall₂ (fun p q => HasJ p.1 q.1 v ∧ p.2 = q.2) (shellsJ t) shellsRJet := by
  unfold shellsJOk at hok
  simp only [Bool.and_eq_true] at hok
  have hok0 := sqrtArgOk_elim hok.1.1
  have hok1 := sqrtArgOk_elim hok.1.2
  have hok2 := sqrtArgOk_elim hok.2
  have hx0 := hasJ_x0 hv; have hy0 := hasJ_y0 hv
  have hx1 := hasJ_x1 hv; have hy1 := hasJ_y1 hv
  have hx2 := hasJ_x2 hv; have hy2 := hasJ_y2 hv
  have hz0 := hasJ_sqrt (hasJ_zArg0 hv) hok0.1 hok0.2.1 hok0.2.2
  have hz1 := hasJ_sqrt (hasJ_zArg1 hv) hok1.1 hok1.2.1 hok1.2.2
  have hz2 := hasJ_sqrt (hasJ_zArg2 hv) hok2.1 hok2.2.1 hok2.2.2
  have htwo := hasJ_c inIV_two v
  have hone := hasJ_c inIV_one v
  have hd0 := hasJ_sub (hasJ_mul htwo (hasJ_add (hasJ_mul hx0 hx0) (hasJ_mul hy0 hy0))) hone
  have hd1 := hasJ_sub (hasJ_mul htwo (hasJ_add (hasJ_mul hx1 hx1) (hasJ_mul hy1 hy1))) hone
  have hd2 := hasJ_sub (hasJ_mul htwo (hasJ_add (hasJ_mul hx2 hx2) (hasJ_mul hy2 hy2))) hone
  have ha10 := hasJ_add (hasJ_mul hx1 hx0) (hasJ_mul hy1 hy0); have hb10 := hasJ_mul hz1 hz0
  have ha20 := hasJ_add (hasJ_mul hx2 hx0) (hasJ_mul hy2 hy0); have hb20 := hasJ_mul hz2 hz0
  have ha21 := hasJ_add (hasJ_mul hx2 hx1) (hasJ_mul hy2 hy1); have hb21 := hasJ_mul hz2 hz1
  unfold shellsJ shellsRJet rShell0 rShell11
  repeat' apply List.Forall₂.cons
  · exact ⟨hx0, rfl⟩
  · exact ⟨hd0, rfl⟩
  · exact ⟨hx1, rfl⟩
  · exact ⟨hd1, rfl⟩
  · exact ⟨hx2, rfl⟩
  · exact ⟨hd2, rfl⟩
  · exact ⟨hasJ_add ha10 hb10, rfl⟩
  · exact ⟨hasJ_sub ha10 hb10, rfl⟩
  · exact ⟨hasJ_add ha20 hb20, rfl⟩
  · exact ⟨hasJ_sub ha20 hb20, rfl⟩
  · exact ⟨hasJ_add ha21 hb21, rfl⟩
  · exact ⟨hasJ_sub ha21 hb21, rfl⟩
  · exact List.Forall₂.nil

noncomputable def pCoords (v : ℝ) (j : ℕ) : ℝ × ℝ :=
  let a := Real.pi + 2 * Real.arctan v + (j : ℝ) * (2 * Real.pi / 3)
  ((-1 + Real.sqrt 14 * Real.cos a) / 6, Real.sqrt 7 * Real.sin a / 3)

noncomputable def zCoord (p : ℝ × ℝ) : ℝ := Real.sqrt (1 - p.1 * p.1 - p.2 * p.2)

noncomputable def shellsR (v : ℝ) : List (ℝ × ℤ) :=
  let (x0, y0) := pCoords v 0
  let (x1, y1) := pCoords v 1
  let (x2, y2) := pCoords v 2
  let z0 := zCoord (x0, y0)
  let z1 := zCoord (x1, y1)
  let z2 := zCoord (x2, y2)
  let d0 := 2 * (x0 * x0 + y0 * y0) - 1
  let d1 := 2 * (x1 * x1 + y1 * y1) - 1
  let d2 := 2 * (x2 * x2 + y2 * y2) - 1
  let a10 := x1 * x0 + y1 * y0; let b10 := z1 * z0
  let a20 := x2 * x0 + y2 * y0; let b20 := z2 * z0
  let a21 := x2 * x1 + y2 * y1; let b21 := z2 * z1
  [(x0, 2), (d0, 1), (x1, 2), (d1, 1), (x2, 2), (d2, 1),
   (a10 + b10, 2), (a10 - b10, 2),
   (a20 + b20, 2), (a20 - b20, 2),
   (a21 + b21, 2), (a21 - b21, 2)]

lemma cos_pi_add_two_arctan (v : ℝ) :
    Real.cos (Real.pi + 2 * Real.arctan v) = -(1 - v * v) * (1 + v * v)⁻¹ := by
  rw [add_comm Real.pi _, Real.cos_add_pi]
  have hc : Real.cos (Real.arctan v) = 1 / Real.sqrt (1 + v ^ 2) := Real.cos_arctan v
  have hs : Real.sin (Real.arctan v) = v / Real.sqrt (1 + v ^ 2) := Real.sin_arctan v
  rw [two_mul, Real.cos_add, hc, hs]
  have h1 : 0 < 1 + v ^ 2 := by positivity
  have hsq : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt h1.le
  field_simp; rw [hsq]

lemma sin_pi_add_two_arctan (v : ℝ) :
    Real.sin (Real.pi + 2 * Real.arctan v) = -(2 * v) * (1 + v * v)⁻¹ := by
  rw [add_comm Real.pi _, Real.sin_add_pi]
  have hc : Real.cos (Real.arctan v) = 1 / Real.sqrt (1 + v ^ 2) := Real.cos_arctan v
  have hs : Real.sin (Real.arctan v) = v / Real.sqrt (1 + v ^ 2) := Real.sin_arctan v
  rw [two_mul, Real.sin_add, hc, hs]
  have h1 : 0 < 1 + v ^ 2 := by positivity
  have hsq : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt h1.le
  field_simp; rw [hsq]; ring

lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma cos_four_pi_div_three : Real.cos (2 * (2 * Real.pi / 3)) = -1 / 2 := by
  rw [show (2 * (2 * Real.pi / 3) : ℝ) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num

lemma sin_four_pi_div_three : Real.sin (2 * (2 * Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
  rw [show (2 * (2 * Real.pi / 3) : ℝ) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]

private lemma rX0_val (v : ℝ) : rX0.1 v = (pCoords v 0).1 := by
  simp only [rX0, rNeg, rCAlg, rDenInv, rInv, rAdd, rSub, rMul, rSq, rC, rVar, id_eq, pCoords,
    Nat.cast_zero, zero_mul, add_zero, cos_pi_add_two_arctan]; ring
private lemma rY0_val (v : ℝ) : rY0.1 v = (pCoords v 0).2 := by
  simp only [rY0, rNeg, rSAlg, rDenInv, rInv, rAdd, rMul, rSq, rC, rVar, id_eq, pCoords,
    Nat.cast_zero, zero_mul, add_zero, sin_pi_add_two_arctan]; ring
private lemma rX1_val (v : ℝ) : rX1.1 v = (pCoords v 1).1 := by
  simp only [rX1, rCAlg, rSAlg, rDenInv, rInv, rAdd, rSub, rMul, rSq, rC, rVar, id_eq, pCoords,
    Nat.cast_one, one_mul]
  rw [Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three, cos_pi_add_two_arctan, sin_pi_add_two_arctan]; ring
private lemma rY1_val (v : ℝ) : rY1.1 v = (pCoords v 1).2 := by
  simp only [rY1, rCAlg, rSAlg, rDenInv, rInv, rAdd, rSub, rMul, rSq, rC, rVar, id_eq, pCoords,
    Nat.cast_one, one_mul]
  rw [Real.sin_add, cos_two_pi_div_three, sin_two_pi_div_three, cos_pi_add_two_arctan, sin_pi_add_two_arctan]; ring
private lemma rX2_val (v : ℝ) : rX2.1 v = (pCoords v 2).1 := by
  simp only [rX2, rCAlg, rSAlg, rDenInv, rInv, rAdd, rSub, rMul, rSq, rC, rVar, id_eq, pCoords,
    Nat.cast_ofNat]
  rw [Real.cos_add, cos_four_pi_div_three, sin_four_pi_div_three, cos_pi_add_two_arctan, sin_pi_add_two_arctan]; ring
private lemma rY2_val (v : ℝ) : rY2.1 v = (pCoords v 2).2 := by
  simp only [rY2, rCAlg, rSAlg, rDenInv, rInv, rAdd, rSub, rMul, rSq, rC, rVar, id_eq, pCoords,
    Nat.cast_ofNat]
  rw [Real.sin_add, cos_four_pi_div_three, sin_four_pi_div_three, cos_pi_add_two_arctan, sin_pi_add_two_arctan]; ring
private lemma rZ0_val (v : ℝ) : (rSqrt rZArg0).1 v = zCoord (pCoords v 0) := by
  simp only [rSqrt, rZArg0, rSub, rMul, rC, rX0_val, rY0_val, zCoord]
private lemma rZ1_val (v : ℝ) : (rSqrt rZArg1).1 v = zCoord (pCoords v 1) := by
  simp only [rSqrt, rZArg1, rSub, rMul, rC, rX1_val, rY1_val, zCoord]
private lemma rZ2_val (v : ℝ) : (rSqrt rZArg2).1 v = zCoord (pCoords v 2) := by
  simp only [rSqrt, rZArg2, rSub, rMul, rC, rX2_val, rY2_val, zCoord]

lemma shellsRJet_val (v : ℝ) :
    shellsRJet.map (fun p => (p.1.1 v, p.2)) = shellsR v := by
  unfold shellsRJet shellsR rShell0 rShell11
  simp only [List.map_cons, List.map_nil, rAdd, rSub, rMul, rC,
    rX0_val, rY0_val, rX1_val, rY1_val, rX2_val, rY2_val, rZ0_val, rZ1_val, rZ2_val]

private lemma pCoords_neg (v : ℝ) :
    (pCoords (-v) 0).1 = (pCoords v 0).1 ∧ (pCoords (-v) 0).2 = -(pCoords v 0).2 ∧
    (pCoords (-v) 1).1 = (pCoords v 2).1 ∧ (pCoords (-v) 1).2 = -(pCoords v 2).2 ∧
    (pCoords (-v) 2).1 = (pCoords v 1).1 ∧ (pCoords (-v) 2).2 = -(pCoords v 1).2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pCoords, Real.arctan_neg, Nat.cast_zero, zero_mul, add_zero]
    rw [show Real.pi + 2 * -Real.arctan v = 2 * Real.pi - (Real.pi + 2 * Real.arctan v) by ring, Real.cos_two_pi_sub]
  · simp only [pCoords, Real.arctan_neg, Nat.cast_zero, zero_mul, add_zero]
    rw [show Real.pi + 2 * -Real.arctan v = 2 * Real.pi - (Real.pi + 2 * Real.arctan v) by ring, Real.sin_two_pi_sub]
    ring
  · simp only [pCoords, Real.arctan_neg, Nat.cast_one, one_mul, Nat.cast_ofNat]
    have h4 : Real.cos (Real.pi + 2 * -Real.arctan v + 2 * Real.pi / 3) =
        Real.cos (2 * Real.pi - (Real.pi + 2 * Real.arctan v + 2 * (2 * Real.pi / 3) - 2 * Real.pi)) := by
      congr 1; ring
    rw [h4, Real.cos_two_pi_sub, show Real.pi + 2 * Real.arctan v + 2 * (2 * Real.pi / 3) - 2 * Real.pi =
      (Real.pi + 2 * Real.arctan v + 2 * (2 * Real.pi / 3)) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  · simp only [pCoords, Real.arctan_neg, Nat.cast_one, one_mul, Nat.cast_ofNat]
    have h4 : Real.sin (Real.pi + 2 * -Real.arctan v + 2 * Real.pi / 3) =
        Real.sin (2 * Real.pi - (Real.pi + 2 * Real.arctan v + 2 * (2 * Real.pi / 3) - 2 * Real.pi)) := by
      congr 1; ring
    rw [h4, Real.sin_two_pi_sub, show Real.pi + 2 * Real.arctan v + 2 * (2 * Real.pi / 3) - 2 * Real.pi =
      (Real.pi + 2 * Real.arctan v + 2 * (2 * Real.pi / 3)) - 2 * Real.pi by ring, Real.sin_sub_two_pi]
    ring
  · simp only [pCoords, Real.arctan_neg, Nat.cast_one, one_mul, Nat.cast_ofNat]
    have h4 : Real.cos (Real.pi + 2 * -Real.arctan v + 2 * (2 * Real.pi / 3)) =
        Real.cos (2 * Real.pi - (Real.pi + 2 * Real.arctan v + 2 * Real.pi / 3 - 2 * Real.pi)) := by
      congr 1; ring
    rw [h4, Real.cos_two_pi_sub, show Real.pi + 2 * Real.arctan v + 2 * Real.pi / 3 - 2 * Real.pi =
      (Real.pi + 2 * Real.arctan v + 2 * Real.pi / 3) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  · simp only [pCoords, Real.arctan_neg, Nat.cast_one, one_mul, Nat.cast_ofNat]
    have h4 : Real.sin (Real.pi + 2 * -Real.arctan v + 2 * (2 * Real.pi / 3)) =
        Real.sin (2 * Real.pi - (Real.pi + 2 * Real.arctan v + 2 * Real.pi / 3 - 2 * Real.pi)) := by
      congr 1; ring
    rw [h4, Real.sin_two_pi_sub, show Real.pi + 2 * Real.arctan v + 2 * Real.pi / 3 - 2 * Real.pi =
      (Real.pi + 2 * Real.arctan v + 2 * Real.pi / 3) - 2 * Real.pi by ring, Real.sin_sub_two_pi]
    ring

lemma shellsR_neg (v : ℝ) :
    let rs := shellsR v
    let rn := shellsR (-v)
    rn = [rs[0]!, rs[1]!, rs[4]!, rs[5]!, rs[2]!, rs[3]!,
          rs[8]!, rs[9]!, rs[6]!, rs[7]!, rs[10]!, rs[11]!] := by
  rcases pCoords_neg v with ⟨hx0, hy0, hx1, hy1, hx2, hy2⟩
  dsimp only [shellsR]
  rw [hx0, hy0, hx1, hy1, hx2, hy2]
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
  have z0' : zCoord ((pCoords v 0).1, -(pCoords v 0).2) = zCoord ((pCoords v 0).1, (pCoords v 0).2) := by
    unfold zCoord; congr 1; ring
  have z1' : zCoord ((pCoords v 2).1, -(pCoords v 2).2) = zCoord ((pCoords v 2).1, (pCoords v 2).2) := by
    unfold zCoord; congr 1; ring
  have z2' : zCoord ((pCoords v 1).1, -(pCoords v 1).2) = zCoord ((pCoords v 1).1, (pCoords v 1).2) := by
    unfold zCoord; congr 1; ring
  rw [z0', z1', z2']
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> simp <;> ring

/-! ## Calculus, Truncated Sums, Evenness at 0, and Crossing Monotonicity -/

def truncSumR : List (ℝ × ℤ) → ℝ → ℝ
  | [], _ => 0
  | (v, w) :: xs, U => (w : ℝ) * (max 0 (v - U)) ^ 2 + truncSumR xs U

noncomputable def derivSum (u v : ℝ) : ℝ :=
  (shellsRJet.map fun p => (p.2 : ℝ) * (max 0 (p.1.1 v - u) * p.1.2.1 v)).sum

lemma truncSumR_shellsR_neg (v u : ℝ) :
    truncSumR (shellsR (-v)) u = truncSumR (shellsR v) u := by
  have h := shellsR_neg v
  dsimp only at h
  rw [h]
  simp only [shellsR, List.getElem!_cons_zero, List.getElem!_cons_succ, truncSumR]
  ring

lemma hasDerivAt_max_sq (t u : ℝ) :
    HasDerivAt (fun x : ℝ => (max (0 : ℝ) (x - u)) ^ 2) (2 * max (0 : ℝ) (t - u)) t := by
  rcases lt_trichotomy t u with htu | rfl | hut
  · have hev : (fun x : ℝ => (max (0 : ℝ) (x - u)) ^ 2) =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_lt_nhds htu] with x hx
      simp [max_eq_left (sub_nonpos.mpr hx.le)]
    rw [max_eq_left (sub_nonpos.mpr htu.le), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.closedBall_mem_nhds 0 hc] with h hh
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [add_sub_cancel_left, sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs]
    have hmx : 0 ≤ max (0 : ℝ) h := le_max_left _ _
    have hle : max (0 : ℝ) h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    rw [abs_of_nonneg (sq_nonneg _), sq]
    exact le_trans (mul_le_mul hle hle hmx (abs_nonneg h)) (mul_le_mul_of_nonneg_right hh (abs_nonneg h))
  · have hev : (fun x : ℝ => (max (0 : ℝ) (x - u)) ^ 2) =ᶠ[nhds t] (fun x => (x - u) ^ 2) := by
      filter_upwards [eventually_gt_nhds hut] with x hx
      rw [max_eq_right (sub_nonneg.mpr hx.le)]
    have hsub : HasDerivAt (fun x : ℝ => x - u) 1 t := (hasDerivAt_id t).sub_const u
    have hd : HasDerivAt (fun x : ℝ => (x - u) ^ 2) (2 * (t - u)) t := by
      have hm : HasDerivAt (fun x : ℝ => (x - u) * (x - u)) (2 * (t - u)) t :=
        (hasDerivAt_fun_mul hsub hsub).congr_deriv (by ring)
      exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp only [sq])
    rw [max_eq_right (sub_nonneg.mpr hut.le)]
    exact hd.congr_of_eventuallyEq hev

lemma truncSumR_map_eq (l : List (RJet × ℤ)) (v u : ℝ) :
    truncSumR (l.map fun p => (p.1.1 v, p.2)) u =
      (l.map fun p => (p.2 : ℝ) * (max 0 (p.1.1 v - u)) ^ 2).sum := by
  induction l with
  | nil => simp [truncSumR]
  | cons p xs ih => simp only [List.map_cons, truncSumR, List.sum_cons, ih]

private lemma hasDerivAt_truncList {l : List (J × ℤ)} {rs : List (RJet × ℤ)} {v : ℝ}
    (h : List.Forall₂ (fun p q => HasJ p.1 q.1 v ∧ p.2 = q.2) l rs) (u : ℝ) :
    HasDerivAt (fun s => (rs.map fun q => (q.2 : ℝ) * (max 0 (q.1.1 s - u)) ^ 2).sum)
      (2 * (rs.map fun q => (q.2 : ℝ) * (max 0 (q.1.1 v - u) * q.1.2.1 v)).sum) v := by
  induction l generalizing rs with
  | nil =>
    cases h with
    | nil => simp; exact hasDerivAt_const v 0
  | cons p xs ih =>
    cases rs with
    | nil => cases h
    | cons q ys =>
      cases h with
      | cons hp hs =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        have hcomp : HasDerivAt (fun s => (max (0 : ℝ) (q.1.1 s - u)) ^ 2)
            (2 * max (0 : ℝ) (q.1.1 v - u) * q.1.2.1 v) v :=
          (hasDerivAt_max_sq (q.1.1 v) u).comp v hp.1.1
        have ht := (hcomp.const_mul (q.2 : ℝ)).add (ih hs)
        refine ht.congr_deriv ?_
        ring

lemma hasDerivAt_truncSumR {t : IV} (hok : shellsJOk t = true) {v : ℝ} (hv : InIV t v) (u : ℝ) :
    HasDerivAt (fun s => truncSumR (shellsR s) u) (2 * derivSum u v) v := by
  have heq : (fun s => truncSumR (shellsR s) u) =
      fun s => (shellsRJet.map fun q => (q.2 : ℝ) * (max 0 (q.1.1 s - u)) ^ 2).sum := by
    ext s; rw [← shellsRJet_val s, truncSumR_map_eq]
  rw [heq]
  exact hasDerivAt_truncList (shellsJ_hasJ hok hv) u

lemma ref_shellsJOk : shellsJOk (ivC 0) = true := by decide +kernel

lemma derivSum_zero (u : ℝ) : derivSum u 0 = 0 := by
  have hd0 := hasDerivAt_truncSumR ref_shellsJOk inIV_zero u
  have heq : (fun s => truncSumR (shellsR (-s)) u) = fun s => truncSumR (shellsR s) u := by
    ext s; exact truncSumR_shellsR_neg s u
  have hg_neg : HasDerivAt (fun s : ℝ => -s) (-1) (0 : ℝ) := hasDerivAt_neg (0 : ℝ)
  have hd0' : HasDerivAt (fun s => truncSumR (shellsR s) u) (2 * derivSum u 0) (-0) := by
    simpa only [neg_zero] using hd0
  have hd_neg : HasDerivAt (fun s => truncSumR (shellsR (-s)) u) (2 * derivSum u 0 * (-1)) 0 :=
    hd0'.comp (0 : ℝ) hg_neg
  rw [heq] at hd_neg
  have huniq := hd0.unique hd_neg
  linarith

private lemma shellsRJet_length : shellsRJet.length = 12 := rfl
private lemma shellsRJet_get0 : (shellsRJet[0]!).1 = rShell0 := rfl
private lemma shellsRJet_get11 : (shellsRJet[11]!).1 = rShell11 := rfl

private lemma forall2_nth {l : List (J × ℤ)} {rs : List (RJet × ℤ)} {v : ℝ}
    (h : List.Forall₂ (fun p q => HasJ p.1 q.1 v ∧ p.2 = q.2) l rs) :
    ∀ {i : ℕ}, i < rs.length → HasJ (l[i]!).1 (rs[i]!).1 v := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hp _ ih =>
    intro i hi
    cases i with
    | zero => exact hp.1
    | succ k => exact ih (by simpa using hi)

private lemma deriv0_eq_zero_of_even {f f' : ℝ → ℝ}
    (heven : ∀ s : ℝ, f (-s) = f s) (hd : HasDerivAt f (f' 0) 0) : f' 0 = 0 := by
  have hg_neg : HasDerivAt (fun s : ℝ => -s) (-1) (0 : ℝ) := hasDerivAt_neg (0 : ℝ)
  have hd' : HasDerivAt f (f' 0) (-0) := by rwa [neg_zero]
  have hdn : HasDerivAt (fun s => f (-s)) (f' 0 * (-1)) 0 := hd'.comp (0 : ℝ) hg_neg
  have heq : (fun s => f (-s)) = f := funext heven
  rw [heq] at hdn
  linarith [hd.unique hdn]

lemma r0_r11_even_deriv0 :
    ((shellsRJet[0]!).1.2.1 0 = 0) ∧ ((shellsRJet[11]!).1.2.1 0 = 0) := by
  have h01 : ∀ s : ℝ, (shellsRJet[0]!).1.1 (-s) = (shellsRJet[0]!).1.1 s := fun s => by
    rw [shellsRJet_get0, rShell0, rX0_val, rX0_val, (pCoords_neg s).1]
  have h11 : ∀ s : ℝ, (shellsRJet[11]!).1.1 (-s) = (shellsRJet[11]!).1.1 s := fun s => by
    rw [shellsRJet_get11]
    simp only [rShell11, rSub, rAdd, rMul, rX1_val, rX2_val, rY1_val, rY2_val, rZ1_val, rZ2_val, zCoord]
    rcases pCoords_neg s with ⟨_, _, hx1, hy1, hx2, hy2⟩
    rw [hx1, hy1, hx2, hy2, neg_mul_neg, neg_mul_neg]
    ring
  have hs := shellsJ_hasJ ref_shellsJOk inIV_zero
  have hd0 : HasDerivAt (shellsRJet[0]!).1.1 ((shellsRJet[0]!).1.2.1 0) 0 :=
    (forall2_nth hs (by rw [shellsRJet_length]; omega)).1
  have hd11 : HasDerivAt (shellsRJet[11]!).1.1 ((shellsRJet[11]!).1.2.1 0) 0 :=
    (forall2_nth hs (by rw [shellsRJet_length]; omega)).1
  exact ⟨deriv0_eq_zero_of_even h01 hd0, deriv0_eq_zero_of_even h11 hd11⟩

/-! ## Interval Checking Tree & Crossing Monotonicity Proof -/

def termLower (j : J) (ul uh : ℤ) : ℤ :=
  if j.v.h ≤ ul then 0
  else
    let xd2 := ivSq j.d
    let prd := ivMul ⟨max 0 (j.v.l - uh), max 0 (j.v.h - ul)⟩ j.h
    let v := xd2.l + prd.l
    if j.v.l ≤ uh then min 0 v else v

def stepAcc (sh : List (J × ℤ)) (ul uh : ℤ) : ℤ :=
  (sh.map fun p => p.2 * termLower p.1 ul uh).sum

inductive UTree where
  | leaf : UTree
  | split : UTree → UTree → UTree
  deriving Repr

def checkUTree (sh : List (J × ℤ)) (ul uh : ℤ) : UTree → Bool
  | .leaf => decide (0 ≤ stepAcc sh ul uh)
  | .split l r =>
    let um := (ul + uh) / 2
    checkUTree sh ul um l && checkUTree sh um uh r

def cutM35 : ℤ := (-3 * S_val) / 5
def t0Hi : ℤ := -((-S_val) / 50)

def tailOk (sh : List (J × ℤ)) : Bool :=
  (sh.length == 12) &&
  decide (0 < (sh[0]!).1.h.l && 0 < (sh[11]!).1.h.l &&
    cutM35 ≤ (sh[1]!).1.v.l && cutM35 ≤ (sh[2]!).1.v.l &&
    cutM35 ≤ (sh[3]!).1.v.l && cutM35 ≤ (sh[4]!).1.v.l &&
    cutM35 ≤ (sh[5]!).1.v.l && cutM35 ≤ (sh[6]!).1.v.l &&
    cutM35 ≤ (sh[7]!).1.v.l && cutM35 ≤ (sh[8]!).1.v.l &&
    cutM35 ≤ (sh[9]!).1.v.l && cutM35 ≤ (sh[10]!).1.v.l)

private lemma tailOk_elim {sh : List (J × ℤ)} (h : tailOk sh = true) :
    sh.length = 12 ∧ 0 < (sh[0]!).1.h.l ∧ 0 < (sh[11]!).1.h.l ∧
      cutM35 ≤ (sh[1]!).1.v.l ∧ cutM35 ≤ (sh[2]!).1.v.l ∧ cutM35 ≤ (sh[3]!).1.v.l ∧
      cutM35 ≤ (sh[4]!).1.v.l ∧ cutM35 ≤ (sh[5]!).1.v.l ∧ cutM35 ≤ (sh[6]!).1.v.l ∧
      cutM35 ≤ (sh[7]!).1.v.l ∧ cutM35 ≤ (sh[8]!).1.v.l ∧ cutM35 ≤ (sh[9]!).1.v.l ∧
      cutM35 ≤ (sh[10]!).1.v.l := by
  simp only [tailOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨hlen, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h11⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩⟩
  exact ⟨hlen, h0, h11, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩

def refIV : List (J × ℤ) := shellsJ (ivC 0)
def refMxZ : ℤ := refIV.foldl (fun acc p => max acc p.1.v.h) cutM35

inductive VTree where
  | leaf : UTree → VTree
  | split : VTree → VTree → VTree
  deriving Repr

def checkVTree (vl vh : ℤ) : VTree → Bool
  | .leaf ut =>
    let t : IV := ⟨vl, vh⟩
    let sh := shellsJ t
    shellsJOk t && tailOk sh && checkUTree sh cutM35 refMxZ ut
  | .split l r =>
    let vm := (vl + vh) / 2
    checkVTree vl vm l && checkVTree vm vh r

private lemma mono_of_all_gt {r : RJet} {a b u L : ℝ} (hab : a ≤ b)
    (hr : ∀ y ∈ Set.Icc a b, HasDerivAt r.1 (r.2.1 y) y ∧ HasDerivAt r.2.1 (r.2.2 y) y)
    (hgt : ∀ y ∈ Set.Ioo a b, u < r.1 y ∧ L ≤ r.2.1 y ^ 2 + (r.1 y - u) * r.2.2 y) :
    L * (b - a) ≤ max 0 (r.1 b - u) * r.2.1 b - max 0 (r.1 a - u) * r.2.1 a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have ha_u : u ≤ r.1 a := by
      by_contra hlt_a
      push Not at hlt_a
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        ((hr a ⟨le_rfl, hab⟩).1.continuousAt.eventually (eventually_lt_nhds hlt_a))
      set y := min ((a + b) / 2) (a + δ / 2)
      have hy_gt : a < y := lt_min (by linarith) (by linarith)
      have hy_lt : y < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hdist : dist y a < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
        have : y ≤ a + δ / 2 := min_le_right _ _
        linarith
      exact (not_lt.mpr (hball hdist).le) (hgt y ⟨hy_gt, hy_lt⟩).1
    have hb_u : u ≤ r.1 b := by
      by_contra hlt_b
      push Not at hlt_b
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        ((hr b ⟨hab, le_rfl⟩).1.continuousAt.eventually (eventually_lt_nhds hlt_b))
      set y := max ((a + b) / 2) (b - δ / 2)
      have hy_gt : a < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hy_lt : y < b := max_lt (by linarith) (by linarith)
      have hdist : dist y b < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
        have : b - δ / 2 ≤ y := le_max_right _ _
        linarith
      exact (not_lt.mpr (hball hdist).le) (hgt y ⟨hy_gt, hy_lt⟩).1
    rw [max_eq_right (sub_nonneg.mpr ha_u), max_eq_right (sub_nonneg.mpr hb_u)]
    let g : ℝ → ℝ := fun y => (r.1 y - u) * r.2.1 y - L * y
    have hdg : ∀ y ∈ Set.Icc a b, HasDerivAt g (r.2.1 y ^ 2 + (r.1 y - u) * r.2.2 y - L) y := fun y hy => by
      have h1 := ((hr y hy).1.sub_const u).mul (hr y hy).2
      have h2 := (hasDerivAt_id y).const_mul L
      refine (h1.sub h2).congr_deriv ?_
      ring
    have hm : MonotoneOn g (Set.Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact fun y hy => (hdg y hy).continuousAt.continuousWithinAt
      · exact fun y hy => (hdg y (interior_subset hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hdg y (Set.Ioo_subset_Icc_self hy)).deriv]
        exact sub_nonneg.mpr (hgt y hy).2
    have hle := hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    dsimp only [g] at hle
    linarith

private lemma mono_of_crossing {r : RJet} {a b u L : ℝ} (hL : L ≤ 0)
    (hr : ∀ y ∈ Set.Icc a b, HasDerivAt r.1 (r.2.1 y) y ∧ HasDerivAt r.2.1 (r.2.2 y) y)
    (hgt : ∀ y ∈ Set.Icc a b, u < r.1 y → L ≤ r.2.1 y ^ 2 + (r.1 y - u) * r.2.2 y)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    L * (t - s) ≤ max 0 (r.1 t - u) * r.2.1 t - max 0 (r.1 s - u) * r.2.1 s := by
  by_cases hall : ∀ y ∈ Set.Ioo s t, u < r.1 y
  · refine mono_of_all_gt hst
      (fun y hy => hr y ⟨le_trans hs.1 hy.1, le_trans hy.2 ht.2⟩)
      (fun y hy => ⟨hall y hy, hgt y ⟨le_trans hs.1 hy.1.le, le_trans hy.2.le ht.2⟩ (hall y hy)⟩)
  · push Not at hall
    obtain ⟨z, hz, hzu⟩ := hall
    let K : Set ℝ := {y ∈ Set.Icc s t | r.1 y ≤ u}
    have hK_ne : K.Nonempty := ⟨z, ⟨Set.Ioo_subset_Icc_self hz, hzu⟩⟩
    have hK_bddB : BddBelow K := ⟨s, fun _ hx => hx.1.1⟩
    have hK_bddA : BddAbove K := ⟨t, fun _ hx => hx.1.2⟩
    have hK_closed : IsClosed K := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro y hy
      by_cases hyI : y ∈ Set.Icc s t
      · have hgt_y : u < r.1 y := by by_contra hle; push Not at hle; exact hy ⟨hyI, hle⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
          ((hr y ⟨le_trans hs.1 hyI.1, le_trans hyI.2 ht.2⟩).1.continuousAt.eventually (eventually_gt_nhds hgt_y))
        exact ⟨δ, hδ, fun w hw hmem => (not_lt.mpr hmem.2) (hball hw)⟩
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl y hyI
        exact ⟨δ, hδ, fun w hw hmem => hball hw hmem.1⟩
    set t1 := sInf K
    set t2 := sSup K
    have ht1 : t1 ∈ K := hK_closed.csInf_mem hK_ne hK_bddB
    have ht2 : t2 ∈ K := hK_closed.csSup_mem hK_ne hK_bddA
    have ht12 : t1 ≤ t2 := le_csSup hK_bddA ht1
    have hf1 : max 0 (r.1 t1 - u) * r.2.1 t1 = 0 := by
      rw [max_eq_left (sub_nonpos.mpr ht1.2), zero_mul]
    have hf2 : max 0 (r.1 t2 - u) * r.2.1 t2 = 0 := by
      rw [max_eq_left (sub_nonpos.mpr ht2.2), zero_mul]
    have hseg1 : L * (t1 - s) ≤ max 0 (r.1 t1 - u) * r.2.1 t1 - max 0 (r.1 s - u) * r.2.1 s := by
      refine mono_of_all_gt ht1.1.1
        (fun y hy => hr y ⟨le_trans hs.1 hy.1, le_trans hy.2 (le_trans ht1.1.2 ht.2)⟩)
        (fun y hy => ?_)
      have hy_u : u < r.1 y := by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (csInf_le hK_bddB ⟨⟨hy.1.le, le_trans hy.2.le ht1.1.2⟩, hle⟩) hy.2
      exact ⟨hy_u, hgt y ⟨le_trans hs.1 hy.1.le, le_trans (le_trans hy.2.le ht1.1.2) ht.2⟩ hy_u⟩
    have hseg2 : L * (t - t2) ≤ max 0 (r.1 t - u) * r.2.1 t - max 0 (r.1 t2 - u) * r.2.1 t2 := by
      refine mono_of_all_gt ht2.1.2
        (fun y hy => hr y ⟨le_trans (le_trans hs.1 ht2.1.1) hy.1, le_trans hy.2 ht.2⟩)
        (fun y hy => ?_)
      have hy_u : u < r.1 y := by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (le_csSup hK_bddA ⟨⟨le_trans ht2.1.1 hy.1.le, hy.2.le⟩, hle⟩) hy.1
      exact ⟨hy_u, hgt y ⟨le_trans hs.1 (le_trans ht2.1.1 hy.1.le), le_trans hy.2.le ht.2⟩ hy_u⟩
    have hmid : L * (t2 - t1) ≤ max 0 (r.1 t2 - u) * r.2.1 t2 - max 0 (r.1 t1 - u) * r.2.1 t1 := by
      rw [hf1, hf2, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hL (sub_nonneg.mpr ht12)
    linarith

private lemma termLower_mono {j : J} {r : RJet} {vl vh ul uh : ℤ} {u : ℝ}
    (hu : InIV ⟨ul, uh⟩ u)
    (hr : ∀ v, InIV ⟨vl, vh⟩ v → HasJ j r v)
    {s t : ℝ} (hs : InIV ⟨vl, vh⟩ s) (ht : InIV ⟨vl, vh⟩ t) (hst : s ≤ t) :
    ((termLower j ul uh : ℝ) / S_val) * (t - s) ≤
      max 0 (r.1 t - u) * r.2.1 t - max 0 (r.1 s - u) * r.2.1 s := by
  have hS := S_posR
  have hs_le : ∀ v ∈ Set.Icc ((vl : ℝ) / S_val) ((vh : ℝ) / S_val), InIV ⟨vl, vh⟩ v := fun v hv =>
    ⟨(div_le_iff₀' hS).mp hv.1, (le_div_iff₀' hS).mp hv.2⟩
  have hr_sub : ∀ v ∈ Set.Icc ((vl : ℝ) / S_val) ((vh : ℝ) / S_val),
      HasDerivAt r.1 (r.2.1 v) v ∧ HasDerivAt r.2.1 (r.2.2 v) v := fun v hv =>
    ⟨(hr v (hs_le v hv)).1, (hr v (hs_le v hv)).2.1⟩
  have hsI : s ∈ Set.Icc ((vl : ℝ) / S_val) ((vh : ℝ) / S_val) :=
    ⟨(div_le_iff₀' hS).mpr hs.1, (le_div_iff₀' hS).mpr hs.2⟩
  have htI : t ∈ Set.Icc ((vl : ℝ) / S_val) ((vh : ℝ) / S_val) :=
    ⟨(div_le_iff₀' hS).mpr ht.1, (le_div_iff₀' hS).mpr ht.2⟩
  unfold termLower
  split_ifs with h1 h2
  · have h1R : (j.v.h : ℝ) ≤ ul := by exact_mod_cast h1
    have hsu : r.1 s - u ≤ 0 := by
      have hjs := (hr s hs).2.2.1
      nlinarith [hjs.2, hu.1]
    have htu : r.1 t - u ≤ 0 := by
      have hjt := (hr t ht).2.2.1
      nlinarith [hjt.2, hu.1]
    simp [max_eq_left hsu, max_eq_left htu]
  · set Lraw : ℤ := (ivSq j.d).l + (ivMul ⟨max 0 (j.v.l - uh), max 0 (j.v.h - ul)⟩ j.h).l
    have hLgt : ∀ v ∈ Set.Icc ((vl : ℝ) / S_val) ((vh : ℝ) / S_val),
        u < r.1 v → (Lraw : ℝ) / S_val ≤ r.2.1 v ^ 2 + (r.1 v - u) * r.2.2 v := by
      intro v hv hgt_u
      have hjv := hr v (hs_le v hv)
      have hdv : InIV ⟨max 0 (j.v.l - uh), max 0 (j.v.h - ul)⟩ (r.1 v - u) := by
        have hpos : (0 : ℝ) ≤ (S_val : ℝ) * (r.1 v - u) := mul_nonneg hS.le (sub_nonneg.mpr hgt_u.le)
        refine ⟨?_, ?_⟩ <;> push_cast
        · exact max_le hpos (by linarith [hjv.2.2.1.1, hu.2])
        · exact le_max_of_le_right (by linarith [hjv.2.2.1.2, hu.1])
      have hsq := inIV_sq hjv.2.2.2.1
      have hprd := inIV_mul hdv hjv.2.2.2.2
      have hsum : (Lraw : ℝ) ≤ (S_val : ℝ) * (r.2.1 v ^ 2 + (r.1 v - u) * r.2.2 v) := by
        dsimp only [Lraw]; push_cast
        nlinarith [hsq.1, hprd.1, show r.2.1 v * r.2.1 v = r.2.1 v ^ 2 by ring]
      exact (div_le_iff₀' hS).mpr hsum
    have hLmin_gt : ∀ v ∈ Set.Icc ((vl : ℝ) / S_val) ((vh : ℝ) / S_val),
        u < r.1 v → ((min 0 Lraw : ℤ) : ℝ) / S_val ≤ r.2.1 v ^ 2 + (r.1 v - u) * r.2.2 v := by
      intro v hv hgt_u
      have hle : ((min 0 Lraw : ℤ) : ℝ) / S_val ≤ (Lraw : ℝ) / S_val := by
        apply div_le_div_of_nonneg_right _ hS.le
        exact_mod_cast min_le_right 0 Lraw
      exact le_trans hle (hLgt v hv hgt_u)
    have hLmin_le0 : ((min 0 Lraw : ℤ) : ℝ) / S_val ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast min_le_left 0 Lraw) hS.le
    exact mono_of_crossing hLmin_le0 hr_sub hLmin_gt hsI htI hst
  · set Lraw : ℤ := (ivSq j.d).l + (ivMul ⟨max 0 (j.v.l - uh), max 0 (j.v.h - ul)⟩ j.h).l
    have huh_lt : uh < j.v.l := lt_of_not_ge h2
    have hgt_all : ∀ v ∈ Set.Ioo s t, u < r.1 v := fun v hv => by
      have hjv := hr v ⟨le_trans hs.1 (by nlinarith [hv.1, hS]), le_trans (by nlinarith [hv.2, hS]) ht.2⟩
      have huhR : (uh : ℝ) < (j.v.l : ℝ) := by exact_mod_cast huh_lt
      nlinarith [hjv.2.2.1.1, hu.2]
    have hLgt : ∀ v ∈ Set.Ioo s t, u < r.1 v ∧ (Lraw : ℝ) / S_val ≤ r.2.1 v ^ 2 + (r.1 v - u) * r.2.2 v := by
      intro v hv
      have hgt_v := hgt_all v hv
      have hjv := hr v ⟨le_trans hs.1 (by nlinarith [hv.1, hS]), le_trans (by nlinarith [hv.2, hS]) ht.2⟩
      have hdv : InIV ⟨max 0 (j.v.l - uh), max 0 (j.v.h - ul)⟩ (r.1 v - u) := by
        have hpos : (0 : ℝ) ≤ (S_val : ℝ) * (r.1 v - u) := mul_nonneg hS.le (sub_nonneg.mpr hgt_v.le)
        refine ⟨?_, ?_⟩ <;> push_cast
        · exact max_le hpos (by linarith [hjv.2.2.1.1, hu.2])
        · exact le_max_of_le_right (by linarith [hjv.2.2.1.2, hu.1])
      have hsq := inIV_sq hjv.2.2.2.1
      have hprd := inIV_mul hdv hjv.2.2.2.2
      have hsum : (Lraw : ℝ) ≤ (S_val : ℝ) * (r.2.1 v ^ 2 + (r.1 v - u) * r.2.2 v) := by
        dsimp only [Lraw]; push_cast
        nlinarith [hsq.1, hprd.1, show r.2.1 v * r.2.1 v = r.2.1 v ^ 2 by ring]
      exact ⟨hgt_v, (div_le_iff₀' hS).mpr hsum⟩
    exact mono_of_all_gt hst (fun y hy => hr_sub y ⟨le_trans hsI.1 hy.1, le_trans hy.2 htI.2⟩) hLgt

private lemma shellsJ_weights (t : IV) : ∀ p ∈ shellsJ t, 0 ≤ p.2 := by
  intro p hp
  unfold shellsJ at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private lemma stepAcc_mono_list {l : List (J × ℤ)} {rs : List (RJet × ℤ)} {vl vh ul uh : ℤ} {u : ℝ}
    (hu : InIV ⟨ul, uh⟩ u) (hw : ∀ p ∈ l, 0 ≤ p.2)
    (hfor : ∀ v, InIV ⟨vl, vh⟩ v → List.Forall₂ (fun p q => HasJ p.1 q.1 v ∧ p.2 = q.2) l rs)
    {s t : ℝ} (hs : InIV ⟨vl, vh⟩ s) (ht : InIV ⟨vl, vh⟩ t) (hst : s ≤ t) :
    ((stepAcc l ul uh : ℝ) / S_val) * (t - s) ≤
      (rs.map fun q => (q.2 : ℝ) * (max 0 (q.1.1 t - u) * q.1.2.1 t)).sum -
      (rs.map fun q => (q.2 : ℝ) * (max 0 (q.1.1 s - u) * q.1.2.1 s)).sum := by
  induction l generalizing rs with
  | nil =>
    cases rs with
    | nil => simp [stepAcc]
    | cons _ _ => cases hfor s hs
  | cons p xs ih =>
    cases rs with
    | nil => cases hfor s hs
    | cons q ys =>
      have hp_w : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hw p (by simp)
      have hxs_w : ∀ x ∈ xs, 0 ≤ x.2 := fun x hx => hw x (by simp [hx])
      have hp_eq : p.2 = q.2 := by
        cases hfor s hs with
        | cons hp _ => exact hp.2
      have hp_j : ∀ v, InIV ⟨vl, vh⟩ v → HasJ p.1 q.1 v := fun v hv => by
        cases hfor v hv with
        | cons hp _ => exact hp.1
      have hys_j : ∀ v, InIV ⟨vl, vh⟩ v → List.Forall₂ (fun a b => HasJ a.1 b.1 v ∧ a.2 = b.2) xs ys := fun v hv => by
        cases hfor v hv with
        | cons _ hrest => exact hrest
      have hhead := mul_le_mul_of_nonneg_left (termLower_mono hu hp_j hs ht hst) hp_w
      have htail := ih hxs_w hys_j
      have hpq : (p.2 : ℝ) = (q.2 : ℝ) := by exact_mod_cast hp_eq
      rw [hpq, mul_sub] at hhead
      simp only [stepAcc, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, hp_eq]
      have hlin : ((((q.2 : ℝ) * (termLower p.1 ul uh : ℝ) + ((xs.map fun p => p.2 * termLower p.1 ul uh).sum : ℝ)) / S_val) * (t - s)) =
          (q.2 : ℝ) * ((termLower p.1 ul uh : ℝ) / S_val * (t - s)) + ((stepAcc xs ul uh : ℝ) / S_val) * (t - s) := by
        dsimp only [stepAcc]; ring
      rw [hlin]
      linarith

lemma checkUTree_sound {vl vh : ℤ} (hok_j : shellsJOk ⟨vl, vh⟩ = true)
    {ut : UTree} {ul uh : ℤ} (hok_u : checkUTree (shellsJ ⟨vl, vh⟩) ul uh ut = true)
    {u : ℝ} (hu : InIV ⟨ul, uh⟩ u) :
    MonotoneOn (derivSum u) (Set.Icc ((vl : ℝ) / S_val) ((vh : ℝ) / S_val)) := by
  induction ut generalizing ul uh with
  | leaf =>
    intro s hs t ht hst
    have hS := S_posR
    have hs_iv : InIV ⟨vl, vh⟩ s := ⟨(div_le_iff₀' hS).mp hs.1, (le_div_iff₀' hS).mp hs.2⟩
    have ht_iv : InIV ⟨vl, vh⟩ t := ⟨(div_le_iff₀' hS).mp ht.1, (le_div_iff₀' hS).mp ht.2⟩
    have hacc : (0 : ℝ) ≤ (stepAcc (shellsJ ⟨vl, vh⟩) ul uh : ℝ) := by
      unfold checkUTree at hok_u; simp only [decide_eq_true_eq] at hok_u
      exact_mod_cast hok_u
    have hbd := stepAcc_mono_list hu (shellsJ_weights ⟨vl, vh⟩)
      (fun v hv => shellsJ_hasJ hok_j hv) hs_iv ht_iv hst
    have hnn : 0 ≤ ((stepAcc (shellsJ ⟨vl, vh⟩) ul uh : ℝ) / S_val) * (t - s) :=
      mul_nonneg (div_nonneg hacc hS.le) (sub_nonneg.mpr hst)
    unfold derivSum
    linarith
  | split l r ihl ihr =>
    unfold checkUTree at hok_u
    simp only [Bool.and_eq_true] at hok_u
    set um := (ul + uh) / 2
    rcases le_or_gt ((S_val : ℝ) * u) (um : ℝ) with hum | hum
    · exact ihl hok_u.1 ⟨hu.1, hum⟩
    · exact ihr hok_u.2 ⟨hum.le, hu.2⟩

private lemma monotoneOn_Icc_union {f : ℝ → ℝ} {a m b : ℝ}
    (hm1 : MonotoneOn f (Set.Icc a m)) (hm2 : MonotoneOn f (Set.Icc m b))
    (ham : a ≤ m) (hmb : m ≤ b) :
    MonotoneOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases le_or_gt x m with hxm | hxm <;> rcases le_or_gt y m with hym | hym
  · exact hm1 ⟨hx.1, hxm⟩ ⟨hy.1, hym⟩ hxy
  · exact le_trans (hm1 ⟨hx.1, hxm⟩ ⟨ham, le_rfl⟩ hxm) (hm2 ⟨le_rfl, hmb⟩ ⟨hym.le, hy.2⟩ hym.le)
  · linarith
  · exact hm2 ⟨hxm.le, hx.2⟩ ⟨hym.le, hy.2⟩ hxy

private lemma forall2_nth_fst {{l : List (J × ℤ)}} {{rs : List (RJet × ℤ)}} {{v : ℝ}}
    (h : List.Forall₂ (fun p q => HasJ p.1 q.1 v ∧ p.2 = q.2) l rs)
    {{i : ℕ}} (hi : i < l.length) (hcut : cutM35 ≤ (l[i]!).1.v.l) :
    (cutM35 : ℝ) ≤ (S_val : ℝ) * ((rs.map fun p => (p.1.1 v, p.2))[i]!).1 := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hp _ ih =>
    cases i with
    | zero => exact le_trans (by exact_mod_cast hcut) hp.1.2.2.1.1
    | succ k => exact ih (by simpa using hi) hcut

private lemma tailOk_cut (sh : List (J × ℤ)) (h : tailOk sh = true)
    {i : ℕ} (hi : i < 12) (h0 : i ≠ 0) (h11 : i ≠ 11) :
    cutM35 ≤ (sh[i]!).1.v.l := by
  rcases tailOk_elim h with ⟨_, _, _, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · contradiction
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · contradiction
  · omega

lemma tailOk_sound {t : IV} (hok_j : shellsJOk t = true) (htail : tailOk (shellsJ t) = true)
    {v : ℝ} (hv : InIV t v) :
    (0 < (shellsRJet[0]!).1.2.2 v) ∧ (0 < (shellsRJet[11]!).1.2.2 v) ∧
    HasDerivAt (shellsRJet[0]!).1.1 ((shellsRJet[0]!).1.2.1 v) v ∧
    HasDerivAt (shellsRJet[0]!).1.2.1 ((shellsRJet[0]!).1.2.2 v) v ∧
    HasDerivAt (shellsRJet[11]!).1.1 ((shellsRJet[11]!).1.2.1 v) v ∧
    HasDerivAt (shellsRJet[11]!).1.2.1 ((shellsRJet[11]!).1.2.2 v) v ∧
    (∀ i : ℕ, i < 12 → i ≠ 0 → i ≠ 11 → (cutM35 : ℝ) ≤ (S_val : ℝ) * ((shellsR v)[i]!).1) := by
  rcases tailOk_elim htail with ⟨hlen, h0h, h11h, _⟩
  have hs := shellsJ_hasJ hok_j hv
  have hsv := shellsRJet_val v
  have hj0 := forall2_nth hs (i := 0) (by rw [shellsRJet_length]; omega)
  have hj11 := forall2_nth hs (i := 11) (by rw [shellsRJet_length]; omega)
  have h0pos : 0 < (shellsRJet[0]!).1.2.2 v := pos_of_inIV_pos hj0.2.2.2.2 h0h
  have h11pos : 0 < (shellsRJet[11]!).1.2.2 v := pos_of_inIV_pos hj11.2.2.2.2 h11h
  refine ⟨h0pos, h11pos, hj0.1, hj0.2.1, hj11.1, hj11.2.1, fun i hi hne0 hne11 => ?_⟩
  rw [← hsv]
  exact forall2_nth_fst hs (by rw [hlen]; exact hi) (tailOk_cut (shellsJ t) htail hi hne0 hne11)

lemma checkVTree_sound : ∀ (T : VTree) {vl vh : ℤ},
    vl ≤ vh → checkVTree vl vh T = true →
    (∀ u : ℝ, InIV ⟨cutM35, refMxZ⟩ u → MonotoneOn (derivSum u) (Set.Icc ((vl : ℝ) / S_val) ((vh : ℝ) / S_val))) ∧
    (∀ v : ℝ, InIV ⟨vl, vh⟩ v →
      (∀ u : ℝ, HasDerivAt (fun s => truncSumR (shellsR s) u) (2 * derivSum u v) v) ∧
      (0 < (shellsRJet[0]!).1.2.2 v) ∧ (0 < (shellsRJet[11]!).1.2.2 v) ∧
      HasDerivAt (shellsRJet[0]!).1.1 ((shellsRJet[0]!).1.2.1 v) v ∧
      HasDerivAt (shellsRJet[0]!).1.2.1 ((shellsRJet[0]!).1.2.2 v) v ∧
      HasDerivAt (shellsRJet[11]!).1.1 ((shellsRJet[11]!).1.2.1 v) v ∧
      HasDerivAt (shellsRJet[11]!).1.2.1 ((shellsRJet[11]!).1.2.2 v) v ∧
      (∀ i : ℕ, i < 12 → i ≠ 0 → i ≠ 11 → (cutM35 : ℝ) ≤ (S_val : ℝ) * ((shellsR v)[i]!).1))
  | .leaf ut, vl, vh, _, hok => by
    unfold checkVTree at hok
    dsimp only at hok
    simp only [Bool.and_eq_true] at hok
    refine ⟨fun u hu => checkUTree_sound hok.1.1 hok.2 hu, fun v hv => ?_⟩
    exact ⟨fun u => hasDerivAt_truncSumR hok.1.1 hv u, tailOk_sound hok.1.1 hok.1.2 hv⟩
  | .split l r, vl, vh, hle, hok => by
    unfold checkVTree at hok
    dsimp only at hok
    simp only [Bool.and_eq_true] at hok
    set vm := (vl + vh) / 2
    have hlm : vl ≤ vm := by omega
    have hmr : vm ≤ vh := by omega
    have ihL := checkVTree_sound l hlm hok.1
    have ihR := checkVTree_sound r hmr hok.2
    have hS := S_posR
    refine ⟨fun u hu => monotoneOn_Icc_union (ihL.1 u hu) (ihR.1 u hu)
        (div_le_div_of_nonneg_right (by exact_mod_cast hlm) hS.le)
        (div_le_div_of_nonneg_right (by exact_mod_cast hmr) hS.le), fun v hv => ?_⟩
    rcases le_or_gt ((S_val : ℝ) * v) (vm : ℝ) with hvm | hvm
    · exact ihL.2 v ⟨hv.1, hvm⟩
    · exact ihR.2 v ⟨hvm.le, hv.2⟩

lemma truncZero_of_forall2 {l : List (J × ℤ)} {rs : List (RJet × ℤ)} {u M : ℝ}
    (h : List.Forall₂ (fun p q => HasJ p.1 q.1 0 ∧ p.2 = q.2) l rs)
    (hle : ∀ p ∈ l, (p.1.v.h : ℝ) ≤ M) (hu : M ≤ (S_val : ℝ) * u) :
    (rs.map fun q => (q.2 : ℝ) * (max 0 (q.1.1 0 - u)) ^ 2).sum = 0 := by
  induction h with
  | nil => simp
  | cons hp hs ih =>
    have h1 : (S_val : ℝ) * _ ≤ (S_val : ℝ) * u := le_trans hp.1.2.2.1.2 (le_trans (hle _ List.mem_cons_self) hu)
    have h2 : _ - u ≤ 0 := sub_nonpos.mpr (le_of_mul_le_mul_left h1 S_posR)
    simp only [List.map_cons, List.sum_cons, max_eq_left h2, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add]
    exact ih (fun p hp' => hle p (List.mem_cons_of_mem _ hp'))

lemma truncSumR_nonneg_shells (v u : ℝ) : 0 ≤ truncSumR (shellsR v) u := by
  dsimp only [shellsR, truncSumR]; positivity

end Sphere.Work.M812
