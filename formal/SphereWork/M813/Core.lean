import SphereTasks.Part8AB
import SphereTasks.Common
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

namespace Sphere.Work.M813

open Sphere Sphere.Tasks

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
  deriving DecidableEq, Repr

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

def shellsArgsIV (t : IV) : IV × IV × IV :=
  let one := ivC S_val
  let two := ivC (2 * S_val)
  let tsq := ivSq t
  let dInv := ivInv (ivAdd one tsq)
  let c := ivMul (ivSub one tsq) dInv
  let s := ivMul (ivMul two t) dInv
  let cs0 := ivNeg c
  let cs1 := ivMul (ivAdd c (ivMul sq3IV s)) halfIV
  let cs2 := ivMul (ivSub c (ivMul sq3IV s)) halfIV
  let ss0 := ivNeg s
  let ss1 := ivMul (ivSub s (ivMul sq3IV c)) halfIV
  let ss2 := ivMul (ivAdd s (ivMul sq3IV c)) halfIV
  let x0 := ivMul (ivSub (ivMul cs0 sq14IV) one) sixInvIV
  let y0 := ivMul (ivMul ss0 sq7IV) threeInvIV
  let x1 := ivMul (ivSub (ivMul cs1 sq14IV) one) sixInvIV
  let y1 := ivMul (ivMul ss1 sq7IV) threeInvIV
  let x2 := ivMul (ivSub (ivMul cs2 sq14IV) one) sixInvIV
  let y2 := ivMul (ivMul ss2 sq7IV) threeInvIV
  (ivSub (ivSub one (ivSq x0)) (ivSq y0),
   ivSub (ivSub one (ivSq x1)) (ivSq y1),
   ivSub (ivSub one (ivSq x2)) (ivSq y2))

def shellsIV (t : IV) : List (IV × ℤ) :=
  let one := ivC S_val
  let two := ivC (2 * S_val)
  let tsq := ivSq t
  let dInv := ivInv (ivAdd one tsq)
  let c := ivMul (ivSub one tsq) dInv
  let s := ivMul (ivMul two t) dInv
  let cs0 := ivNeg c
  let cs1 := ivMul (ivAdd c (ivMul sq3IV s)) halfIV
  let cs2 := ivMul (ivSub c (ivMul sq3IV s)) halfIV
  let ss0 := ivNeg s
  let ss1 := ivMul (ivSub s (ivMul sq3IV c)) halfIV
  let ss2 := ivMul (ivAdd s (ivMul sq3IV c)) halfIV
  let x0 := ivMul (ivSub (ivMul cs0 sq14IV) one) sixInvIV
  let y0 := ivMul (ivMul ss0 sq7IV) threeInvIV
  let x1 := ivMul (ivSub (ivMul cs1 sq14IV) one) sixInvIV
  let y1 := ivMul (ivMul ss1 sq7IV) threeInvIV
  let x2 := ivMul (ivSub (ivMul cs2 sq14IV) one) sixInvIV
  let y2 := ivMul (ivMul ss2 sq7IV) threeInvIV
  let z0 := ivSqrt (ivSub (ivSub one (ivSq x0)) (ivSq y0))
  let z1 := ivSqrt (ivSub (ivSub one (ivSq x1)) (ivSq y1))
  let z2 := ivSqrt (ivSub (ivSub one (ivSq x2)) (ivSq y2))
  let d0 := ivSub (ivMul two (ivAdd (ivSq x0) (ivSq y0))) one
  let d1 := ivSub (ivMul two (ivAdd (ivSq x1) (ivSq y1))) one
  let d2 := ivSub (ivMul two (ivAdd (ivSq x2) (ivSq y2))) one
  let a10 := ivAdd (ivMul x1 x0) (ivMul y1 y0); let b10 := ivMul z1 z0
  let a20 := ivAdd (ivMul x2 x0) (ivMul y2 y0); let b20 := ivMul z2 z0
  let a21 := ivAdd (ivMul x2 x1) (ivMul y2 y1); let b21 := ivMul z2 z1
  [(x0, 2), (d0, 1), (x1, 2), (d1, 1), (x2, 2), (d2, 1),
   (ivAdd a10 b10, 2), (ivSub a10 b10, 2),
   (ivAdd a20 b20, 2), (ivSub a20 b20, 2),
   (ivAdd a21 b21, 2), (ivSub a21 b21, 2)]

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

lemma inIV_eq {I : IV} {x y : ℝ} (h : InIV I x) (he : x = y) : InIV I y := he ▸ h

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

private lemma nonneg_of_inIV_nonneg {I : IV} {x : ℝ} (hx : InIV I x) (hl : 0 ≤ I.l) : 0 ≤ x := by
  have hlR : (0 : ℝ) ≤ (I.l : ℝ) := by exact_mod_cast hl
  have hs := S_posR
  nlinarith [hx.1]

lemma inIV_shells {t : IV} {v : ℝ} (ht : InIV t v)
    (hargs : let a := shellsArgsIV t; 0 ≤ a.1.l ∧ 0 ≤ a.2.1.l ∧ 0 ≤ a.2.2.l) :
    List.Forall₂ (fun p q => InIV p.1 q.1 ∧ p.2 = q.2) (shellsIV t) (shellsR v) := by
  have htsq := inIV_sq ht
  have hden := inIV_add inIV_one htsq
  have hden_pos : 0 < (ivAdd (ivC S_val) (ivSq t)).l := by
    have h0 := ivSq_l_nonneg t
    unfold ivAdd ivC; dsimp only; have := S_posZ; omega
  have hdInv := inIV_inv hden hden_pos
  have hc := inIV_mul (inIV_sub inIV_one htsq) hdInv
  have htwo : InIV (ivC (2 * S_val)) 2 := inIV_c (2 * S_val) 2 (by push_cast; ring)
  have h_s := inIV_mul (inIV_mul htwo ht) hdInv
  set cR := (1 - v * v) * (1 + v * v)⁻¹
  set sR := (2 * v) * (1 + v * v)⁻¹
  have hcs0 : InIV (ivNeg (ivMul (ivSub (ivC S_val) (ivSq t)) (ivInv (ivAdd (ivC S_val) (ivSq t))))) (-cR) :=
    inIV_neg hc
  have hss0 : InIV (ivNeg (ivMul (ivMul (ivC (2 * S_val)) t) (ivInv (ivAdd (ivC S_val) (ivSq t))))) (-sR) :=
    inIV_neg h_s
  have hcs1 := inIV_mul (inIV_add hc (inIV_mul inIV_sq3 h_s)) inIV_half
  have hcs2 := inIV_mul (inIV_sub hc (inIV_mul inIV_sq3 h_s)) inIV_half
  have hss1 := inIV_mul (inIV_sub h_s (inIV_mul inIV_sq3 hc)) inIV_half
  have hss2 := inIV_mul (inIV_add h_s (inIV_mul inIV_sq3 hc)) inIV_half
  have eq_c0 : -cR = Real.cos (Real.pi + 2 * Real.arctan v + (0 : ℕ) * (2 * Real.pi / 3)) := by
    simp only [cR, cos_pi_add_two_arctan, Nat.cast_zero, zero_mul, add_zero]; ring
  have eq_s0 : -sR = Real.sin (Real.pi + 2 * Real.arctan v + (0 : ℕ) * (2 * Real.pi / 3)) := by
    simp only [sR, sin_pi_add_two_arctan, Nat.cast_zero, zero_mul, add_zero]; ring
  have eq_c1 : (cR + Real.sqrt 3 * sR) * (1 / 2) = Real.cos (Real.pi + 2 * Real.arctan v + (1 : ℕ) * (2 * Real.pi / 3)) := by
    rw [Nat.cast_one, one_mul, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three,
        cos_pi_add_two_arctan, sin_pi_add_two_arctan]
    simp only [cR, sR]; ring
  have eq_s1 : (sR - Real.sqrt 3 * cR) * (1 / 2) = Real.sin (Real.pi + 2 * Real.arctan v + (1 : ℕ) * (2 * Real.pi / 3)) := by
    rw [Nat.cast_one, one_mul, Real.sin_add, cos_two_pi_div_three, sin_two_pi_div_three,
        cos_pi_add_two_arctan, sin_pi_add_two_arctan]
    simp only [cR, sR]; ring
  have eq_c2 : (cR - Real.sqrt 3 * sR) * (1 / 2) = Real.cos (Real.pi + 2 * Real.arctan v + (2 : ℕ) * (2 * Real.pi / 3)) := by
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.cos_add, cos_four_pi_div_three, sin_four_pi_div_three,
        cos_pi_add_two_arctan, sin_pi_add_two_arctan]
    simp only [cR, sR]; ring
  have eq_s2 : (sR + Real.sqrt 3 * cR) * (1 / 2) = Real.sin (Real.pi + 2 * Real.arctan v + (2 : ℕ) * (2 * Real.pi / 3)) := by
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.sin_add, cos_four_pi_div_three, sin_four_pi_div_three,
        cos_pi_add_two_arctan, sin_pi_add_two_arctan]
    simp only [cR, sR]; ring
  rw [eq_c0] at hcs0; rw [eq_s0] at hss0
  rw [eq_c1] at hcs1; rw [eq_s1] at hss1
  rw [eq_c2] at hcs2; rw [eq_s2] at hss2
  have hx0 := inIV_mul (inIV_sub (inIV_mul hcs0 inIV_sq14) inIV_one) inIV_sixInv
  have hy0 := inIV_mul (inIV_mul hss0 inIV_sq7) inIV_threeInv
  have hx1 := inIV_mul (inIV_sub (inIV_mul hcs1 inIV_sq14) inIV_one) inIV_sixInv
  have hy1 := inIV_mul (inIV_mul hss1 inIV_sq7) inIV_threeInv
  have hx2 := inIV_mul (inIV_sub (inIV_mul hcs2 inIV_sq14) inIV_one) inIV_sixInv
  have hy2 := inIV_mul (inIV_mul hss2 inIV_sq7) inIV_threeInv
  have hx0' : InIV _ (pCoords v 0).1 := inIV_eq hx0 (by unfold pCoords; push_cast; ring)
  have hy0' : InIV _ (pCoords v 0).2 := inIV_eq hy0 (by unfold pCoords; push_cast; ring)
  have hx1' : InIV _ (pCoords v 1).1 := inIV_eq hx1 (by unfold pCoords; push_cast; ring)
  have hy1' : InIV _ (pCoords v 1).2 := inIV_eq hy1 (by unfold pCoords; push_cast; ring)
  have hx2' : InIV _ (pCoords v 2).1 := inIV_eq hx2 (by unfold pCoords; push_cast; ring)
  have hy2' : InIV _ (pCoords v 2).2 := inIV_eq hy2 (by unfold pCoords; push_cast; ring)
  have ha0 := inIV_sub (inIV_sub inIV_one (inIV_sq hx0')) (inIV_sq hy0')
  have ha1 := inIV_sub (inIV_sub inIV_one (inIV_sq hx1')) (inIV_sq hy1')
  have ha2 := inIV_sub (inIV_sub inIV_one (inIV_sq hx2')) (inIV_sq hy2')
  unfold shellsArgsIV at hargs
  dsimp only at hargs
  have hz0_nn : 0 ≤ 1 - (pCoords v 0).1 * (pCoords v 0).1 - (pCoords v 0).2 * (pCoords v 0).2 :=
    nonneg_of_inIV_nonneg ha0 hargs.1
  have hz1_nn : 0 ≤ 1 - (pCoords v 1).1 * (pCoords v 1).1 - (pCoords v 1).2 * (pCoords v 1).2 :=
    nonneg_of_inIV_nonneg ha1 hargs.2.1
  have hz2_nn : 0 ≤ 1 - (pCoords v 2).1 * (pCoords v 2).1 - (pCoords v 2).2 * (pCoords v 2).2 :=
    nonneg_of_inIV_nonneg ha2 hargs.2.2
  have hz0 := inIV_sqrt ha0 hz0_nn
  have hz1 := inIV_sqrt ha1 hz1_nn
  have hz2 := inIV_sqrt ha2 hz2_nn
  have hd0 := inIV_sub (inIV_mul htwo (inIV_add (inIV_sq hx0') (inIV_sq hy0'))) inIV_one
  have hd1 := inIV_sub (inIV_mul htwo (inIV_add (inIV_sq hx1') (inIV_sq hy1'))) inIV_one
  have hd2 := inIV_sub (inIV_mul htwo (inIV_add (inIV_sq hx2') (inIV_sq hy2'))) inIV_one
  have ha10 := inIV_add (inIV_mul hx1' hx0') (inIV_mul hy1' hy0')
  have hb10 := inIV_mul hz1 hz0
  have ha20 := inIV_add (inIV_mul hx2' hx0') (inIV_mul hy2' hy0')
  have hb20 := inIV_mul hz2 hz0
  have ha21 := inIV_add (inIV_mul hx2' hx1') (inIV_mul hy2' hy1')
  have hb21 := inIV_mul hz2 hz1
  unfold shellsIV shellsR zCoord
  repeat' apply List.Forall₂.cons
  · exact ⟨hx0', rfl⟩
  · exact ⟨hd0, rfl⟩
  · exact ⟨hx1', rfl⟩
  · exact ⟨hd1, rfl⟩
  · exact ⟨hx2', rfl⟩
  · exact ⟨hd2, rfl⟩
  · exact ⟨inIV_add ha10 hb10, rfl⟩
  · exact ⟨inIV_sub ha10 hb10, rfl⟩
  · exact ⟨inIV_add ha20 hb20, rfl⟩
  · exact ⟨inIV_sub ha20 hb20, rfl⟩
  · exact ⟨inIV_add ha21 hb21, rfl⟩
  · exact ⟨inIV_sub ha21 hb21, rfl⟩
  · exact List.Forall₂.nil

def refIV : List (IV × ℤ) := shellsIV (ivC 0)
def refHiList : List (ℤ × ℤ) := refIV.map (fun p => (p.1.h, p.2))
def refMinZ : ℤ := match refIV[11]? with | some p => p.1.h | none => 0
def cutExact : ℤ := (-9 * S_val) / 10
def refMxZ : ℤ := refHiList.foldl (fun acc p => max acc p.1) cutExact

lemma ref_args_ok : let a := shellsArgsIV (ivC 0); 0 ≤ a.1.l ∧ 0 ≤ a.2.1.l ∧ 0 ≤ a.2.2.l := by
  decide +kernel

private def insertSorted (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSorted x ys

private def buildPts (low high : List (ℤ × ℤ)) (cut mx : ℤ) : List ℤ :=
  let raw := cut :: mx :: ((low ++ high).map Prod.fst |>.filter (fun v => decide (cut < v ∧ v < mx)))
  raw.foldr insertSorted []

def qCoeffA (r : ℤ) : List (ℤ × ℤ) → ℤ
  | [] => 0
  | (v, w) :: xs => (if r ≤ v then w else 0) + qCoeffA r xs

def qCoeffB (r : ℤ) : List (ℤ × ℤ) → ℤ
  | [] => 0
  | (v, w) :: xs => (if r ≤ v then -2 * w * v else 0) + qCoeffB r xs

def qCoeffC (r : ℤ) : List (ℤ × ℤ) → ℤ
  | [] => 0
  | (v, w) :: xs => (if r ≤ v then w * (v * v) else 0) + qCoeffC r xs

def segQuadOk (low high : List (ℤ × ℤ)) (l r : ℤ) : Bool :=
  let A := qCoeffA r low - qCoeffA r high
  let B := qCoeffB r low - qCoeffB r high
  let C := qCoeffC r low - qCoeffC r high
  decide (0 ≤ A * l * l + B * l + C) &&
  decide (0 ≤ A * r * r + B * r + C) &&
  (if decide (0 < A ∧ 2 * A * l < -B ∧ -B < 2 * A * r) then decide (0 ≤ 4 * A * C - B * B) else true)

def noInterior (allPts : List (ℤ × ℤ)) (l r : ℤ) : Bool :=
  allPts.all (fun p => decide (p.1 ≤ l ∨ r ≤ p.1))

def checkSegs (low high : List (ℤ × ℤ)) : List ℤ → Bool
  | [] => false
  | [x] => decide (x = refMxZ)
  | l :: r :: rest =>
    decide (l ≤ r) &&
    noInterior (low ++ high) l r &&
    segQuadOk low high l r &&
    checkSegs low high (r :: rest)

def checkCover (low high : List (ℤ × ℤ)) (pts : List ℤ) : Bool :=
  match pts with
  | [] => false
  | h :: _ => decide (h = cutExact) && checkSegs low high pts

def checkTailIV : List (IV × ℤ) → Bool
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] =>
    decide (cutExact ≤ a0.1.l ∧ cutExact ≤ a1.1.l ∧ cutExact ≤ a2.1.l ∧
            cutExact ≤ a3.1.l ∧ cutExact ≤ a4.1.l ∧ cutExact ≤ a5.1.l ∧
            cutExact ≤ a6.1.l ∧ cutExact ≤ a7.1.l ∧ cutExact ≤ a8.1.l ∧
            cutExact ≤ a9.1.l ∧ cutExact ≤ a10.1.l ∧ refMinZ ≤ a11.1.l)
  | _ => false

def checkLeaf (t : IV) : Bool :=
  let args := shellsArgsIV t
  if decide (0 ≤ args.1.l ∧ 0 ≤ args.2.1.l ∧ 0 ≤ args.2.2.l) then
    let ds := shellsIV t
    let low := ds.map (fun p => (p.1.l, p.2))
    let pts := buildPts low refHiList cutExact refMxZ
    checkTailIV ds && checkCover low refHiList pts
  else false

inductive MTree where
  | leaf : MTree
  | split : MTree → MTree → MTree
  deriving Repr

def checkMTree (t : MTree) (lo hi : ℤ) : Bool :=
  match t with
  | .leaf => checkLeaf ⟨lo, hi⟩
  | .split l r =>
    let mid := (lo + hi) / 2
    checkMTree l lo mid && checkMTree r mid hi

def truncSumZ : List (ℤ × ℤ) → ℝ → ℝ
  | [], _ => 0
  | (v, w) :: xs, U => (w : ℝ) * (max 0 ((v : ℝ) - U)) ^ 2 + truncSumZ xs U

def truncSumR : List (ℝ × ℤ) → ℝ → ℝ
  | [], _ => 0
  | (v, w) :: xs, U => (w : ℝ) * (max 0 (v - U)) ^ 2 + truncSumR xs U

private lemma qCoeff_sum {l r : ℤ} {U : ℝ} (xs : List (ℤ × ℤ))
    (hz : ∀ p ∈ xs, p.1 ≤ l ∨ r ≤ p.1) (hlU : (l : ℝ) ≤ U) (hUr : U ≤ (r : ℝ)) :
    (qCoeffA r xs : ℝ) * U * U + (qCoeffB r xs : ℝ) * U + (qCoeffC r xs : ℝ) = truncSumZ xs U := by
  induction xs with
  | nil => simp [qCoeffA, qCoeffB, qCoeffC, truncSumZ]
  | cons p xs ih =>
    rcases p with ⟨v, w⟩
    have hxs := ih (fun q hq => hz q (List.mem_cons_of_mem _ hq))
    have hp := hz (v, w) List.mem_cons_self
    simp only [qCoeffA, qCoeffB, qCoeffC, truncSumZ, Int.cast_add]
    rcases le_or_gt r v with hrv | hvr
    · have hUv : 0 ≤ (v : ℝ) - U := by
        have : (r : ℝ) ≤ (v : ℝ) := by exact_mod_cast hrv
        linarith
      simp only [hrv, ↓reduceIte, max_eq_right hUv]
      push_cast; linear_combination hxs
    · have hvl : v ≤ l := by
        rcases hp with h | h
        · exact h
        · omega
      have hvU : (v : ℝ) - U ≤ 0 := by
        have : (v : ℝ) ≤ (l : ℝ) := by exact_mod_cast hvl
        linarith
      simp only [hvr.not_ge, ↓reduceIte, max_eq_left hvU, Int.cast_zero, zero_add]
      nlinarith [hxs]

private lemma quad_seg_nonneg {A B C l r u : ℝ} (hle : l ≤ u) (hru : u ≤ r)
    (hl : 0 ≤ A * l * l + B * l + C) (hr : 0 ≤ A * r * r + B * r + C)
    (hmin : 0 < A → 2 * A * l < -B → -B < 2 * A * r → 0 ≤ 4 * A * C - B * B) :
    0 ≤ A * u * u + B * u + C := by
  rcases le_or_gt A 0 with hA | hA
  · have hmul : 0 ≤ (-A) * ((u - l) * (r - u)) :=
      mul_nonneg (neg_nonneg.mpr hA) (mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hru))
    have hdiff : (r - l) * (A * u * u + B * u + C) =
        (r - u) * (A * l * l + B * l + C) + (u - l) * (A * r * r + B * r + C) +
        (r - l) * ((-A) * ((u - l) * (r - u))) := by ring
    rcases eq_or_lt_of_le (le_trans hle hru) with hlr | hlr
    · have : u = l := by linarith
      subst this; exact hl
    · have hp : 0 < r - l := sub_pos.mpr hlr
      have rhs_nn : 0 ≤ (r - u) * (A * l * l + B * l + C) + (u - l) * (A * r * r + B * r + C) +
          (r - l) * ((-A) * ((u - l) * (r - u))) :=
        add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hru) hl) (mul_nonneg (sub_nonneg.mpr hle) hr))
          (mul_nonneg hp.le hmul)
      nlinarith
  · by_cases hbl : 2 * A * l < -B
    · by_cases hbr : -B < 2 * A * r
      · have hsq : 4 * A * (A * u * u + B * u + C) = (2 * A * u + B) ^ 2 + (4 * A * C - B * B) := by ring
        have hnn := add_nonneg (sq_nonneg (2 * A * u + B)) (hmin hA hbl hbr)
        nlinarith
      · push Not at hbr
        have hd : (A * u * u + B * u + C) - (A * r * r + B * r + C) =
            (r - u) * (A * (r - u) - (2 * A * r + B)) := by ring
        have hp : 0 ≤ A * (r - u) - (2 * A * r + B) := by
          have : 0 ≤ A * (r - u) := mul_nonneg hA.le (sub_nonneg.mpr hru)
          linarith
        linarith [mul_nonneg (sub_nonneg.mpr hru) hp]
    · push Not at hbl
      have hd : (A * u * u + B * u + C) - (A * l * l + B * l + C) =
          (u - l) * (A * (u - l) + (2 * A * l + B)) := by ring
      have hp : 0 ≤ A * (u - l) + (2 * A * l + B) := by
        have : 0 ≤ A * (u - l) := mul_nonneg hA.le (sub_nonneg.mpr hle)
        linarith
      linarith [mul_nonneg (sub_nonneg.mpr hle) hp]

lemma truncSumZ_nonneg {xs : List (ℤ × ℤ)} (hw : ∀ p ∈ xs, 0 ≤ p.2) (U : ℝ) :
    0 ≤ truncSumZ xs U := by
  induction xs with
  | nil => simp [truncSumZ]
  | cons p xs ih =>
    unfold truncSumZ
    have hp : (0 : ℝ) ≤ (p.2 : ℝ) * (max 0 ((p.1 : ℝ) - U)) ^ 2 :=
      mul_nonneg (by exact_mod_cast hw p List.mem_cons_self) (sq_nonneg _)
    exact add_nonneg hp (ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)))

private lemma truncSumZ_zero_of_le (xs : List (ℤ × ℤ)) (U : ℝ) (hx : ∀ p ∈ xs, (p.1 : ℝ) ≤ U) :
    truncSumZ xs U = 0 := by
  induction xs with
  | nil => simp [truncSumZ]
  | cons p xs ih =>
    have hp : (p.1 : ℝ) - U ≤ 0 := by linarith [hx p List.mem_cons_self]
    simp only [truncSumZ, max_eq_left hp, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    exact ih (fun q hq => hx q (List.mem_cons_of_mem _ hq))

private lemma checkSegs_sound {low high : List (ℤ × ℤ)} {pts : List ℤ}
    (hhi0 : ∀ p ∈ high, p.1 ≤ refMxZ) (hlw : ∀ p ∈ low, 0 ≤ p.2)
    (hok : checkSegs low high pts = true) {U : ℝ}
    (hhead : match pts.head? with | none => False | some h => (h : ℝ) ≤ U) (hmx : U ≤ (refMxZ : ℝ)) :
    truncSumZ high U ≤ truncSumZ low U := by
  induction pts with
  | nil => simp [checkSegs] at hok
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [checkSegs, decide_eq_true_eq] at hok
      have ha : (a : ℝ) = (refMxZ : ℝ) := by exact_mod_cast hok
      have hhead' : (a : ℝ) ≤ U := hhead
      have hU : U = (refMxZ : ℝ) := le_antisymm hmx (ha ▸ hhead')
      have hzH : truncSumZ high U = 0 :=
        truncSumZ_zero_of_le high U (fun p hp => by
          have hp1 : (p.1 : ℝ) ≤ (refMxZ : ℝ) := by exact_mod_cast hhi0 p hp
          linarith)
      rw [hzH]
      exact truncSumZ_nonneg hlw U
    | cons b bs =>
      simp only [checkSegs, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨hle, hno⟩, hquad⟩, hrest⟩
      rcases le_or_gt U (b : ℝ) with hUb | hbU
      · have hz : ∀ p ∈ low ++ high, p.1 ≤ a ∨ b ≤ p.1 := by
          intro p hp
          have ha := List.all_eq_true.mp hno p hp
          exact of_decide_eq_true ha
        have hsumL := qCoeff_sum low (fun p hp => hz p (List.mem_append_left _ hp)) hhead hUb
        have hsumH := qCoeff_sum high (fun p hp => hz p (List.mem_append_right _ hp)) hhead hUb
        simp only [segQuadOk, Bool.and_eq_true, decide_eq_true_eq] at hquad
        rcases hquad with ⟨⟨hql, hqr⟩, hqmin⟩
        have hqlR : 0 ≤ ((qCoeffA b low - qCoeffA b high : ℤ) : ℝ) * (a : ℝ) * (a : ℝ) +
            ((qCoeffB b low - qCoeffB b high : ℤ) : ℝ) * (a : ℝ) +
            ((qCoeffC b low - qCoeffC b high : ℤ) : ℝ) := by exact_mod_cast hql
        have hqrR : 0 ≤ ((qCoeffA b low - qCoeffA b high : ℤ) : ℝ) * (b : ℝ) * (b : ℝ) +
            ((qCoeffB b low - qCoeffB b high : ℤ) : ℝ) * (b : ℝ) +
            ((qCoeffC b low - qCoeffC b high : ℤ) : ℝ) := by exact_mod_cast hqr
        have hqminR : 0 < ((qCoeffA b low - qCoeffA b high : ℤ) : ℝ) →
            2 * ((qCoeffA b low - qCoeffA b high : ℤ) : ℝ) * (a : ℝ) < -((qCoeffB b low - qCoeffB b high : ℤ) : ℝ) →
            -((qCoeffB b low - qCoeffB b high : ℤ) : ℝ) < 2 * ((qCoeffA b low - qCoeffA b high : ℤ) : ℝ) * (b : ℝ) →
            0 ≤ 4 * ((qCoeffA b low - qCoeffA b high : ℤ) : ℝ) * ((qCoeffC b low - qCoeffC b high : ℤ) : ℝ) -
                ((qCoeffB b low - qCoeffB b high : ℤ) : ℝ) * ((qCoeffB b low - qCoeffB b high : ℤ) : ℝ) := by
          intro h1 h2 h3
          have hbZ : 0 < qCoeffA b low - qCoeffA b high ∧
              2 * (qCoeffA b low - qCoeffA b high) * a < -(qCoeffB b low - qCoeffB b high) ∧
              -(qCoeffB b low - qCoeffB b high) < 2 * (qCoeffA b low - qCoeffA b high) * b :=
            ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
          simp only [hbZ, and_self, ↓reduceIte, decide_eq_true_eq] at hqmin
          exact_mod_cast hqmin
        have hnn := quad_seg_nonneg hhead hUb hqlR hqrR hqminR
        push_cast at hnn
        linarith
      · exact ih hrest hbU.le

lemma truncSumR_le_of_Forall₂ {ds : List (IV × ℤ)} {rs : List (ℝ × ℤ)} (h : List.Forall₂ (fun p q => InIV p.1 q.1 ∧ p.2 = q.2) ds rs)
    (hw : ∀ p ∈ ds, 0 ≤ p.2) (u : ℝ) :
    truncSumZ (ds.map (fun p => (p.1.l, p.2))) ((S_val : ℝ) * u) ≤
    (S_val : ℝ) ^ 2 * truncSumR rs u := by
  induction h with
  | nil => simp [truncSumZ, truncSumR]
  | cons h0 hrest ih =>
    rename_i d r ds' rs'
    have hs := S_posR
    have hw0 : (0 : ℝ) ≤ (d.2 : ℝ) := by exact_mod_cast hw d List.mem_cons_self
    have hrest_v := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    have hlo : (d.1.l : ℝ) - (S_val : ℝ) * u ≤ (S_val : ℝ) * (r.1 - u) := by linarith [h0.1.1]
    have hmax : max 0 ((d.1.l : ℝ) - (S_val : ℝ) * u) ≤ (S_val : ℝ) * max 0 (r.1 - u) :=
      max_le (mul_nonneg hs.le (le_max_left _ _))
        (le_trans hlo (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.le))
    have hsq : max 0 ((d.1.l : ℝ) - (S_val : ℝ) * u) ^ 2 ≤ ((S_val : ℝ) * max 0 (r.1 - u)) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hmax 2
    simp only [List.map_cons, truncSumZ, truncSumR, mul_add]
    rw [h0.2] at hw0 ⊢
    have hm : (r.2 : ℝ) * max 0 ((d.1.l : ℝ) - (S_val : ℝ) * u) ^ 2 ≤
        (S_val : ℝ) ^ 2 * ((r.2 : ℝ) * max 0 (r.1 - u) ^ 2) := by
      calc (r.2 : ℝ) * max 0 ((d.1.l : ℝ) - (S_val : ℝ) * u) ^ 2
          ≤ (r.2 : ℝ) * ((S_val : ℝ) * max 0 (r.1 - u)) ^ 2 := mul_le_mul_of_nonneg_left hsq hw0
        _ = (S_val : ℝ) ^ 2 * ((r.2 : ℝ) * max 0 (r.1 - u) ^ 2) := by ring
    linarith

lemma truncSumR_ref_le_hi {ds : List (IV × ℤ)} {rs : List (ℝ × ℤ)} (h : List.Forall₂ (fun p q => InIV p.1 q.1 ∧ p.2 = q.2) ds rs)
    (hw : ∀ p ∈ ds, 0 ≤ p.2) (u : ℝ) :
    (S_val : ℝ) ^ 2 * truncSumR rs u ≤
    truncSumZ (ds.map (fun p => (p.1.h, p.2))) ((S_val : ℝ) * u) := by
  induction h with
  | nil => simp [truncSumZ, truncSumR]
  | cons h0 hrest ih =>
    rename_i d r ds' rs'
    have hs := S_posR
    have hw0 : (0 : ℝ) ≤ (d.2 : ℝ) := by exact_mod_cast hw d List.mem_cons_self
    have hrest_v := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    have hhi : (S_val : ℝ) * (r.1 - u) ≤ (d.1.h : ℝ) - (S_val : ℝ) * u := by linarith [h0.1.2]
    have hmax : (S_val : ℝ) * max 0 (r.1 - u) ≤ max 0 ((d.1.h : ℝ) - (S_val : ℝ) * u) := by
      rw [mul_max_of_nonneg 0 (r.1 - u) hs.le, mul_zero]; exact max_le_max le_rfl hhi
    have hsq : ((S_val : ℝ) * max 0 (r.1 - u)) ^ 2 ≤ max 0 ((d.1.h : ℝ) - (S_val : ℝ) * u) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hs.le (le_max_left _ _)) hmax 2
    simp only [List.map_cons, truncSumZ, truncSumR, mul_add]
    rw [h0.2] at hw0 ⊢
    have hm : (S_val : ℝ) ^ 2 * ((r.2 : ℝ) * max 0 (r.1 - u) ^ 2) ≤
        (r.2 : ℝ) * max 0 ((d.1.h : ℝ) - (S_val : ℝ) * u) ^ 2 := by
      calc (S_val : ℝ) ^ 2 * ((r.2 : ℝ) * max 0 (r.1 - u) ^ 2)
          = (r.2 : ℝ) * ((S_val : ℝ) * max 0 (r.1 - u)) ^ 2 := by ring
        _ ≤ (r.2 : ℝ) * max 0 ((d.1.h : ℝ) - (S_val : ℝ) * u) ^ 2 := mul_le_mul_of_nonneg_left hsq hw0
    linarith

lemma shellsIV_weights (t : IV) : ∀ p ∈ shellsIV t, 0 ≤ p.2 := by
  intro p hp
  have hw : p.2 = 1 ∨ p.2 = 2 := by
    unfold shellsIV at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h
    · right; exact congrArg Prod.snd h
    · left; exact congrArg Prod.snd h
    · right; exact congrArg Prod.snd h
    · left; exact congrArg Prod.snd h
    · right; exact congrArg Prod.snd h
    · left; exact congrArg Prod.snd h
    · right; exact congrArg Prod.snd h
    · right; exact congrArg Prod.snd h
    · right; exact congrArg Prod.snd h
    · right; exact congrArg Prod.snd h
    · right; exact congrArg Prod.snd h
    · right; exact congrArg Prod.snd h
  rcases hw with h | h <;> rw [h] <;> decide

lemma shellsIV_len (t : IV) : (shellsIV t).length = 12 := by rfl

lemma truncSumR_nonneg_of_shells (v u : ℝ) : 0 ≤ truncSumR (shellsR v) u := by
  dsimp only [shellsR, truncSumR]; positivity

private lemma refHiList_le_refMxZ : ∀ p ∈ refHiList, p.1 ≤ refMxZ := by decide +kernel

lemma truncSumR_ref_zero_of_ge {u : ℝ} (hu : (refMxZ : ℝ) ≤ (S_val : ℝ) * u) :
    truncSumR (shellsR 0) u = 0 := by
  have href := inIV_shells inIV_zero ref_args_ok
  have hle := truncSumR_ref_le_hi href (shellsIV_weights (ivC 0)) u
  have hz : truncSumZ refHiList ((S_val : ℝ) * u) = 0 :=
    truncSumZ_zero_of_le refHiList ((S_val : ℝ) * u) (fun p hp => by
      have : (p.1 : ℝ) ≤ refMxZ := by exact_mod_cast refHiList_le_refMxZ p hp
      linarith)
  have h0 := truncSumR_nonneg_of_shells 0 u
  have hS2 : 0 < (S_val : ℝ) ^ 2 := sq_pos_of_pos S_posR
  rw [show (shellsIV (ivC 0)).map (fun p => (p.1.h, p.2)) = refHiList from rfl] at hle
  rw [hz] at hle
  nlinarith

private lemma checkTail_idx {ds : List (IV × ℤ)} {rs : List (ℝ × ℤ)}
    (h : List.Forall₂ (fun p q => InIV p.1 q.1 ∧ p.2 = q.2) ds rs)
    (htail : checkTailIV ds = true) :
    ((S_val : ℝ) * (rs[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (rs[i]!).1) := by
  rcases h with _ | ⟨h0, h⟩; · simp [checkTailIV] at htail
  rcases h with _ | ⟨h1, h⟩; · simp [checkTailIV] at htail
  rcases h with _ | ⟨h2, h⟩; · simp [checkTailIV] at htail
  rcases h with _ | ⟨h3, h⟩; · simp [checkTailIV] at htail
  rcases h with _ | ⟨h4, h⟩; · simp [checkTailIV] at htail
  rcases h with _ | ⟨h5, h⟩; · simp [checkTailIV] at htail
  rcases h with _ | ⟨h6, h⟩; · simp [checkTailIV] at htail
  rcases h with _ | ⟨h7, h⟩; · simp [checkTailIV] at htail
  rcases h with _ | ⟨h8, h⟩; · simp [checkTailIV] at htail
  rcases h with _ | ⟨h9, h⟩; · simp [checkTailIV] at htail
  rcases h with _ | ⟨h10, h⟩; · simp [checkTailIV] at htail
  rcases h with _ | ⟨h11, h⟩; · simp [checkTailIV] at htail
  cases h
  · simp only [checkTailIV, decide_eq_true_eq] at htail
    rcases htail with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩
    refine ⟨?_, ?_⟩
    · simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
      exact le_trans (by exact_mod_cast c11) h11.1.1
    · intro i hi hne
      interval_cases i <;> simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
      · exact le_trans (by exact_mod_cast c0) h0.1.1
      · exact le_trans (by exact_mod_cast c1) h1.1.1
      · exact le_trans (by exact_mod_cast c2) h2.1.1
      · exact le_trans (by exact_mod_cast c3) h3.1.1
      · exact le_trans (by exact_mod_cast c4) h4.1.1
      · exact le_trans (by exact_mod_cast c5) h5.1.1
      · exact le_trans (by exact_mod_cast c6) h6.1.1
      · exact le_trans (by exact_mod_cast c7) h7.1.1
      · exact le_trans (by exact_mod_cast c8) h8.1.1
      · exact le_trans (by exact_mod_cast c9) h9.1.1
      · exact le_trans (by exact_mod_cast c10) h10.1.1
      · contradiction
  · simp [checkTailIV] at htail

lemma refHiList_eq_shells : refHiList = (shellsIV (ivC 0)).map (fun p => (p.1.h, p.2)) := rfl

attribute [local irreducible] buildPts shellsIV shellsArgsIV refIV refHiList refMinZ cutExact refMxZ

private lemma checkLeaf_sound {t : IV} (hok : checkLeaf t = true)
    {v : ℝ} (hv : InIV t v) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  unfold checkLeaf at hok
  dsimp only at hok
  split_ifs at hok with hargs
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨htail, hcov⟩
  have ha := of_decide_eq_true hargs
  have hs := inIV_shells hv ha
  have hlow_tail := checkTail_idx hs htail
  refine ⟨hlow_tail.1, hlow_tail.2, fun u hu => ?_⟩
  rcases le_or_gt ((S_val : ℝ) * u) (refMxZ : ℝ) with humx | humx
  · set pts := buildPts ((shellsIV t).map (fun p => (p.1.l, p.2))) refHiList cutExact refMxZ
    have hne : pts ≠ [] := by intro he; rw [he] at hcov; simp [checkCover] at hcov
    obtain ⟨ph, pt, hpts⟩ := List.exists_cons_of_ne_nil hne
    change checkCover ((shellsIV t).map (fun p => (p.1.l, p.2))) refHiList pts = true at hcov
    rw [hpts] at hcov
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at hcov
    rcases hcov with ⟨rfl, hsegs⟩
    have hhead : match (cutExact :: pt).head? with | none => False | some h => (h : ℝ) ≤ (S_val : ℝ) * u := hu
    have hlw : ∀ q ∈ ((shellsIV t).map (fun p => (p.1.l, p.2))), 0 ≤ q.2 := fun q hq => by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact shellsIV_weights t p hp
    have hsz := checkSegs_sound refHiList_le_refMxZ hlw hsegs hhead humx
    rw [refHiList_eq_shells] at hsz
    have href := inIV_shells inIV_zero ref_args_ok
    have h1 := truncSumR_ref_le_hi href (shellsIV_weights (ivC 0)) u
    have h2 := truncSumR_le_of_Forall₂ hs (shellsIV_weights t) u
    have hS2 : 0 < (S_val : ℝ) ^ 2 := sq_pos_of_pos S_posR
    nlinarith
  · rw [truncSumR_ref_zero_of_ge humx.le]
    exact truncSumR_nonneg_of_shells v u

lemma checkMTree_sound {T : MTree} {lo hi : ℤ} (hok : checkMTree T lo hi = true)
    {v : ℝ} (hv : (lo : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (hi : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  induction T generalizing lo hi with
  | leaf => exact checkLeaf_sound hok hv
  | split l r ihl ihr =>
    unfold checkMTree at hok
    dsimp only at hok
    simp only [Bool.and_eq_true] at hok
    set mid := (lo + hi) / 2
    rcases le_or_gt ((S_val : ℝ) * v) (mid : ℝ) with hvm | hvm
    · exact ihl hok.1 ⟨hv.1, hvm⟩
    · exact ihr hok.2 ⟨hvm.le, hv.2⟩

end Sphere.Work.M813
