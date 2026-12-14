import SphereTasks.Part6
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace Sphere.Work.M633

open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

def S_nat : ℕ := 281474976710656
def S_val : ℤ := 281474976710656

lemma S_posN : 0 < S_nat := by decide
lemma S_posZ : (0 : ℤ) < S_val := by decide
lemma S_posR : (0 : ℝ) < S_nat := by unfold S_nat; norm_num
lemma S_val_eq : (S_val : ℝ) = (S_nat : ℝ) := by unfold S_val S_nat; norm_num

abbrev Ball := ℤ × ℕ

def InBall (b : Ball) (x : ℝ) : Prop := |((S_nat : ℝ) * x) - (b.1 : ℝ)| ≤ (b.2 : ℝ)

lemma inBall_eq {b : Ball} {x y : ℝ} (h : InBall b x) (heq : x = y) : InBall b y := heq ▸ h

def zeroB : Ball := (0, 0)
def oneB : Ball := (S_val, 0)

lemma zeroB_in : InBall zeroB (0 : ℝ) := by unfold InBall zeroB; simp
lemma oneB_in : InBall oneB (1 : ℝ) := by unfold InBall oneB; rw [S_val_eq]; simp

def qBall (p : ℤ) (q : ℕ) : Ball := ((p * S_val) / (q : ℤ), 1)

lemma inBall_qBall (p : ℤ) {q : ℕ} (hq : 0 < q) : InBall (qBall p q) ((p : ℝ) / q) := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let d : ℤ := (p * S_val) / (q : ℤ)
  let m : ℤ := (p * S_val) % (q : ℤ)
  have hm0 : 0 ≤ m := Int.emod_nonneg _ hqZ.ne'
  have hmq : m < q := Int.emod_lt_of_pos _ hqZ
  have hdiv : d * (q : ℤ) + m = p * S_val := Int.ediv_mul_add_emod (p * S_val) q
  have hdivR : (d : ℝ) * q + m = (p : ℝ) * S_nat := by
    rw [← S_val_eq]; exact_mod_cast hdiv
  have hd_eq : (S_nat : ℝ) * ((p : ℝ) / q) - (d : ℝ) = (m : ℝ) / q := by
    field_simp [hqR.ne']
    linarith only [hdivR]
  have hm0R : (0 : ℝ) ≤ m := by exact_mod_cast hm0
  have hmqR : (m : ℝ) ≤ q := by exact_mod_cast hmq.le
  unfold InBall qBall
  change |((S_nat : ℝ) * ((p : ℝ) / q)) - (d : ℝ)| ≤ 1
  rw [hd_eq, abs_of_nonneg (div_nonneg hm0R hqR.le), div_le_one hqR]
  exact hmqR

@[inline] def bAdd (a b : Ball) : Ball := (a.1 + b.1, a.2 + b.2)
@[inline] def bSub (a b : Ball) : Ball := (a.1 - b.1, a.2 + b.2)
@[inline] def bNeg (a : Ball) : Ball := (-a.1, a.2)
@[inline] def bMul (a b : Ball) : Ball :=
  ((a.1 * b.1) / S_val, (a.1.natAbs * b.2 + (b.1.natAbs + b.2) * a.2) / S_nat + 2)

lemma inBall_add {a b : Ball} {x y : ℝ} (ha : InBall a x) (hb : InBall b y) :
    InBall (bAdd a b) (x + y) := by
  unfold InBall bAdd at *
  push_cast
  calc |((S_nat : ℝ) * (x + y)) - (a.1 + b.1)|
      = |(S_nat * x - a.1) + (S_nat * y - b.1)| := by ring_nf
  _ ≤ |S_nat * x - a.1| + |S_nat * y - b.1| := abs_add_le _ _
  _ ≤ a.2 + b.2 := add_le_add ha hb

lemma inBall_sub {a b : Ball} {x y : ℝ} (ha : InBall a x) (hb : InBall b y) :
    InBall (bSub a b) (x - y) := by
  unfold InBall bSub at *
  push_cast
  calc |((S_nat : ℝ) * (x - y)) - (a.1 - b.1)|
      = |(S_nat * x - a.1) - (S_nat * y - b.1)| := by ring_nf
  _ ≤ |S_nat * x - a.1| + |S_nat * y - b.1| := abs_sub _ _
  _ ≤ a.2 + b.2 := add_le_add ha hb

lemma inBall_neg {a : Ball} {x : ℝ} (ha : InBall a x) : InBall (bNeg a) (-x) := by
  unfold InBall bNeg at *
  push_cast
  calc |((S_nat : ℝ) * (-x)) - -(a.1 : ℝ)| = |-(S_nat * x - a.1)| := by ring_nf
  _ = |S_nat * x - a.1| := abs_neg _
  _ ≤ a.2 := ha

private lemma natAbs_cast_eq (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl

lemma inBall_mul {a b : Ball} {x y : ℝ} (ha : InBall a x) (hb : InBall b y) :
    InBall (bMul a b) (x * y) := by
  unfold InBall at ha hb ⊢
  unfold bMul
  set X : ℝ := (S_nat : ℝ) * x
  set Y : ℝ := (S_nat : ℝ) * y
  have hYabs : |Y| ≤ (b.1.natAbs : ℝ) + b.2 := by
    calc |Y| = |(Y - (b.1 : ℝ)) + (b.1 : ℝ)| := by ring_nf
    _ ≤ |Y - (b.1 : ℝ)| + |(b.1 : ℝ)| := abs_add_le _ _
    _ ≤ (b.2 : ℝ) + (b.1.natAbs : ℝ) := add_le_add hb (le_of_eq (natAbs_cast_eq b.1))
    _ = (b.1.natAbs : ℝ) + b.2 := by ring
  have haabs : |(a.1 : ℝ)| = (a.1.natAbs : ℝ) := natAbs_cast_eq a.1
  have hXY : |X * Y - (a.1 : ℝ) * b.1| ≤ (a.1.natAbs : ℝ) * b.2 + ((b.1.natAbs : ℝ) + b.2) * a.2 := by
    have hid : X * Y - (a.1 : ℝ) * b.1 = (a.1 : ℝ) * (Y - b.1) + Y * (X - a.1) := by ring
    rw [hid]
    calc |(a.1 : ℝ) * (Y - b.1) + Y * (X - a.1)|
        ≤ |(a.1 : ℝ) * (Y - b.1)| + |Y * (X - a.1)| := abs_add_le _ _
    _ = |(a.1 : ℝ)| * |Y - b.1| + |Y| * |X - a.1| := by rw [abs_mul, abs_mul]
    _ ≤ (a.1.natAbs : ℝ) * b.2 + ((b.1.natAbs : ℝ) + b.2) * a.2 := by
        rw [haabs]; exact add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
          (mul_le_mul hYabs ha (abs_nonneg _) (by positivity))
  let qZ : ℤ := (a.1 * b.1) / S_val
  let mZ : ℤ := (a.1 * b.1) % S_val
  have hmZ0 : 0 ≤ mZ := Int.emod_nonneg _ S_posZ.ne'
  have hmZlt : mZ < S_val := Int.emod_lt_of_pos _ S_posZ
  have hdivZ : qZ * S_val + mZ = a.1 * b.1 := Int.ediv_mul_add_emod (a.1 * b.1) S_val
  have hdivZR : (qZ : ℝ) * S_nat + mZ = (a.1 : ℝ) * b.1 := by
    rw [← S_val_eq]; exact_mod_cast hdivZ
  have hZerr : |(a.1 : ℝ) * b.1 / S_nat - qZ| ≤ 1 := by
    have heq : (a.1 : ℝ) * b.1 / S_nat - qZ = (mZ : ℝ) / S_nat := by
      field_simp [S_posR.ne']; linarith only [hdivZR]
    rw [heq, abs_of_nonneg (div_nonneg (by exact_mod_cast hmZ0) S_posR.le), div_le_one S_posR]
    rw [← S_val_eq]; exact_mod_cast hmZlt.le
  let errN : ℕ := a.1.natAbs * b.2 + (b.1.natAbs + b.2) * a.2
  have hNdiv : (errN : ℝ) / S_nat ≤ ((errN / S_nat : ℕ) : ℝ) + 1 := by
    have h1 : errN < S_nat * (errN / S_nat + 1) := by
      have h := Nat.div_add_mod errN S_nat
      have hm := Nat.mod_lt errN S_posN
      linarith
    have h1R : (errN : ℝ) ≤ (S_nat : ℝ) * ((errN / S_nat : ℕ) + 1) := by exact_mod_cast h1.le
    rw [div_le_iff₀ S_posR]; linarith only [h1R]
  have hmain : (S_nat : ℝ) * (x * y) = X * Y / S_nat := by
    simp only [X, Y]; field_simp [S_posR.ne']
  have hXY_div : |X * Y / S_nat - (a.1 : ℝ) * b.1 / S_nat| ≤ (errN : ℝ) / S_nat := by
    rw [← sub_div, abs_div, abs_of_pos S_posR]
    exact div_le_div_of_nonneg_right (by simpa [errN] using hXY) S_posR.le
  push_cast
  calc |((S_nat : ℝ) * (x * y)) - qZ|
      = |(X * Y / S_nat - (a.1 : ℝ) * b.1 / S_nat) + ((a.1 : ℝ) * b.1 / S_nat - qZ)| := by
          rw [hmain]; ring_nf
  _ ≤ |X * Y / S_nat - (a.1 : ℝ) * b.1 / S_nat| + |(a.1 : ℝ) * b.1 / S_nat - qZ| := abs_add_le _ _
  _ ≤ (errN : ℝ) / S_nat + 1 := add_le_add hXY_div hZerr
  _ ≤ (((errN / S_nat : ℕ) : ℝ) + 1) + 1 := add_le_add hNdiv le_rfl
  _ = ((errN / S_nat : ℕ) : ℝ) + 2 := by ring

def bUp (b : Ball) : ℤ := b.1 + (b.2 : ℤ)
def bLo (b : Ball) : ℤ := b.1 - (b.2 : ℤ)
def bAbs (b : Ball) : ℤ := (b.1.natAbs : ℤ) + (b.2 : ℤ)
def bPosHi (b : Ball) : ℤ := let u := b.1 + (b.2 : ℤ); if u < 0 then 0 else u

lemma inBall_le_bUp {b : Ball} {x : ℝ} (h : InBall b x) : (S_nat : ℝ) * x ≤ bUp b := by
  unfold InBall at h; unfold bUp; push_cast
  have h2 := (abs_le.mp h).2
  linarith only [h2]

lemma bLo_le_inBall {b : Ball} {x : ℝ} (h : InBall b x) : (bLo b : ℝ) ≤ (S_nat : ℝ) * x := by
  unfold InBall at h; unfold bLo; push_cast
  have h1 := (abs_le.mp h).1
  linarith only [h1]

lemma abs_inBall_le_bAbs {b : Ball} {x : ℝ} (h : InBall b x) : (S_nat : ℝ) * |x| ≤ bAbs b := by
  have hS : (S_nat : ℝ) * |x| = |(S_nat : ℝ) * x| := by rw [abs_mul, abs_of_pos S_posR]
  have htri : |(S_nat : ℝ) * x| ≤ |(S_nat : ℝ) * x - b.1| + |(b.1 : ℝ)| := by
    calc |(S_nat : ℝ) * x| = |((S_nat : ℝ) * x - b.1) + b.1| := by ring_nf
    _ ≤ |(S_nat : ℝ) * x - b.1| + |(b.1 : ℝ)| := abs_add_le _ _
  unfold InBall at h; unfold bAbs; push_cast
  linarith only [hS, htri, h, natAbs_cast_eq b.1]

lemma max_zero_inBall_le_bPosHi {b : Ball} {x : ℝ} (h : InBall b x) :
    (S_nat : ℝ) * max 0 x ≤ bPosHi b := by
  unfold bPosHi; dsimp only
  have hS : (S_nat : ℝ) * max 0 x = max 0 ((S_nat : ℝ) * x) := by
    rw [mul_max_of_nonneg _ _ S_posR.le, mul_zero]
  rw [hS]
  have h1 := inBall_le_bUp h; unfold bUp at h1; push_cast at h1
  split_ifs with hu <;> push_cast
  · have huR : (b.1 : ℝ) + b.2 < 0 := by exact_mod_cast hu
    exact max_le le_rfl (by linarith only [h1, huR])
  · have huR : (0 : ℝ) ≤ (b.1 : ℝ) + b.2 := by exact_mod_cast not_lt.mp hu
    exact max_le huR h1

def ptBall (i w : ℕ) : Ball := qBall (2 * (i : ℤ) + 1) (2 * w)
def boxBall (i w : ℕ) : Ball :=
  (((2 * (i : ℤ) + 1) * S_val) / (2 * (w : ℤ)), (S_nat + 2 * w - 1) / (2 * w) + 1)

lemma inBall_ptBall (i : ℕ) {w : ℕ} (hw : 0 < w) :
    InBall (ptBall i w) (((2 * (i : ℝ) + 1) / (2 * w))) := by
  have h := inBall_qBall (2 * (i : ℤ) + 1) (Nat.mul_pos (by decide : 0 < 2) hw)
  unfold ptBall
  exact inBall_eq h (by push_cast; ring)

lemma inBall_boxBall {i w : ℕ} {u : ℝ} (hw : 0 < w)
    (hlo : (i : ℝ) / w ≤ u) (hhi : u ≤ ((i + 1 : ℕ) : ℝ) / w) :
    InBall (boxBall i w) u := by
  let uc : ℝ := (2 * (i : ℝ) + 1) / (2 * w)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have huc : |u - uc| ≤ 1 / (2 * (w : ℝ)) := by
    dsimp only [uc]
    push_cast at hhi
    rw [abs_le]
    constructor
    · field_simp [hwR.ne'] at hlo ⊢; linarith only [hlo]
    · field_simp [hwR.ne'] at hhi ⊢; linarith only [hhi]
  have hpt := inBall_ptBall i hw
  unfold InBall ptBall qBall at hpt
  let bc : ℤ := ((2 * (i : ℤ) + 1) * S_val) / ((2 * w : ℕ) : ℤ)
  have hbc : |((S_nat : ℝ) * uc) - (bc : ℝ)| ≤ 1 := by
    simpa [uc, bc] using hpt
  have hradN : S_nat ≤ (2 * w) * ((S_nat + 2 * w - 1) / (2 * w)) := by
    have h2w : 0 < 2 * w := Nat.mul_pos (by decide) hw
    have hd := Nat.div_add_mod (S_nat + 2 * w - 1) (2 * w)
    have hm := Nat.mod_lt (S_nat + 2 * w - 1) h2w
    omega
  have hradR : (S_nat : ℝ) / (2 * (w : ℝ)) ≤ ((S_nat + 2 * w - 1) / (2 * w) : ℕ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hradN.trans_eq (Nat.mul_comm _ _)
  unfold InBall boxBall
  have hbc_eq : ((2 * (i : ℤ) + 1) * S_val) / (2 * (w : ℤ)) = bc := by
    dsimp only [bc]; push_cast; rfl
  rw [hbc_eq]
  push_cast
  calc |((S_nat : ℝ) * u) - (bc : ℝ)|
      = |(S_nat : ℝ) * (u - uc) + (S_nat * uc - bc)| := by ring_nf
  _ ≤ |(S_nat : ℝ) * (u - uc)| + |S_nat * uc - bc| := abs_add_le _ _
  _ = (S_nat : ℝ) * |u - uc| + |S_nat * uc - bc| := by rw [abs_mul, abs_of_pos S_posR]
  _ ≤ (S_nat : ℝ) * (1 / (2 * (w : ℝ))) + 1 := add_le_add (mul_le_mul_of_nonneg_left huc S_posR.le) hbc
  _ = (S_nat : ℝ) / (2 * (w : ℝ)) + 1 := by ring
  _ ≤ (((S_nat + 2 * w - 1) / (2 * w) : ℕ) : ℝ) + 1 := add_le_add hradR le_rfl

def idivUp (a : ℤ) (d : ℕ) : ℤ := -((-a) / (d : ℤ))

lemma le_idivUp {a : ℤ} {d : ℕ} {y : ℝ} (hd : 0 < d) (hy : (d : ℝ) * y ≤ a) :
    y ≤ idivUp a d := by
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm := Int.ediv_mul_le (-a) hdZ.ne'
  have hn : a ≤ idivUp a d * (d : ℤ) := by
    unfold idivUp; linarith only [hm]
  have hnR : (a : ℝ) ≤ (idivUp a d : ℝ) * d := by exact_mod_cast hn
  exact le_of_mul_le_mul_left (hy.trans (by linarith only [hnR])) hdR

-- 3-point Gram nonnegativity and triKernel symmetry
lemma gram_nonneg (x y z : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ (1 - ⟪x, y⟫ ^ 2) * (1 - ⟪x, z⟫ ^ 2) - (⟪y, z⟫ - ⟪x, y⟫ * ⟪x, z⟫) ^ 2 := by
  let u := y - ⟪x, y⟫ • x
  let v := z - ⟪x, z⟫ • x
  have hx2 : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hy2 : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hz2 : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
  have hu2 : ‖u‖ ^ 2 = 1 - ⟪x, y⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [u]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_comm y x, hx2, hy2]
    ring
  have hv2 : ‖v‖ ^ 2 = 1 - ⟪x, z⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_comm z x, hx2, hz2]
    ring
  have huv : ⟪u, v⟫ = ⟪y, z⟫ - ⟪x, y⟫ * ⟪x, z⟫ := by
    dsimp only [u, v]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_comm y x, real_inner_comm z x, hx2]
    ring
  have hcs : ⟪u, v⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm u v
    have h2 : |⟪u, v⟫| ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2
    exact h2
  rw [hu2, hv2, huv] at hcs
  linarith only [hcs]

lemma projectedPower_swap (u v t : ℝ) : ∀ k : ℕ,
    projectedPower u v t k = projectedPower v u t k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rfl
    | succ k1 =>
      cases k1 with
      | zero => simp only [projectedPower]; ring
      | succ k2 =>
        simp only [projectedPower]
        rw [ih (k2 + 1) (by omega), ih k2 (by omega)]
        ring

lemma triKernel_swap01 (n k : ℕ) (p : ℝ → ℝ) (C a b c : ℝ) :
    triKernel n k p C a b c = triKernel n k p C b a c := by
  unfold triKernel
  rw [projectedPower_swap a b c k]
  ring

lemma triKernel_swap12 (n k : ℕ) (p : ℝ → ℝ) (C a b c : ℝ) :
    triKernel n k p C a b c = triKernel n k p C a c b := by
  unfold triKernel
  rw [projectedPower_swap b c a k]
  ring

lemma gram_symm_eq (a b c : ℝ) :
    (1 - a ^ 2) * (1 - b ^ 2) - (c - a * b) ^ 2 = 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c := by
  ring

-- 1D Rational Polynomial Ring for diag(u)
def polyValR : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * polyValR cs x

def polyScaleQ (c : ℚ) (p : List ℚ) : List ℚ := p.map (c * ·)
def polyAddQ : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAddQ p q
def polyMulQ : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => polyAddQ (polyScaleQ a q) (0 :: polyMulQ p q)
def polyCompQ : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => polyAddQ [a] (polyMulQ q (polyCompQ p q))
def polyTrimQ : List ℚ → List ℚ
  | [] => []
  | a :: p => match polyTrimQ p with | [] => if a = 0 then [] else [a] | q => a :: q
def shiftIdxQ (k : ℕ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => ((k : ℚ) * c) :: shiftIdxQ (k + 1) cs
def polyDerivQ : List ℚ → List ℚ
  | [] => []
  | _ :: cs => shiftIdxQ 1 cs

lemma polyValR_scale (c : ℚ) (p : List ℚ) (x : ℝ) :
    polyValR (polyScaleQ c p) x = (c : ℝ) * polyValR p x := by
  induction p with
  | nil => simp [polyScaleQ, polyValR]
  | cons a p ih => change ((c * a : ℚ) : ℝ) + x * polyValR (polyScaleQ c p) x = (c : ℝ) * ((a : ℝ) + x * polyValR p x); rw [ih]; push_cast; ring

lemma polyValR_add (p q : List ℚ) (x : ℝ) :
    polyValR (polyAddQ p q) x = polyValR p x + polyValR q x := by
  induction p generalizing q with
  | nil => cases q <;> simp [polyAddQ, polyValR]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAddQ, polyValR]
    | cons b q => simp only [polyAddQ, polyValR, Rat.cast_add]; rw [ih q]; ring

lemma polyValR_mul (p q : List ℚ) (x : ℝ) :
    polyValR (polyMulQ p q) x = polyValR p x * polyValR q x := by
  induction p with
  | nil => simp [polyMulQ, polyValR]
  | cons a p ih =>
    simp only [polyMulQ, polyValR_add, polyValR_scale, polyValR, Rat.cast_zero, zero_add]
    rw [ih]; ring

lemma polyValR_comp (p q : List ℚ) (x : ℝ) :
    polyValR (polyCompQ p q) x = polyValR p (polyValR q x) := by
  induction p with
  | nil => simp [polyCompQ, polyValR]
  | cons a p ih =>
    simp only [polyCompQ, polyValR_add, polyValR_mul, polyValR, mul_zero, add_zero]
    rw [ih]

lemma polyValR_trim (p : List ℚ) (x : ℝ) :
    polyValR (polyTrimQ p) x = polyValR p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyTrimQ]
    cases h : polyTrimQ p with
    | nil =>
      have hp0 : polyValR p x = 0 := by rw [← ih, h]; rfl
      split_ifs with ha
      · simp [ha, polyValR, hp0]
      · simp [polyValR, hp0]
    | cons b q =>
      have hp : (b : ℝ) + x * polyValR q x = polyValR p x := by rw [← ih, h]; rfl
      simp only [polyValR, hp]

private lemma polyValR_shiftIdx_succ (k : ℕ) (cs : List ℚ) (x : ℝ) :
    polyValR (shiftIdxQ (k + 1) cs) x = polyValR (shiftIdxQ k cs) x + polyValR cs x := by
  induction cs generalizing k with
  | nil => simp [shiftIdxQ, polyValR]
  | cons c cs ih =>
    simp only [shiftIdxQ, polyValR, Nat.cast_add, Nat.cast_one, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast]
    rw [ih (k + 1)]; ring

lemma hasDerivAt_polyValR (cs : List ℚ) (x : ℝ) :
    HasDerivAt (fun t => polyValR cs t) (polyValR (polyDerivQ cs) x) x := by
  induction cs with
  | nil => simpa [polyValR, polyDerivQ] using hasDerivAt_const x (0 : ℝ)
  | cons a cs ih =>
    have hm : HasDerivAt (fun t => (a : ℝ) + t * polyValR cs t)
        (0 + (1 * polyValR cs x + x * polyValR (polyDerivQ cs) x)) x :=
      (hasDerivAt_const x (a : ℝ)).add ((hasDerivAt_id x).mul ih)
    have heq : 0 + (1 * polyValR cs x + x * polyValR (polyDerivQ cs) x) = polyValR (polyDerivQ (a :: cs)) x := by
      cases cs with
      | nil => simp [polyValR, polyDerivQ, shiftIdxQ]
      | cons b bs =>
        simp only [polyDerivQ, shiftIdxQ, polyValR, Nat.cast_one, one_mul]
        rw [polyValR_shiftIdx_succ 1 bs x]
        ring
    simpa only [polyValR, heq] using hm

-- J2R chain rule along line gamma(s) = c + s * delta & 2nd-order Taylor
structure J2R where
  v : ℝ × ℝ × ℝ → ℝ
  g0 : ℝ × ℝ × ℝ → ℝ
  g1 : ℝ × ℝ × ℝ → ℝ
  g2 : ℝ × ℝ × ℝ → ℝ
  h00 : ℝ × ℝ × ℝ → ℝ
  h01 : ℝ × ℝ × ℝ → ℝ
  h02 : ℝ × ℝ × ℝ → ℝ
  h11 : ℝ × ℝ × ℝ → ℝ
  h12 : ℝ × ℝ × ℝ → ℝ
  h22 : ℝ × ℝ × ℝ → ℝ

def segPt (c δ : ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (c.1 + s * δ.1, c.2.1 + s * δ.2.1, c.2.2 + s * δ.2.2)

def HasJ2 (A : J2R) (c δ : ℝ × ℝ × ℝ) : Prop :=
  (∀ s, HasDerivAt (fun t => A.v (segPt c δ t))
    (δ.1 * A.g0 (segPt c δ s) + δ.2.1 * A.g1 (segPt c δ s) + δ.2.2 * A.g2 (segPt c δ s)) s) ∧
  (∀ s, HasDerivAt (fun t => A.g0 (segPt c δ t))
    (δ.1 * A.h00 (segPt c δ s) + δ.2.1 * A.h01 (segPt c δ s) + δ.2.2 * A.h02 (segPt c δ s)) s) ∧
  (∀ s, HasDerivAt (fun t => A.g1 (segPt c δ t))
    (δ.1 * A.h01 (segPt c δ s) + δ.2.1 * A.h11 (segPt c δ s) + δ.2.2 * A.h12 (segPt c δ s)) s) ∧
  (∀ s, HasDerivAt (fun t => A.g2 (segPt c δ t))
    (δ.1 * A.h02 (segPt c δ s) + δ.2.1 * A.h12 (segPt c δ s) + δ.2.2 * A.h22 (segPt c δ s)) s)

def j2rConst (k : ℝ) : J2R :=
  ⟨fun _ => k, fun _ => 0, fun _ => 0, fun _ => 0,
   fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

def j2rAdd (A B : J2R) : J2R :=
  ⟨fun x => A.v x + B.v x, fun x => A.g0 x + B.g0 x, fun x => A.g1 x + B.g1 x, fun x => A.g2 x + B.g2 x,
   fun x => A.h00 x + B.h00 x, fun x => A.h01 x + B.h01 x, fun x => A.h02 x + B.h02 x,
   fun x => A.h11 x + B.h11 x, fun x => A.h12 x + B.h12 x, fun x => A.h22 x + B.h22 x⟩

def j2rSub (A B : J2R) : J2R :=
  ⟨fun x => A.v x - B.v x, fun x => A.g0 x - B.g0 x, fun x => A.g1 x - B.g1 x, fun x => A.g2 x - B.g2 x,
   fun x => A.h00 x - B.h00 x, fun x => A.h01 x - B.h01 x, fun x => A.h02 x - B.h02 x,
   fun x => A.h11 x - B.h11 x, fun x => A.h12 x - B.h12 x, fun x => A.h22 x - B.h22 x⟩

def j2rScale (w : ℝ) (A : J2R) : J2R :=
  ⟨fun x => w * A.v x, fun x => w * A.g0 x, fun x => w * A.g1 x, fun x => w * A.g2 x,
   fun x => w * A.h00 x, fun x => w * A.h01 x, fun x => w * A.h02 x,
   fun x => w * A.h11 x, fun x => w * A.h12 x, fun x => w * A.h22 x⟩

def j2rMul (A B : J2R) : J2R :=
  let hh (ai bi gai gbi gaj gbj : ℝ × ℝ × ℝ → ℝ) := fun x =>
    ai x * B.v x + A.v x * bi x + gai x * gbj x + gaj x * gbi x
  ⟨fun x => A.v x * B.v x,
   fun x => A.g0 x * B.v x + A.v x * B.g0 x,
   fun x => A.g1 x * B.v x + A.v x * B.g1 x,
   fun x => A.g2 x * B.v x + A.v x * B.g2 x,
   hh A.h00 B.h00 A.g0 B.g0 A.g0 B.g0,
   hh A.h01 B.h01 A.g0 B.g0 A.g1 B.g1,
   hh A.h02 B.h02 A.g0 B.g0 A.g2 B.g2,
   hh A.h11 B.h11 A.g1 B.g1 A.g1 B.g1,
   hh A.h12 B.h12 A.g1 B.g1 A.g2 B.g2,
   hh A.h22 B.h22 A.g2 B.g2 A.g2 B.g2⟩

lemma hasJ2_const (k : ℝ) (c δ : ℝ × ℝ × ℝ) : HasJ2 (j2rConst k) c δ := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩ <;>
    simpa [j2rConst] using hasDerivAt_const s _

lemma hasJ2_add {A B : J2R} {c δ : ℝ × ℝ × ℝ} (hA : HasJ2 A c δ) (hB : HasJ2 B c δ) :
    HasJ2 (j2rAdd A B) c δ := by
  rcases hA with ⟨a0, a1, a2, a3⟩; rcases hB with ⟨b0, b1, b2, b3⟩
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · convert (a0 s).add (b0 s) using 1
    · ext t; rfl
    · dsimp only [j2rAdd]; ring
  · convert (a1 s).add (b1 s) using 1
    · ext t; rfl
    · dsimp only [j2rAdd]; ring
  · convert (a2 s).add (b2 s) using 1
    · ext t; rfl
    · dsimp only [j2rAdd]; ring
  · convert (a3 s).add (b3 s) using 1
    · ext t; rfl
    · dsimp only [j2rAdd]; ring

lemma hasJ2_sub {A B : J2R} {c δ : ℝ × ℝ × ℝ} (hA : HasJ2 A c δ) (hB : HasJ2 B c δ) :
    HasJ2 (j2rSub A B) c δ := by
  rcases hA with ⟨a0, a1, a2, a3⟩; rcases hB with ⟨b0, b1, b2, b3⟩
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · convert (a0 s).sub (b0 s) using 1
    · ext t; rfl
    · dsimp only [j2rSub]; ring
  · convert (a1 s).sub (b1 s) using 1
    · ext t; rfl
    · dsimp only [j2rSub]; ring
  · convert (a2 s).sub (b2 s) using 1
    · ext t; rfl
    · dsimp only [j2rSub]; ring
  · convert (a3 s).sub (b3 s) using 1
    · ext t; rfl
    · dsimp only [j2rSub]; ring

lemma hasJ2_scale (w : ℝ) {A : J2R} {c δ : ℝ × ℝ × ℝ} (hA : HasJ2 A c δ) :
    HasJ2 (j2rScale w A) c δ := by
  rcases hA with ⟨a0, a1, a2, a3⟩
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · convert (a0 s).const_mul w using 1
    · ext t; rfl
    · dsimp only [j2rScale]; ring
  · convert (a1 s).const_mul w using 1
    · ext t; rfl
    · dsimp only [j2rScale]; ring
  · convert (a2 s).const_mul w using 1
    · ext t; rfl
    · dsimp only [j2rScale]; ring
  · convert (a3 s).const_mul w using 1
    · ext t; rfl
    · dsimp only [j2rScale]; ring

lemma hasJ2_mul {A B : J2R} {c δ : ℝ × ℝ × ℝ} (hA : HasJ2 A c δ) (hB : HasJ2 B c δ) :
    HasJ2 (j2rMul A B) c δ := by
  rcases hA with ⟨av, ag0, ag1, ag2⟩; rcases hB with ⟨bv, bg0, bg1, bg2⟩
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · convert (av s).mul (bv s) using 1
    · ext t; rfl
    · simp only [j2rMul]; ring
  · convert ((ag0 s).mul (bv s)).add ((av s).mul (bg0 s)) using 1
    · ext t; rfl
    · simp only [j2rMul]; ring
  · convert ((ag1 s).mul (bv s)).add ((av s).mul (bg1 s)) using 1
    · ext t; rfl
    · simp only [j2rMul]; ring
  · convert ((ag2 s).mul (bv s)).add ((av s).mul (bg2 s)) using 1
    · ext t; rfl
    · simp only [j2rMul]; ring

lemma hasJ2_of_1d0 (f f' f'' : ℝ → ℝ) (hf : ∀ u, HasDerivAt f (f' u) u)
    (hf' : ∀ u, HasDerivAt f' (f'' u) u) (c δ : ℝ × ℝ × ℝ) :
    HasJ2 ⟨fun x => f x.1, fun x => f' x.1, fun _ => 0, fun _ => 0,
      fun x => f'' x.1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ c δ := by
  have hL : ∀ s, HasDerivAt (fun t => c.1 + t * δ.1) δ.1 s := fun s => by
    convert (hasDerivAt_const s c.1).add ((hasDerivAt_id s).mul_const δ.1) using 1
    · ext t; dsimp
    · ring
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · convert (hf (c.1 + s * δ.1)).comp s (hL s) using 1
    · ext t; dsimp only [segPt, Function.comp_apply]
    · simp [segPt]; ring
  · convert (hf' (c.1 + s * δ.1)).comp s (hL s) using 1
    · ext t; dsimp only [segPt, Function.comp_apply]
    · simp [segPt]; ring
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)

lemma hasJ2_of_1d1 (f f' f'' : ℝ → ℝ) (hf : ∀ u, HasDerivAt f (f' u) u)
    (hf' : ∀ u, HasDerivAt f' (f'' u) u) (c δ : ℝ × ℝ × ℝ) :
    HasJ2 ⟨fun x => f x.2.1, fun _ => 0, fun x => f' x.2.1, fun _ => 0,
      fun _ => 0, fun _ => 0, fun _ => 0, fun x => f'' x.2.1, fun _ => 0, fun _ => 0⟩ c δ := by
  have hL : ∀ s, HasDerivAt (fun t => c.2.1 + t * δ.2.1) δ.2.1 s := fun s => by
    convert (hasDerivAt_const s c.2.1).add ((hasDerivAt_id s).mul_const δ.2.1) using 1
    · ext t; dsimp
    · ring
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · convert (hf (c.2.1 + s * δ.2.1)).comp s (hL s) using 1
    · ext t; dsimp only [segPt, Function.comp_apply]
    · simp [segPt]; ring
  · simpa using hasDerivAt_const s (0 : ℝ)
  · convert (hf' (c.2.1 + s * δ.2.1)).comp s (hL s) using 1
    · ext t; dsimp only [segPt, Function.comp_apply]
    · simp [segPt]; ring
  · simpa using hasDerivAt_const s (0 : ℝ)

lemma hasJ2_of_1d2 (f f' f'' : ℝ → ℝ) (hf : ∀ u, HasDerivAt f (f' u) u)
    (hf' : ∀ u, HasDerivAt f' (f'' u) u) (c δ : ℝ × ℝ × ℝ) :
    HasJ2 ⟨fun x => f x.2.2, fun _ => 0, fun _ => 0, fun x => f' x.2.2,
      fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun x => f'' x.2.2⟩ c δ := by
  have hL : ∀ s, HasDerivAt (fun t => c.2.2 + t * δ.2.2) δ.2.2 s := fun s => by
    convert (hasDerivAt_const s c.2.2).add ((hasDerivAt_id s).mul_const δ.2.2) using 1
    · ext t; dsimp
    · ring
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · convert (hf (c.2.2 + s * δ.2.2)).comp s (hL s) using 1
    · ext t; dsimp only [segPt, Function.comp_apply]
    · simp [segPt]; ring
  · simpa using hasDerivAt_const s (0 : ℝ)
  · simpa using hasDerivAt_const s (0 : ℝ)
  · convert (hf' (c.2.2 + s * δ.2.2)).comp s (hL s) using 1
    · ext t; dsimp only [segPt, Function.comp_apply]
    · simp [segPt]; ring

lemma taylor2_seg {A : J2R} {c δ : ℝ × ℝ × ℝ} {M : ℝ} (hA : HasJ2 A c δ)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      δ.1 ^ 2 * A.h00 (segPt c δ s) + δ.2.1 ^ 2 * A.h11 (segPt c δ s) + δ.2.2 ^ 2 * A.h22 (segPt c δ s) +
      2 * (δ.1 * δ.2.1 * A.h01 (segPt c δ s) + δ.1 * δ.2.2 * A.h02 (segPt c δ s) +
        δ.2.1 * δ.2.2 * A.h12 (segPt c δ s)) ≤ M) :
    A.v (segPt c δ 1) ≤ A.v c + (δ.1 * A.g0 c + δ.2.1 * A.g1 c + δ.2.2 * A.g2 c) + M / 2 := by
  rcases hA with ⟨hv, hg0, hg1, hg2⟩
  let φ : ℝ → ℝ := fun s => A.v (segPt c δ s)
  let φ' : ℝ → ℝ := fun s => δ.1 * A.g0 (segPt c δ s) + δ.2.1 * A.g1 (segPt c δ s) + δ.2.2 * A.g2 (segPt c δ s)
  let φ'' : ℝ → ℝ := fun s =>
    δ.1 ^ 2 * A.h00 (segPt c δ s) + δ.2.1 ^ 2 * A.h11 (segPt c δ s) + δ.2.2 ^ 2 * A.h22 (segPt c δ s) +
    2 * (δ.1 * δ.2.1 * A.h01 (segPt c δ s) + δ.1 * δ.2.2 * A.h02 (segPt c δ s) +
      δ.2.1 * δ.2.2 * A.h12 (segPt c δ s))
  have hφ' : ∀ s, HasDerivAt φ' (φ'' s) s := fun s => by
    have h := (((hg0 s).const_mul δ.1).add ((hg1 s).const_mul δ.2.1)).add ((hg2 s).const_mul δ.2.2)
    convert h using 1
    dsimp only [φ'']; ring
  let hfun : ℝ → ℝ := fun s => M * s - φ' s
  have hhderiv : ∀ s, HasDerivAt hfun (M - φ'' s) s := fun s => by
    convert ((hasDerivAt_id s).const_mul M).sub (hφ' s) using 1
    · ext t; dsimp only [hfun]; simp
    · ring
  have hmon1 : MonotoneOn hfun (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ => (hhderiv s).continuousAt.continuousWithinAt)
      (fun s _ => (hhderiv s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hhderiv s).deriv]
    exact sub_nonneg.mpr (hM s (interior_subset hs))
  have hle1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ' s ≤ φ' 0 + M * s := fun s hs => by
    have h0s := hmon1 (by norm_num) hs hs.1
    dsimp only [hfun] at h0s
    linarith only [h0s]
  let kfun : ℝ → ℝ := fun s => φ 0 + φ' 0 * s + M / 2 * s ^ 2 - φ s
  have hkderiv : ∀ s, HasDerivAt kfun (φ' 0 + M * s - φ' s) s := fun s => by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have h1 := ((hasDerivAt_const s (φ 0)).add ((hasDerivAt_id s).const_mul (φ' 0))).add (hpow.const_mul (M / 2))
    convert h1.sub (hv s) using 1
    · ext t; dsimp only [kfun, φ]; simp
    · ring
  have hmon2 : MonotoneOn kfun (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ => (hkderiv s).continuousAt.continuousWithinAt)
      (fun s _ => (hkderiv s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hkderiv s).deriv]
    exact sub_nonneg.mpr (hle1 s (interior_subset hs))
  have h01 := hmon2 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1)
  have hc : segPt c δ 0 = c := by simp [segPt]
  dsimp only [kfun, φ, φ'] at h01
  rw [hc] at h01
  linarith only [h01]

end Sphere.Work.M633
