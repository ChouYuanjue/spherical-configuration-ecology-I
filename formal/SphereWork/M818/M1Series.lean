import SphereWork.M818.M1Block
import SphereWork.M818.M1Tail
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks
open Sphere.Proofs.M818M2

namespace Sphere.Proofs.M818M1

def md (q : ℝ) : ℝ := 2 * q + rr * (1 - q)
def msb (q : ℝ) : ℝ := (3 * q + rr * (1 - q) - 1) / md q
def msc (q : ℝ) : ℝ := 2 * rr * (1 - q) / md q

/-- Values of the monomial `x^n` at `t1,t2,t3,t4` (and a dummy diagonal slot). -/
def xvec (q : ℝ) (n : ℕ) : Fin 5 → ℝ :=
  ![1, (msb q) ^ n, (msc q) ^ n, (0 : ℝ) ^ n, 0]

/-- Values of the derivative `n x^(n-1)/Delta` at `t1,t2,t3,t4`. -/
def hvec (q : ℝ) (n : ℕ) : Fin 5 → ℝ :=
  ![(n : ℝ) / md q,
    (n : ℝ) * (msb q) ^ (n - 1) / md q,
    (n : ℝ) * (msc q) ^ (n - 1) / md q,
    (n : ℝ) * (0 : ℝ) ^ (n - 1) / md q,
    0]

def mX : ℕ → ℝ → ℝ
  | 0, _ => 4
  | 1, q => -2 + 3 * msc q + 4 * (1 - q) / md q
  | n + 2, q =>
      (-2 + 3 * (msc q) ^ (n + 2) +
        (1 - q) * (2 * ((n + 2 : ℝ) / md q) +
          (1 - rr) * (((n + 2 : ℝ) / md q) * (msc q) ^ (n + 1))))

def mY : ℕ → ℝ → ℝ
  | 0, _ => 4
  | 1, q => -2 + (3 + 4 * rr - 4 * rr / q) * msc q + 12 * (1 - q) / md q
  | n + 2, q =>
      (-2 + (msc q) ^ (n + 2) * (3 + 4 * rr - 4 * rr / q) +
        (1 - q) * (2 * ((n + 2 : ℝ) / md q) +
          (5 + 7 * rr) * (((n + 2 : ℝ) / md q) * (msc q) ^ (n + 1))))

def mZ : ℕ → ℝ → ℝ
  | 0, _ => -4
  | 1, q => -4 - 2 * msb q + (1 + 2 * rr) * msc q
  | n + 2, q =>
      (-4 - 2 * (msb q) ^ (n + 2) + (1 + 2 * rr) * (msc q) ^ (n + 2) +
        (1 - q) * (2 * ((n + 2 : ℝ) / md q) -
          (1 + rr) * (((n + 2 : ℝ) / md q) * (msc q) ^ (n + 1))))

def mX3 : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, q => 4 * (1 - 2 * q) / md q
  | n + 2, q =>
      (-2 + (msc q) ^ (n + 2) +
        (1 - q) * (2 * ((n + 2 : ℝ) / md q) +
          (1 + rr) * (((n + 2 : ℝ) / md q) * (msc q) ^ (n + 1))))

def seqX (q : ℝ) (n : ℕ) : ℝ := bX q (xvec q n) (hvec q n)
def seqY (q : ℝ) (n : ℕ) : ℝ := bY q (xvec q n) (hvec q n)
def seqYq (q : ℝ) (n : ℕ) : ℝ := bYq q (xvec q n) (hvec q n)
def seqZ (q : ℝ) (n : ℕ) : ℝ := bZ q (xvec q n) (hvec q n)
def seqX3 (q : ℝ) (n : ℕ) : ℝ := bX3 q (xvec q n) (hvec q n)
def seqL (q : ℝ) (n : ℕ) : ℝ := bL q (xvec q n)

lemma md_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < md q := by
  dsimp [md]
  have hR : 0 < 1 - q := by linarith
  have hrr := rr_pos
  positivity

lemma xvec_apply_zero (q : ℝ) (n : ℕ) : xvec q n 0 = 1 := rfl
lemma xvec_apply_one (q : ℝ) (n : ℕ) : xvec q n 1 = (msb q) ^ n := rfl
lemma xvec_apply_two (q : ℝ) (n : ℕ) : xvec q n 2 = (msc q) ^ n := rfl
lemma xvec_apply_three (q : ℝ) (n : ℕ) : xvec q n 3 = (0 : ℝ) ^ n := rfl
lemma xvec_apply_four (q : ℝ) (n : ℕ) : xvec q n 4 = 0 := rfl
lemma hvec_apply_zero (q : ℝ) (n : ℕ) : hvec q n 0 = (n : ℝ) / md q := rfl
lemma hvec_apply_one (q : ℝ) (n : ℕ) : hvec q n 1 = (n : ℝ) * (msb q) ^ (n - 1) / md q := rfl
lemma hvec_apply_two (q : ℝ) (n : ℕ) : hvec q n 2 = (n : ℝ) * (msc q) ^ (n - 1) / md q := rfl
lemma hvec_apply_three (q : ℝ) (n : ℕ) : hvec q n 3 = (n : ℝ) * (0 : ℝ) ^ (n - 1) / md q := rfl
lemma hvec_apply_four (q : ℝ) (n : ℕ) : hvec q n 4 = 0 := rfl

lemma seqX_eq (q : ℝ) (hmd : md q ≠ 0) (n : ℕ) : seqX q n = mX n q := by
  cases n with
  | zero => simp [seqX, bX, xvec, hvec, mX]; norm_num
  | succ n =>
    cases n with
    | zero =>
        simp [seqX, bX, xvec, hvec, mX, msc, msb, md, rr]
        ring_nf
        try simp [rr_sq, sq2_sq]
    | succ n =>
        simp [seqX, bX, xvec, hvec, mX, msc, msb, md, rr]
        ring_nf
        try simp [rr_sq, sq2_sq]

lemma seqY_eq (q : ℝ) (hq : q ≠ 0) (hmd : md q ≠ 0) (n : ℕ) : seqY q n = mY n q := by
  cases n with
  | zero => simp [seqY, bY, xvec, hvec, mY]; field_simp [hq]; try ring
  | succ n =>
    cases n with
    | zero =>
        simp [seqY, bY, xvec, hvec, mY, msc, msb, md, rr]
        field_simp [hq]
        ring
    | succ n =>
        simp [seqY, bY, xvec, hvec, mY, msc, msb, md, rr]
        field_simp [hq]
        ring

lemma seqYq_eq (q : ℝ) (hq : q ≠ 0) (n : ℕ) : seqYq q n = q * seqY q n := by
  unfold seqYq seqY bYq bY
  field_simp [hq]
  try ring

lemma seqZ_eq (q : ℝ) (hmd : md q ≠ 0) (n : ℕ) :
    seqZ q n = mZ n q + 2 * seqL q n := by
  cases n with
  | zero => simp [seqZ, seqL, bZ, bL, xvec, hvec, mZ]; ring
  | succ n =>
    cases n with
    | zero =>
        simp [seqZ, seqL, bZ, bL, xvec, hvec, mZ, msc, msb, md, rr]
        ring_nf
        try simp [rr_sq, sq2_sq]
    | succ n =>
        simp [seqZ, seqL, bZ, bL, xvec, hvec, mZ, msc, msb, md, rr]
        ring_nf
        try simp [rr_sq, sq2_sq]

lemma seqX3_eq (q : ℝ) (hmd : md q ≠ 0) (n : ℕ) : seqX3 q n = mX3 n q := by
  cases n with
  | zero => simp [seqX3, bX3, xvec, hvec, mX3]; norm_num
  | succ n =>
    cases n with
    | zero =>
        simp [seqX3, bX3, xvec, hvec, mX3]
        unfold msc
        field_simp [hmd]
        unfold md
        ring
    | succ n =>
        simp [seqX3, bX3, xvec, hvec, mX3]
        field_simp [hmd]
        unfold msc md rr
        ring_nf
        try simp [sq2_sq]


/-! ## Exponential series and monomial expansion -/

lemma hasSum_exp_series (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rw [Real.exp_eq_exp_ℝ]
  simpa using h

lemma hasSum_deriv_exp_series (y : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * y ^ (n - 1) / (n.factorial : ℝ)) (Real.exp y) := by
  let g : ℕ → ℝ := fun n => (n : ℝ) * y ^ (n - 1) / (n.factorial : ℝ)
  have hf := hasSum_exp_series y
  have hshift : HasSum (fun n : ℕ => g (n + 1)) (Real.exp y - ∑ i ∈ Finset.range 1, g i) := by
    convert hf using 1
    · ext n
      simp only [g, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      try ring
    · simp [g]
  have hg0 : g 0 = 0 := by simp [g]
  have h := (hasSum_nat_add_iff' 1 (f := g)).mp (by simpa [Finset.sum_range_one, hg0] using hshift)
  simpa [g] using h

def ccoef (q lam : ℝ) (n : ℕ) : ℝ :=
  lam * Real.exp (lam * t4 q) * (lam * md q) ^ n / (n.factorial : ℝ)

lemma hasSum_g_series (q lam x : ℝ) :
    HasSum (fun n : ℕ => ccoef q lam n * x ^ n)
      (lam * Real.exp (lam * (t4 q + md q * x))) := by
  have h := (hasSum_exp_series (lam * md q * x)).mul_left (lam * Real.exp (lam * t4 q))
  convert h using 1
  · ext n
    unfold ccoef
    have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [mul_pow]
    field_simp [hfac]
    ring
  · rw [mul_assoc, ← Real.exp_add]
    congr 1
    ring

lemma hasSum_h_series (q lam x : ℝ) (hΔ : md q ≠ 0) :
    HasSum (fun n : ℕ => ccoef q lam n * ((n : ℝ) * x ^ (n - 1) / md q))
      (lam ^ 2 * Real.exp (lam * (t4 q + md q * x))) := by
  have hder := hasSum_deriv_exp_series (lam * md q * x)
  have h := hder.mul_left (lam ^ 2 * Real.exp (lam * t4 q))
  convert h using 1
  · ext n
    cases n with
    | zero => simp [ccoef]
    | succ n =>
        unfold ccoef
        simp only [Nat.add_sub_cancel]
        have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp [hfac, hΔ]
        ring
  · rw [mul_assoc, ← Real.exp_add]
    congr 1
    ring


def xval (q : ℝ) (l : Fin 5) : ℝ := ![1, msb q, msc q, 0, 0] l

def Gfun (q lam : ℝ) : Fin 5 → ℝ :=
  ![lam * Real.exp (lam * t1 q), lam * Real.exp (lam * t2 q),
    lam * Real.exp (lam * t3 q), lam * Real.exp (lam * t4 q), 0]

def Hfun (q lam : ℝ) : Fin 5 → ℝ :=
  ![lam ^ 2 * Real.exp (lam * t1 q), lam ^ 2 * Real.exp (lam * t2 q),
    lam ^ 2 * Real.exp (lam * t3 q), lam ^ 2 * Real.exp (lam * t4 q), 0]

lemma hasSum_G_component (q lam : ℝ) (hΔ : md q ≠ 0) (l : Fin 5) :
    HasSum (fun n : ℕ => ccoef q lam n * xvec q n l) (Gfun q lam l) := by
  fin_cases l
  · have h := hasSum_g_series q lam 1
    have ht : t4 q + md q = t1 q := by unfold t1 t4 md; ring
    simpa [xvec_apply_zero, Gfun, ht] using h
  · have h := hasSum_g_series q lam (msb q)
    have ht : t4 q + md q * msb q = t2 q := by
      unfold t2 t4 msb
      field_simp [hΔ]
      ring
    simpa [xvec_apply_one, Gfun, ht] using h
  · have h := hasSum_g_series q lam (msc q)
    have ht : t4 q + md q * msc q = t3 q := by
      unfold t3 t4 msc
      field_simp [hΔ]
      ring
    simpa [xvec_apply_two, Gfun, ht] using h
  · have h := hasSum_g_series q lam 0
    have ht : t4 q + md q * 0 = t4 q := by ring
    simpa [xvec_apply_three, Gfun, ht] using h
  · simp [xvec, Gfun]

lemma hasSum_H_component (q lam : ℝ) (hΔ : md q ≠ 0) (l : Fin 5) :
    HasSum (fun n : ℕ => ccoef q lam n * hvec q n l) (Hfun q lam l) := by
  fin_cases l
  · have h := hasSum_h_series q lam 1 hΔ
    have ht : t4 q + md q = t1 q := by unfold t1 t4 md; ring
    simpa [hvec_apply_zero, Hfun, ht] using h
  · have h := hasSum_h_series q lam (msb q) hΔ
    have ht : t4 q + md q * msb q = t2 q := by
      unfold t2 t4 msb
      field_simp [hΔ]
      ring
    simpa [hvec_apply_one, Hfun, ht] using h
  · have h := hasSum_h_series q lam (msc q) hΔ
    have ht : t4 q + md q * msc q = t3 q := by
      unfold t3 t4 msc
      field_simp [hΔ]
      ring
    simpa [hvec_apply_two, Hfun, ht] using h
  · have h := hasSum_h_series q lam 0 hΔ
    have ht : t4 q + md q * 0 = t4 q := by ring
    simpa [hvec_apply_three, Hfun, ht] using h
  · simp [hvec, Hfun]

lemma hasSum_lin (c : ℕ → ℝ) (u v : ℕ → Fin 5 → ℝ) (U V : Fin 5 → ℝ)
    (α β : Fin 5 → ℝ)
    (hu : ∀ l : Fin 5, HasSum (fun n : ℕ => c n * u n l) (U l))
    (hv : ∀ l : Fin 5, HasSum (fun n : ℕ => c n * v n l) (V l)) :
    HasSum (fun n : ℕ => c n * ∑ l : Fin 5, (α l * u n l + β l * v n l))
      (∑ l : Fin 5, (α l * U l + β l * V l)) := by
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin 5)),
      HasSum (fun n : ℕ => c n * (α l * u n l + β l * v n l))
        (α l * U l + β l * V l) := by
    intro l _
    have ha := (hu l).mul_left (α l)
    have hb := (hv l).mul_left (β l)
    have h := ha.add hb
    convert h using 1
    · ext n; ring
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin 5))) hterm
  convert hsum using 1
  · ext n
    rw [Finset.mul_sum]

lemma hasSum_seqX (q lam : ℝ) (hΔ : md q ≠ 0) :
    HasSum (fun n : ℕ => ccoef q lam n * seqX q n) (bX q (Gfun q lam) (Hfun q lam)) := by
  let α : Fin 5 → ℝ := ![-2, 0, 3, 3, 0]
  let β : Fin 5 → ℝ := ![2 * (1 - q), 0, (1 - rr) * (1 - q), (1 + rr) * (1 - q), 0]
  have hu := hasSum_G_component q lam hΔ
  have hv := hasSum_H_component q lam hΔ
  have h := hasSum_lin (ccoef q lam) (xvec q) (hvec q) (Gfun q lam) (Hfun q lam) α β hu hv
  have hfun : (fun n : ℕ => ccoef q lam n * seqX q n) =
      (fun n : ℕ => ccoef q lam n * ∑ l : Fin 5, (α l * xvec q n l + β l * hvec q n l)) := by
    funext n
    simp only [seqX, bX, α, β, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    ring
  have hval : (∑ l : Fin 5, (α l * Gfun q lam l + β l * Hfun q lam l)) =
      bX q (Gfun q lam) (Hfun q lam) := by
    simp only [bX, α, β, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    ring
  rw [hfun, ← hval]
  exact h

lemma hasSum_seqY (q lam : ℝ) (hΔ : md q ≠ 0) :
    HasSum (fun n : ℕ => ccoef q lam n * seqY q n) (bY q (Gfun q lam) (Hfun q lam)) := by
  let α : Fin 5 → ℝ := ![-2, 0, 3 + 4 * rr - 4 * rr / q, 3 - 4 * rr + 4 * rr / q, 0]
  let β : Fin 5 → ℝ := ![2 * (1 - q), 0, (5 + 7 * rr) * (1 - q), (5 - 7 * rr) * (1 - q), 0]
  have hu := hasSum_G_component q lam hΔ
  have hv := hasSum_H_component q lam hΔ
  have h := hasSum_lin (ccoef q lam) (xvec q) (hvec q) (Gfun q lam) (Hfun q lam) α β hu hv
  have hfun : (fun n : ℕ => ccoef q lam n * seqY q n) =
      (fun n : ℕ => ccoef q lam n * ∑ l : Fin 5, (α l * xvec q n l + β l * hvec q n l)) := by
    funext n
    simp only [seqY, bY, α, β, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    ring
  have hval : (∑ l : Fin 5, (α l * Gfun q lam l + β l * Hfun q lam l)) =
      bY q (Gfun q lam) (Hfun q lam) := by
    simp only [bY, α, β, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    ring
  rw [hfun, ← hval]
  exact h

lemma hasSum_seqZ (q lam : ℝ) (hΔ : md q ≠ 0) :
    HasSum (fun n : ℕ => ccoef q lam n * seqZ q n) (bZ q (Gfun q lam) (Hfun q lam)) := by
  let α : Fin 5 → ℝ := ![-2, 0, -1, -1, 0]
  let β : Fin 5 → ℝ := ![2 * (1 - q), 0, -(1 + rr) * (1 - q), -(1 - rr) * (1 - q), 0]
  have hu := hasSum_G_component q lam hΔ
  have hv := hasSum_H_component q lam hΔ
  have h := hasSum_lin (ccoef q lam) (xvec q) (hvec q) (Gfun q lam) (Hfun q lam) α β hu hv
  have hfun : (fun n : ℕ => ccoef q lam n * seqZ q n) =
      (fun n : ℕ => ccoef q lam n * ∑ l : Fin 5, (α l * xvec q n l + β l * hvec q n l)) := by
    funext n
    simp only [seqZ, bZ, α, β, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    ring
  have hval : (∑ l : Fin 5, (α l * Gfun q lam l + β l * Hfun q lam l)) =
      bZ q (Gfun q lam) (Hfun q lam) := by
    simp only [bZ, α, β, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    ring
  rw [hfun, ← hval]
  exact h

lemma hasSum_seqX3 (q lam : ℝ) (hΔ : md q ≠ 0) :
    HasSum (fun n : ℕ => ccoef q lam n * seqX3 q n) (bX3 q (Gfun q lam) (Hfun q lam)) := by
  let α : Fin 5 → ℝ := ![-2, 0, 1, 1, 0]
  let β : Fin 5 → ℝ := ![2 * (1 - q), 0, (1 + rr) * (1 - q), (1 - rr) * (1 - q), 0]
  have hu := hasSum_G_component q lam hΔ
  have hv := hasSum_H_component q lam hΔ
  have h := hasSum_lin (ccoef q lam) (xvec q) (hvec q) (Gfun q lam) (Hfun q lam) α β hu hv
  have hfun : (fun n : ℕ => ccoef q lam n * seqX3 q n) =
      (fun n : ℕ => ccoef q lam n * ∑ l : Fin 5, (α l * xvec q n l + β l * hvec q n l)) := by
    funext n
    simp only [seqX3, bX3, α, β, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    ring
  have hval : (∑ l : Fin 5, (α l * Gfun q lam l + β l * Hfun q lam l)) =
      bX3 q (Gfun q lam) (Hfun q lam) := by
    simp only [bX3, α, β, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    ring
  rw [hfun, ← hval]
  exact h

lemma hasSum_seqL (q lam : ℝ) (hΔ : md q ≠ 0) :
    HasSum (fun n : ℕ => ccoef q lam n * seqL q n) (bL q (Gfun q lam)) := by
  let α : Fin 5 → ℝ := ![1, 1, -(1 + rr), -(1 - rr), 0]
  let β : Fin 5 → ℝ := ![0, 0, 0, 0, 0]
  have hu := hasSum_G_component q lam hΔ
  have hv := hasSum_H_component q lam hΔ
  have h := hasSum_lin (ccoef q lam) (xvec q) (hvec q) (Gfun q lam) (Hfun q lam) α β hu hv
  have hfun : (fun n : ℕ => ccoef q lam n * seqL q n) =
      (fun n : ℕ => ccoef q lam n * ∑ l : Fin 5, (α l * xvec q n l + β l * hvec q n l)) := by
    funext n
    simp only [seqL, bL, α, β, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    ring
  have hval : (∑ l : Fin 5, (α l * Gfun q lam l + β l * Hfun q lam l)) =
      bL q (Gfun q lam) := by
    simp only [bL, α, β, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    ring
  rw [hfun, ← hval]
  exact h

end Sphere.Proofs.M818M1
