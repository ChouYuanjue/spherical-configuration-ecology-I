import SphereTasks.Part1B
import SphereTasks.Part4
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M412Aux

/-! ### Exact shift sums of the square antiprism `qEight` -/

structure Q2 where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

def Q2.mul (x y : Q2) : Q2 :=
  ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

def Q2.conj (x : Q2) : Q2 := ⟨x.a, -x.b⟩

def Q2.pow (x : Q2) : ℕ → Q2
  | 0 => ⟨1, 0⟩
  | n + 1 => Q2.mul (Q2.pow x n) x

def Q2.toReal (x : Q2) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2

lemma Q2.toReal_mul (x y : Q2) :
    (Q2.mul x y).toReal = x.toReal * y.toReal := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold Q2.toReal Q2.mul
  push_cast
  ring_nf
  rw [hsq]

lemma Q2.toReal_pow (x : Q2) (n : ℕ) :
    (Q2.pow x n).toReal = (x.toReal) ^ n := by
  induction n with
  | zero => simp [Q2.pow, Q2.toReal]
  | succ n ih =>
    rw [Q2.pow, Q2.toReal_mul, ih, pow_succ]

lemma Q2.conj_mul (x y : Q2) : Q2.conj (Q2.mul x y) = Q2.mul (Q2.conj x) (Q2.conj y) := by
  rcases x with ⟨xa, xb⟩
  rcases y with ⟨ya, yb⟩
  simp [Q2.conj, Q2.mul]
  ring

lemma Q2.conj_pow (x : Q2) (n : ℕ) : Q2.conj (Q2.pow x n) = Q2.pow (Q2.conj x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Q2.pow, Q2.conj_mul, ih, Q2.pow]

/-- Twice the rational part of `(2 + sqrt 2)^n`. -/
def q8A (n : ℕ) : ℤ := 2 * (Q2.pow ⟨2, 1⟩ n).a

lemma q8A_real (n : ℕ) :
    (2 + Real.sqrt 2) ^ n + (2 - Real.sqrt 2) ^ n = (q8A n : ℝ) := by
  have h1 : Q2.toReal ⟨2, 1⟩ = 2 + Real.sqrt 2 := by simp [Q2.toReal]
  have h2 : Q2.toReal ⟨2, -1⟩ = 2 - Real.sqrt 2 := by simp [Q2.toReal]; ring
  have hp1 : (2 + Real.sqrt 2) ^ n = (Q2.pow ⟨2, 1⟩ n).toReal := by
    rw [← h1, ← Q2.toReal_pow]
  have hp2 : (2 - Real.sqrt 2) ^ n = (Q2.pow ⟨2, -1⟩ n).toReal := by
    rw [← h2, ← Q2.toReal_pow]
  have hconj : Q2.pow ⟨2, -1⟩ n = Q2.conj (Q2.pow ⟨2, 1⟩ n) := by
    have hc : (⟨2, -1⟩ : Q2) = Q2.conj ⟨2, 1⟩ := rfl
    rw [hc, Q2.conj_pow]
  rw [hp1, hp2, hconj]
  simp [Q2.toReal, Q2.conj, q8A]
  ring

/-- The rational value of `P_n(qEight)` used in the paper and in `check.py`. -/
def q8Ref (n : ℕ) : ℝ :=
  (8 * (4 : ℝ) ^ n + 4 * (2 : ℝ) ^ n +
    16 * ∑ i ∈ Finset.range (n / 2 + 1),
      ((Nat.choose n (2 * i) : ℕ) : ℝ) * (2 : ℝ) ^ (n - i)) / (3 : ℝ) ^ n

/-- The rational part identity for the finite range needed by M412. -/
lemma q8A_eq_sum (n : ℕ) (hn3 : 3 ≤ n) (hn16 : n ≤ 16) :
    q8A n = 2 * ∑ i ∈ Finset.range (n / 2 + 1),
      Nat.choose n (2 * i) * 2 ^ (n - i) := by
  interval_cases n <;> decide

lemma one_add_cap_plus :
    1 + (-(1 / 3 : ℝ) + (1 - 1 / 3) / Real.sqrt 2) = (2 + Real.sqrt 2) / 3 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  ring_nf
  rw [hsq]
  ring

lemma one_add_cap_minus :
    1 + (-(1 / 3 : ℝ) - (1 - 1 / 3) / Real.sqrt 2) = (2 - Real.sqrt 2) / 3 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  ring_nf
  rw [hsq]
  ring

lemma qEight_shiftSum_range (hM405 : M405) (n : ℕ) (hn3 : 3 ≤ n) (hn16 : n ≤ 16) :
    shiftSum qEight n = q8Ref n := by
  have h405 := (hM405.2.2.2.2 (1/3) (by norm_num) (by norm_num)).2.1 (fun x => (1+x)^n)
  unfold qEight shiftSum
  rw [h405]
  unfold squareEnergy
  dsimp only
  rw [one_add_cap_plus, one_add_cap_minus]
  norm_num
  rw [div_pow, div_pow, div_pow, div_pow]
  have hq := q8A_real n
  have hqsum := q8A_eq_sum n hn3 hn16
  have hsplit : 8 * ((2 + Real.sqrt 2) ^ n / (3 : ℝ) ^ n) +
      8 * ((2 - Real.sqrt 2) ^ n / (3 : ℝ) ^ n) =
      8 * (q8A n : ℝ) / (3 : ℝ) ^ n := by
    have h1 : 8 * ((2 + Real.sqrt 2) ^ n / (3 : ℝ) ^ n) +
        8 * ((2 - Real.sqrt 2) ^ n / (3 : ℝ) ^ n) =
        8 * (((2 + Real.sqrt 2) ^ n + (2 - Real.sqrt 2) ^ n) / (3 : ℝ) ^ n) := by ring
    rw [h1, hq]
    ring
  have hrearr : 8 * ((4 : ℝ) ^ n / (3 : ℝ) ^ n) +
      4 * ((2 : ℝ) ^ n / (3 : ℝ) ^ n) +
      8 * ((2 + Real.sqrt 2) ^ n / (3 : ℝ) ^ n) +
      8 * ((2 - Real.sqrt 2) ^ n / (3 : ℝ) ^ n) =
      8 * ((4 : ℝ) ^ n / (3 : ℝ) ^ n) +
      4 * ((2 : ℝ) ^ n / (3 : ℝ) ^ n) +
      (8 * ((2 + Real.sqrt 2) ^ n / (3 : ℝ) ^ n) +
      8 * ((2 - Real.sqrt 2) ^ n / (3 : ℝ) ^ n)) := by ring
  rw [hrearr, hsplit]
  have hA : (q8A n : ℝ) = 2 * ((∑ i ∈ Finset.range (n / 2 + 1),
      Nat.choose n (2 * i) * 2 ^ (n - i) : ℕ) : ℝ) := by
    exact_mod_cast hqsum
  rw [hA]
  unfold q8Ref
  push_cast
  ring

end Sphere.Proofs.M412Aux
