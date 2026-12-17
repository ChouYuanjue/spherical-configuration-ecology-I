import SphereTasks.Part1B
import Mathlib.Algebra.Polynomial.Derivative

/-!
# M123, part 1: Legendre polynomials and the kernel coefficients

`leg l` is the Legendre polynomial given by the recurrence of `vLegendre`, and `u l m` is its
`m`-th derivative. The identities `J1`, `J1'`, `J3` (derivatives of the classical relations
`P'_{n+1} = t P'_n + (n+1) P_n`, `t P'_n - P'_{n-1} = n P_n` and of the Legendre equation) are
proved by induction on `m`.

For the degree-`l` kernel we use the coefficients
`kap a b l m = (l-m)!/(l+m)! * u_{l,m}(a) * u_{l,m}(b)`. The main result `kap_step` says that
they satisfy the three-term recurrence of `vLegendre`, once multiplication by `Re w` is read
on coefficient sequences through `gsh` (with `R = |w|^2 = (1-a^2)(1-b^2)`).
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Polynomial

namespace Sphere.Work.M123
open Sphere Sphere.Tasks

/-- Legendre polynomials, by the same three-term recurrence as `vLegendre`. -/
def leg : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | j+2 => C ((2*(j:ℝ)+3)/((j:ℝ)+2)) * X * leg (j+1) - C (((j:ℝ)+1)/((j:ℝ)+2)) * leg j

/-- `leg` evaluates to `vLegendre`; so `u l 0` is the Legendre polynomial itself. -/
theorem eval_leg (t : ℝ) : ∀ l : ℕ, (leg l).eval t = vLegendre l t
  | 0 => by simp [leg, vLegendre]
  | 1 => by simp [leg, vLegendre]
  | j+2 => by
      have h1 := eval_leg t (j+1)
      have h0 := eval_leg t j
      simp only [leg, vLegendre, eval_sub, eval_mul, eval_C, eval_X, h1, h0]
      have hj : (j:ℝ) + 2 ≠ 0 := by positivity
      field_simp

theorem leg_rec_eval (j : ℕ) (t : ℝ) :
    ((j:ℝ)+2) * (leg (j+2)).eval t =
      (2*(j:ℝ)+3) * t * (leg (j+1)).eval t - ((j:ℝ)+1) * (leg j).eval t := by
  have hj : (j:ℝ) + 2 ≠ 0 := by positivity
  simp only [leg, eval_sub, eval_mul, eval_C, eval_X]
  field_simp

theorem leg_rec_deriv_eval (j : ℕ) (t : ℝ) :
    ((j:ℝ)+2) * (derivative (leg (j+2))).eval t =
      (2*(j:ℝ)+3) * ((leg (j+1)).eval t + t * (derivative (leg (j+1))).eval t) -
        ((j:ℝ)+1) * (derivative (leg j)).eval t := by
  have hj : (j:ℝ) + 2 ≠ 0 := by positivity
  simp only [leg, derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
    mul_one, eval_sub, eval_add, eval_mul, eval_C, eval_X]
  field_simp

/-- `P'_{n+1} = t P'_n + (n+1) P_n` and `t P'_{n+1} - P'_n = (n+1) P_{n+1}`. -/
theorem leg_BC : ∀ n : ℕ, ∀ t : ℝ,
    (derivative (leg (n+1))).eval t = t * (derivative (leg n)).eval t + ((n:ℝ)+1) * (leg n).eval t ∧
    t * (derivative (leg (n+1))).eval t - (derivative (leg n)).eval t =
      ((n:ℝ)+1) * (leg (n+1)).eval t
  | 0, t => by simp [leg]
  | n+1, t => by
      obtain ⟨hB0, hC0⟩ := leg_BC n t
      have hrd := leg_rec_deriv_eval n t
      have hr := leg_rec_eval n t
      have hn : (n:ℝ) + 2 ≠ 0 := by positivity
      have hB1 : (derivative (leg (n+2))).eval t =
          t * (derivative (leg (n+1))).eval t + ((n:ℝ)+2) * (leg (n+1)).eval t := by
        apply mul_left_cancel₀ hn
        linear_combination hrd + ((n:ℝ)+1) * hC0
      refine ⟨by push_cast; linear_combination hB1, ?_⟩
      push_cast
      linear_combination t * hB1 - hr + t * hC0 - hB0

/-- The `m`-th derivative of the `l`-th Legendre polynomial. -/
def u (l m : ℕ) : ℝ[X] := derivative^[m] (leg l)

theorem du (l m : ℕ) : derivative (u l m) = u l (m+1) := by
  simp only [u]
  exact (Function.iterate_succ_apply' _ _ _).symm

theorem u_zero (l : ℕ) : u l 0 = leg l := rfl
theorem u_one (l : ℕ) : u l 1 = derivative (leg l) := rfl

theorem polyB (n : ℕ) : u (n+1) 1 = X * u n 1 + C ((n:ℝ)+1) * u n 0 := by
  apply Polynomial.funext; intro t
  simp only [u_one, u_zero, eval_add, eval_mul, eval_X, eval_C]
  exact (leg_BC n t).1

theorem polyC (n : ℕ) : u n 1 = X * u (n+1) 1 - C ((n:ℝ)+1) * u (n+1) 0 := by
  apply Polynomial.funext; intro t
  simp only [u_one, u_zero, eval_sub, eval_mul, eval_X, eval_C]
  linear_combination (-1:ℝ) * (leg_BC n t).2

theorem polyD (n : ℕ) : (X * X - 1) * u (n+1) 1 = C ((n:ℝ)+1) * (X * u (n+1) 0 - u n 0) := by
  apply Polynomial.funext; intro t
  obtain ⟨hB0, hC0⟩ := leg_BC n t
  simp only [u_one, u_zero, eval_sub, eval_mul, eval_X, eval_C, eval_one]
  linear_combination (-1:ℝ) * hB0 + t * hC0

theorem polyODE : ∀ n : ℕ, (1 - X * X) * u n 2 = C 2 * X * u n 1 - C ((n:ℝ)*((n:ℝ)+1)) * u n 0
  | 0 => by simp [u, leg]
  | k+1 => by
      have h := congrArg derivative (polyD k)
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, derivative_one, du,
        one_mul, mul_one, zero_mul, zero_add, sub_zero] at h
      apply Polynomial.funext; intro t
      have he := congrArg (eval t) h
      have hC0 := (leg_BC k t).2
      simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one] at he
      simp only [u_one, u_zero] at he
      simp only [eval_sub, eval_mul, eval_X, eval_C, eval_one, u_one, u_zero]
      push_cast
      linear_combination (-1:ℝ) * he - ((k:ℝ)+1) * hC0

/-- The `m`-th derivative of `P'_{n+1} = t P'_n + (n+1) P_n`. -/
theorem J1 (n : ℕ) : ∀ m : ℕ, u (n+1) (m+1) = X * u n (m+1) + C ((n:ℝ)+m+1) * u n m
  | 0 => by simpa using polyB n
  | m+1 => by
      have h := congrArg derivative (J1 n m)
      simp only [derivative_add, derivative_mul, derivative_X, derivative_C, du, one_mul,
        zero_mul, zero_add] at h
      apply Polynomial.funext; intro t
      have he := congrArg (eval t) h
      simp only [eval_add, eval_mul, eval_X, eval_C] at he ⊢
      push_cast
      linear_combination he

/-- The `m`-th derivative of `P'_n = t P'_{n+1} - (n+1) P_{n+1}`. -/
theorem J1' (n : ℕ) : ∀ m : ℕ, u n (m+1) = X * u (n+1) (m+1) - C ((n:ℝ)+1-m) * u (n+1) m
  | 0 => by simpa using polyC n
  | m+1 => by
      have h := congrArg derivative (J1' n m)
      simp only [derivative_sub, derivative_mul, derivative_X, derivative_C, du, one_mul,
        zero_mul, zero_add] at h
      apply Polynomial.funext; intro t
      have he := congrArg (eval t) h
      simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C] at he ⊢
      push_cast
      linear_combination he

/-- The `m`-th derivative of the Legendre equation. -/
theorem J3 (n : ℕ) : ∀ m : ℕ, (1 - X * X) * u n (m+2) =
    C (2*((m:ℝ)+1)) * X * u n (m+1) - C (((n:ℝ)-m)*((n:ℝ)+m+1)) * u n m
  | 0 => by simpa using polyODE n
  | m+1 => by
      have h := congrArg derivative (J3 n m)
      simp only [derivative_sub, derivative_mul, derivative_X, derivative_C, derivative_one, du,
        one_mul, mul_one, zero_mul, zero_add, zero_sub] at h
      apply Polynomial.funext; intro t
      have he := congrArg (eval t) h
      simp only [eval_sub, eval_add, eval_neg, eval_mul, eval_X, eval_C, eval_one] at he ⊢
      push_cast
      linear_combination he

theorem leg_natDegree : ∀ l : ℕ, (leg l).natDegree ≤ l
  | 0 => by simp [leg]
  | 1 => by simp [leg]
  | j+2 => by
      have h1 := leg_natDegree (j+1)
      have h0 := leg_natDegree j
      simp only [leg]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        have hx : (C ((2*(j:ℝ)+3)/((j:ℝ)+2)) * X).natDegree ≤ 1 :=
          (natDegree_C_mul_le _ _).trans natDegree_X_le
        omega
      · exact (natDegree_C_mul_le _ _).trans (by omega)

theorem u_eq_zero {l m : ℕ} (h : l < m) : u l m = 0 :=
  iterate_derivative_eq_zero (lt_of_le_of_lt (leg_natDegree l) h)

/-! ### Evaluated identities -/

/-- Value of the `m`-th derivative of the `l`-th Legendre polynomial. -/
def U (l m : ℕ) (t : ℝ) : ℝ := (u l m).eval t

theorem U_zero {l m : ℕ} (h : l < m) (t : ℝ) : U l m t = 0 := by
  simp [U, u_eq_zero h]

theorem U_J1 (n m : ℕ) (t : ℝ) :
    U (n+1) (m+1) t = t * U n (m+1) t + ((n:ℝ)+m+1) * U n m t := by
  have h := congrArg (eval t) (J1 n m)
  simpa only [U, eval_add, eval_mul, eval_X, eval_C] using h

theorem U_J1' (n m : ℕ) (t : ℝ) :
    U n (m+1) t = t * U (n+1) (m+1) t - ((n:ℝ)+1-m) * U (n+1) m t := by
  have h := congrArg (eval t) (J1' n m)
  simpa only [U, eval_sub, eval_mul, eval_X, eval_C] using h

theorem U_J3 (n m : ℕ) (t : ℝ) :
    (1 - t*t) * U n (m+2) t =
      2*((m:ℝ)+1) * t * U n (m+1) t - ((n:ℝ)-m)*((n:ℝ)+m+1) * U n m t := by
  have h := congrArg (eval t) (J3 n m)
  simpa only [U, eval_sub, eval_mul, eval_X, eval_C, eval_one] using h

theorem U_D (n : ℕ) (t : ℝ) :
    (t*t - 1) * U (n+1) 1 t = ((n:ℝ)+1) * (t * U (n+1) 0 t - U n 0 t) := by
  have h := congrArg (eval t) (polyD n)
  simpa only [U, eval_sub, eval_mul, eval_X, eval_C, eval_one] using h

theorem U_rec (n : ℕ) (t : ℝ) :
    ((n:ℝ)+2) * U (n+2) 0 t = (2*(n:ℝ)+3) * t * U (n+1) 0 t - ((n:ℝ)+1) * U n 0 t := by
  simpa only [U, u_zero] using leg_rec_eval n t

/-! ### Coefficients of the kernel -/

/-- `(l-m)!/(l+m)!`. -/
def cf (l m : ℕ) : ℝ := ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ)

/-- The coefficient of `2 Re(w^m)` (or of `1` when `m = 0`) in the kernel of degree `l`. -/
def kap (a b : ℝ) (l m : ℕ) : ℝ := cf l m * (U l m a * U l m b)

/-- Multiplication by `Re w`, read on coefficient sequences (`R = |w|^2`). -/
def gsh (R : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => R * f 1
  | m+1 => f m / 2 + R * f (m+2) / 2

theorem kap_zero {a b : ℝ} {l m : ℕ} (h : l < m) : kap a b l m = 0 := by
  simp [kap, U_zero h]

theorem cf_of {l m r : ℕ} (h : l = m + r) :
    cf l m = (r.factorial : ℝ) / ((2*m + r).factorial : ℝ) := by
  unfold cf
  rw [show l - m = r by omega, show l + m = 2*m + r by omega]

theorem fac1 (k : ℕ) : ((k+1).factorial : ℝ) = ((k:ℝ)+1) * (k.factorial : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring

theorem fac2 (k : ℕ) : ((k+2).factorial : ℝ) = ((k:ℝ)+2) * ((k:ℝ)+1) * (k.factorial : ℝ) := by
  rw [show k + 2 = (k+1) + 1 from rfl, fac1, fac1]; push_cast; ring

/-! ### The coefficient recurrences -/

theorem alg_zero (n a b R p p0 q q0 P2a P2b Wa Wb : ℝ) (hn : 0 ≤ n)
    (hR : R = (1 - a*a) * (1 - b*b))
    (hPa : (n+2) * P2a = (2*n+3)*a*p - (n+1)*p0) (hPb : (n+2) * P2b = (2*n+3)*b*q - (n+1)*q0)
    (hWa : (a*a - 1) * Wa = (n+1)*(a*p - p0)) (hWb : (b*b - 1) * Wb = (n+1)*(b*q - q0)) :
    (n+2) * (P2a*P2b) =
      (2*n+3)*(a*b)*(p*q) + (2*n+3)*(R*(1/((n+1)*(n+2)) * (Wa*Wb))) - (n+1)*(p0*q0) := by
  have h1 : n + 1 ≠ 0 := by positivity
  have h2 : n + 2 ≠ 0 := by positivity
  have hRW : R * (Wa*Wb) = (n+1)^2 * ((a*p - p0) * (b*q - q0)) := by
    rw [hR]; linear_combination (b*b-1)*Wb*hWa + (n+1)*(a*p-p0)*hWb
  have e2a : P2a = ((2*n+3)*a*p - (n+1)*p0)/(n+2) := by
    field_simp; linear_combination hPa
  have e2b : P2b = ((2*n+3)*b*q - (n+1)*q0)/(n+2) := by
    field_simp; linear_combination hPb
  have hsw : R*(1/((n+1)*(n+2)) * (Wa*Wb)) = 1/((n+1)*(n+2)) * (R*(Wa*Wb)) := by ring
  rw [hsw, hRW, e2a, e2b]
  field_simp
  ring

theorem alg_generic (m r a b R p pm q qm F G A2 B2 A0 B0 Wa Wb : ℝ)
    (hm : 0 ≤ m) (hr : 0 ≤ r) (hF : F ≠ 0) (hG : G ≠ 0)
    (hR : R = (1 - a*a) * (1 - b*b))
    (h2a : A2 = a*p + (2*m+r+3)*pm) (h2b : B2 = b*q + (2*m+r+3)*qm)
    (h0a : A0 = a*p - (r+2)*pm) (h0b : B0 = b*q - (r+2)*qm)
    (hWa : (1 - a*a) * Wa = 2*(m+1)*a*p - (r+2)*(2*m+r+3)*pm)
    (hWb : (1 - b*b) * Wb = 2*(m+1)*b*q - (r+2)*(2*m+r+3)*qm) :
    (m+r+3) * ((r+2)*(r+1)*F/((2*m+r+4)*(2*m+r+3)*G) * (A2*B2)) =
      (2*m+2*r+5)*(a*b)*((r+1)*F/((2*m+r+3)*G) * (p*q)) +
      (2*m+2*r+5)*(((r+2)*(r+1)*F/G * (pm*qm))/2 +
        R*(F/((2*m+r+4)*(2*m+r+3)*G) * (Wa*Wb))/2) -
      (m+r+2)*(F/G*(A0*B0)) := by
  have h3 : 2*m+r+3 ≠ 0 := by positivity
  have h4 : 2*m+r+4 ≠ 0 := by positivity
  have hRW : R * (Wa*Wb) = (2*(m+1)*a*p - (r+2)*(2*m+r+3)*pm) *
      (2*(m+1)*b*q - (r+2)*(2*m+r+3)*qm) := by
    rw [hR]
    linear_combination ((1-b*b)*Wb) * hWa + (2*(m+1)*a*p - (r+2)*(2*m+r+3)*pm) * hWb
  have hsw : R*(F/((2*m+r+4)*(2*m+r+3)*G) * (Wa*Wb)) =
      F/((2*m+r+4)*(2*m+r+3)*G) * (R*(Wa*Wb)) := by ring
  rw [hsw, hRW, h2a, h2b, h0a, h0b]
  field_simp
  ring

theorem kap_step_zero (a b R : ℝ) (hR : R = (1 - a*a) * (1 - b*b)) (n : ℕ) :
    ((n:ℝ)+2) * kap a b (n+2) 0 =
      (2*(n:ℝ)+3) * (a*b) * kap a b (n+1) 0 + (2*(n:ℝ)+3) * gsh R (kap a b (n+1)) 0 -
        ((n:ℝ)+1) * kap a b n 0 := by
  have c0 : ∀ l : ℕ, cf l 0 = 1 := by
    intro l
    rw [cf_of (r := l) (by ring), show 2*0 + l = l by ring]
    have : (l.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have c1 : cf (n+1) 1 = 1 / (((n:ℝ)+1)*((n:ℝ)+2)) := by
    rw [cf_of (r := n) (by ring), show 2*1 + n = n + 2 by ring, fac2]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  simp only [kap, gsh, c0, c1, one_mul]
  have key := alg_zero (n:ℝ) a b R (U (n+1) 0 a) (U n 0 a) (U (n+1) 0 b) (U n 0 b)
    (U (n+2) 0 a) (U (n+2) 0 b) (U (n+1) 1 a) (U (n+1) 1 b) (by positivity) hR
    (U_rec n a) (U_rec n b) (U_D n a) (U_D n b)
  linear_combination key

theorem kap_step_generic (a b R : ℝ) (hR : R = (1 - a*a) * (1 - b*b)) (m r : ℕ) :
    (((m+r+1 : ℕ):ℝ)+2) * kap a b (m+r+1+2) (m+1) =
      (2*((m+r+1 : ℕ):ℝ)+3) * (a*b) * kap a b (m+r+1+1) (m+1) +
        (2*((m+r+1 : ℕ):ℝ)+3) * gsh R (kap a b (m+r+1+1)) (m+1) -
        (((m+r+1 : ℕ):ℝ)+1) * kap a b (m+r+1) (m+1) := by
  have F0 : (r.factorial : ℝ) ≠ 0 := by positivity
  have G0 : ((2*m+r+2).factorial : ℝ) ≠ 0 := by positivity
  have e1 : cf (m+r+1+2) (m+1) = ((r:ℝ)+2)*((r:ℝ)+1)*r.factorial /
      ((2*(m:ℝ)+r+4)*(2*(m:ℝ)+r+3)*(2*m+r+2).factorial) := by
    rw [cf_of (r := r+2) (by ring), show 2*(m+1)+(r+2) = (2*m+r+2)+2 by ring, fac2, fac2]
    push_cast; ring
  have e2 : cf (m+r+1+1) (m+1) = ((r:ℝ)+1)*r.factorial /
      ((2*(m:ℝ)+r+3)*(2*m+r+2).factorial) := by
    rw [cf_of (r := r+1) (by ring), show 2*(m+1)+(r+1) = (2*m+r+2)+1 by ring, fac1, fac1]
    push_cast; ring
  have e3 : cf (m+r+1+1) m = ((r:ℝ)+2)*((r:ℝ)+1)*r.factorial / (2*m+r+2).factorial := by
    rw [cf_of (r := r+2) (by ring), show 2*m+(r+2) = 2*m+r+2 by ring, fac2]
  have e4 : cf (m+r+1+1) (m+2) = (r.factorial:ℝ) /
      ((2*(m:ℝ)+r+4)*(2*(m:ℝ)+r+3)*(2*m+r+2).factorial) := by
    rw [cf_of (r := r) (by ring), show 2*(m+2)+r = (2*m+r+2)+2 by ring, fac2]
    push_cast; ring
  have e5 : cf (m+r+1) (m+1) = (r.factorial:ℝ) / (2*m+r+2).factorial := by
    rw [cf_of (r := r) (by ring), show 2*(m+1)+r = 2*m+r+2 by ring]
  simp only [kap, gsh, e1, e2, e3, e4, e5]
  have j2a : U (m+r+1+2) (m+1) a = a * U (m+r+1+1) (m+1) a + (2*(m:ℝ)+r+3) * U (m+r+1+1) m a := by
    have h : U (m+r+1+2) (m+1) a = a * U (m+r+1+1) (m+1) a +
        (((m+r+1+1 : ℕ):ℝ)+m+1) * U (m+r+1+1) m a := U_J1 (m+r+1+1) m a
    rw [h]; push_cast; ring
  have j2b : U (m+r+1+2) (m+1) b = b * U (m+r+1+1) (m+1) b + (2*(m:ℝ)+r+3) * U (m+r+1+1) m b := by
    have h : U (m+r+1+2) (m+1) b = b * U (m+r+1+1) (m+1) b +
        (((m+r+1+1 : ℕ):ℝ)+m+1) * U (m+r+1+1) m b := U_J1 (m+r+1+1) m b
    rw [h]; push_cast; ring
  have j0a : U (m+r+1) (m+1) a = a * U (m+r+1+1) (m+1) a - ((r:ℝ)+2) * U (m+r+1+1) m a := by
    rw [U_J1' (m+r+1) m a]; push_cast; ring
  have j0b : U (m+r+1) (m+1) b = b * U (m+r+1+1) (m+1) b - ((r:ℝ)+2) * U (m+r+1+1) m b := by
    rw [U_J1' (m+r+1) m b]; push_cast; ring
  have j3a : (1 - a*a) * U (m+r+1+1) (m+2) a = 2*((m:ℝ)+1)*a*U (m+r+1+1) (m+1) a -
      ((r:ℝ)+2)*(2*(m:ℝ)+r+3) * U (m+r+1+1) m a := by
    rw [U_J3 (m+r+1+1) m a]; push_cast; ring
  have j3b : (1 - b*b) * U (m+r+1+1) (m+2) b = 2*((m:ℝ)+1)*b*U (m+r+1+1) (m+1) b -
      ((r:ℝ)+2)*(2*(m:ℝ)+r+3) * U (m+r+1+1) m b := by
    rw [U_J3 (m+r+1+1) m b]; push_cast; ring
  have key := alg_generic (m:ℝ) (r:ℝ) a b R (U (m+r+1+1) (m+1) a) (U (m+r+1+1) m a)
    (U (m+r+1+1) (m+1) b) (U (m+r+1+1) m b) (r.factorial) ((2*m+r+2).factorial)
    (U (m+r+1+2) (m+1) a) (U (m+r+1+2) (m+1) b) (U (m+r+1) (m+1) a) (U (m+r+1) (m+1) b)
    (U (m+r+1+1) (m+2) a) (U (m+r+1+1) (m+2) b) (by positivity) (by positivity) F0 G0 hR
    j2a j2b j0a j0b j3a j3b
  push_cast
  linear_combination key

theorem kap_step_top (a b R : ℝ) (n : ℕ) :
    ((n:ℝ)+2) * kap a b (n+2) (n+1) =
      (2*(n:ℝ)+3) * (a*b) * kap a b (n+1) (n+1) + (2*(n:ℝ)+3) * gsh R (kap a b (n+1)) (n+1) -
        ((n:ℝ)+1) * kap a b n (n+1) := by
  simp only [gsh]
  rw [kap_zero (show n < n+1 by omega), kap_zero (show n+1 < n+2 by omega)]
  have H0 : ((2*n+1).factorial : ℝ) ≠ 0 := by positivity
  have e1 : cf (n+2) (n+1) = 1 / ((2*(n:ℝ)+3)*(2*(n:ℝ)+2)*(2*n+1).factorial) := by
    rw [cf_of (r := 1) (by ring), show 2*(n+1)+1 = (2*n+1)+2 by ring, fac2]
    push_cast; ring
  have e2 : cf (n+1) (n+1) = 1 / ((2*(n:ℝ)+2)*(2*n+1).factorial) := by
    rw [cf_of (r := 0) (by ring), show 2*(n+1)+0 = (2*n+1)+1 by ring, fac1]
    push_cast; ring
  have e3 : cf (n+1) n = 1 / ((2*n+1).factorial : ℝ) := by
    rw [cf_of (r := 1) (by ring)]
    simp
  simp only [kap, e1, e2, e3]
  have hJ3 : ∀ t, U (n+1) n t = t * U (n+1) (n+1) t := by
    intro t
    have h : (1 - t*t) * U (n+1) (n+2) t = 2*((n:ℝ)+1)*t*U (n+1) (n+1) t -
        (((n+1:ℕ):ℝ)-n)*(((n+1:ℕ):ℝ)+n+1)*U (n+1) n t := U_J3 (n+1) n t
    rw [U_zero (show n+1 < n+2 by omega)] at h
    push_cast at h
    have h2 : (2*(n:ℝ)+2) ≠ 0 := by positivity
    apply mul_left_cancel₀ h2
    linear_combination h
  have hJ1 : ∀ t, U (n+2) (n+1) t = t * U (n+1) (n+1) t + (2*(n:ℝ)+2) * U (n+1) n t := by
    intro t
    have h : U (n+2) (n+1) t = t * U (n+1) (n+1) t + (((n+1:ℕ):ℝ)+n+1) * U (n+1) n t :=
      U_J1 (n+1) n t
    rw [h]; push_cast; ring
  rw [hJ1 a, hJ1 b, hJ3 a, hJ3 b]
  field_simp
  ring

theorem kap_step_top2 (a b R : ℝ) (n : ℕ) :
    ((n:ℝ)+2) * kap a b (n+2) (n+2) =
      (2*(n:ℝ)+3) * (a*b) * kap a b (n+1) (n+2) + (2*(n:ℝ)+3) * gsh R (kap a b (n+1)) (n+2) -
        ((n:ℝ)+1) * kap a b n (n+2) := by
  simp only [gsh]
  rw [kap_zero (show n < n+2 by omega), kap_zero (show n+1 < n+2 by omega),
    kap_zero (show n+1 < n+1+2 by omega)]
  have H0 : ((2*n+2).factorial : ℝ) ≠ 0 := by positivity
  have e1 : cf (n+2) (n+2) = 1 / ((2*(n:ℝ)+4)*(2*(n:ℝ)+3)*(2*n+2).factorial) := by
    rw [cf_of (r := 0) (by ring), show 2*(n+2)+0 = (2*n+2)+2 by ring, fac2]
    push_cast; ring
  have e2 : cf (n+1) (n+1) = 1 / ((2*n+2).factorial : ℝ) := by
    rw [cf_of (r := 0) (by ring), show 2*(n+1)+0 = 2*n+2 by ring]
    simp
  simp only [kap, e1, e2]
  have hJ1 : ∀ t, U (n+2) (n+2) t = (2*(n:ℝ)+3) * U (n+1) (n+1) t := by
    intro t
    have h : U (n+2) (n+2) t = t * U (n+1) (n+2) t +
        (((n+1:ℕ):ℝ)+((n+1:ℕ):ℝ)+1) * U (n+1) (n+1) t := U_J1 (n+1) (n+1) t
    rw [h, U_zero (show n+1 < n+2 by omega)]; push_cast; ring
  rw [hJ1 a, hJ1 b]
  field_simp
  ring

theorem kap_step_high (a b R : ℝ) (n m : ℕ) (h : n + 2 < m + 1) :
    ((n:ℝ)+2) * kap a b (n+2) (m+1) =
      (2*(n:ℝ)+3) * (a*b) * kap a b (n+1) (m+1) + (2*(n:ℝ)+3) * gsh R (kap a b (n+1)) (m+1) -
        ((n:ℝ)+1) * kap a b n (m+1) := by
  simp only [gsh]
  rw [kap_zero (show n+2 < m+1 by omega), kap_zero (show n+1 < m+1 by omega),
    kap_zero (show n+1 < m by omega), kap_zero (show n+1 < m+2 by omega),
    kap_zero (show n < m+1 by omega)]
  ring

/-- The kernel coefficients satisfy the three-term recurrence of `vLegendre`. -/
theorem kap_step (a b R : ℝ) (hR : R = (1 - a*a) * (1 - b*b)) (n m : ℕ) :
    ((n:ℝ)+2) * kap a b (n+2) m =
      (2*(n:ℝ)+3) * (a*b) * kap a b (n+1) m + (2*(n:ℝ)+3) * gsh R (kap a b (n+1)) m -
        ((n:ℝ)+1) * kap a b n m := by
  rcases m with _ | m
  · exact kap_step_zero a b R hR n
  · rcases lt_trichotomy m n with h | rfl | h
    · obtain ⟨r, rfl⟩ : ∃ r, n = m + r + 1 := ⟨n - m - 1, by omega⟩
      exact kap_step_generic a b R hR m r
    · exact kap_step_top a b R m
    · rcases Nat.lt_or_ge m (n+2) with h' | h'
      · obtain rfl : m = n + 1 := by omega
        exact kap_step_top2 a b R n
      · exact kap_step_high a b R n m (by omega)

end Sphere.Work.M123
