import SphereWork.M123.Legendre

/-!
# M123, part 2: the addition formula and the sum of squares

For real `a, b` and complex `w` with `|w|^2 = (1-a^2)(1-b^2)`,
`vLegendre l (a*b + Re w) = kap a b l 0 + ∑_{1 ≤ m ≤ l} kap a b l m * 2 Re(w^m)`
(`addition`). It is proved by induction on `l` from `kap_step`.

Taking `a = x₂`, `b = y₂` and `w = (x₀ + i x₁)(y₀ - i y₁)` for unit vectors `x, y` gives the
two-point identity for the `2l+1` real spherical harmonics `Z l`
(`√(2l+1) u_{l,0}(x₂)` and `√(2(2l+1)(l-m)!/(l+m)!) u_{l,m}(x₂) Re/Im (x₀ + i x₁)^m`).
Summing it over all pairs of a point set gives the energy identity.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Polynomial

namespace Sphere.Work.M123
open Sphere Sphere.Tasks

/-! ### Summation over the Fourier index -/

/-- `1` for `m = 0`, and `2 Re (w^m)` for `m ≥ 1`. -/
def Et (w : ℂ) : ℕ → ℝ
  | 0 => 1
  | m+1 => 2 * (w^(m+1)).re

/-- `∑_{m ≤ N} f m * Et w m`, the kernel with coefficient sequence `f`. -/
def Sig (w : ℂ) (N : ℕ) (f : ℕ → ℝ) : ℝ := ∑ m ∈ Finset.range (N+1), f m * Et w m

theorem sig_eq (w : ℂ) (N : ℕ) (f : ℕ → ℝ) :
    Sig w N f = f 0 + ∑ m ∈ Finset.range N, f (m+1) * (2 * (w^(m+1)).re) := by
  rw [Sig, Finset.sum_range_succ']
  simp only [Et, mul_one]
  ring

theorem re_rel (w : ℂ) (m : ℕ) :
    w.re * (2 * (w^(m+1)).re) = (w^(m+2)).re + Complex.normSq w * (w^m).re := by
  have h1 : ((2 * w.re : ℝ) : ℂ) = w + (starRingEnd ℂ) w := by
    rw [Complex.add_conj]
  have h2 : ((Complex.normSq w : ℝ) : ℂ) = w * (starRingEnd ℂ) w := (Complex.mul_conj w).symm
  have h : ((2 * w.re : ℝ) : ℂ) * w^(m+1) = w^(m+2) + ((Complex.normSq w : ℝ) : ℂ) * w^m := by
    rw [h1, h2]; ring
  have h' := congrArg Complex.re h
  rw [Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul] at h'
  linear_combination h'

/-- Multiplication by `Re w` acts on coefficient sequences as `gsh`. -/
theorem shift (w : ℂ) (R : ℝ) (hR : Complex.normSq w = R) (N : ℕ) (f : ℕ → ℝ)
    (hf1 : f (N+1) = 0) (hf2 : f (N+2) = 0) :
    w.re * Sig w N f = Sig w (N+1) (gsh R f) := by
  have A1 : ∑ m ∈ Finset.range (N+1), f m * (w^(m+1)).re =
      f 0 * w.re + ∑ m ∈ Finset.range N, f (m+1) * (w^(m+2)).re := by
    rw [Finset.sum_range_succ']
    simp only [zero_add, pow_one]
    ring
  have A2 : ∑ m ∈ Finset.range (N+1), f (m+2) * (w^(m+1)).re =
      ∑ m ∈ Finset.range N, f (m+2) * (w^(m+1)).re := by
    rw [Finset.sum_range_succ, hf2, zero_mul, add_zero]
  have A3 : ∑ m ∈ Finset.range N, f (m+1) * (w^m).re =
      f 1 + ∑ m ∈ Finset.range N, f (m+2) * (w^(m+1)).re := by
    have h1 : ∑ m ∈ Finset.range (N+1), f (m+1) * (w^m).re =
        ∑ m ∈ Finset.range N, f (m+1) * (w^m).re := by
      rw [Finset.sum_range_succ, hf1, zero_mul, add_zero]
    rw [← h1, Finset.sum_range_succ']
    simp only [zero_add, pow_zero, Complex.one_re, mul_one]
    ring
  have L : w.re * Sig w N f = w.re * f 0 + ∑ m ∈ Finset.range N, f (m+1) * (w^(m+2)).re +
      R * ∑ m ∈ Finset.range N, f (m+1) * (w^m).re := by
    rw [sig_eq, mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have := re_rel w m
    rw [hR] at this
    linear_combination f (m+1) * this
  have Rr : Sig w (N+1) (gsh R f) = R * f 1 +
      ∑ m ∈ Finset.range (N+1), f m * (w^(m+1)).re +
      R * ∑ m ∈ Finset.range (N+1), f (m+2) * (w^(m+1)).re := by
    rw [sig_eq, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    simp only [gsh]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [L, Rr, A1, A2, A3]
  ring

theorem sig_ext (w : ℂ) (N : ℕ) (f : ℕ → ℝ) (h : f (N+1) = 0) : Sig w (N+1) f = Sig w N f := by
  rw [Sig, Finset.sum_range_succ, h, zero_mul, add_zero, Sig]

theorem sig_lin (w : ℂ) (N : ℕ) (f g k : ℕ → ℝ) (α β γ : ℝ) :
    Sig w N (fun m => α * f m + β * g m - γ * k m) =
      α * Sig w N f + β * Sig w N g - γ * Sig w N k := by
  simp only [Sig, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem sig_smul (w : ℂ) (N : ℕ) (f : ℕ → ℝ) (α : ℝ) :
    α * Sig w N f = Sig w N (fun m => α * f m) := by
  simp only [Sig, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-! ### The scalar addition formula -/

theorem U00 (t : ℝ) : U 0 0 t = 1 := by simp [U, u, leg]
theorem U10 (t : ℝ) : U 1 0 t = t := by simp [U, u, leg]
theorem U11 (t : ℝ) : U 1 1 t = 1 := by simp [U, u, leg]

theorem addition_pair (a b : ℝ) (w : ℂ) (hw : Complex.normSq w = (1 - a*a) * (1 - b*b)) :
    ∀ l : ℕ, vLegendre l (a*b + w.re) = Sig w l (kap a b l) ∧
      vLegendre (l+1) (a*b + w.re) = Sig w (l+1) (kap a b (l+1))
  | 0 => by
      constructor
      · simp [Sig, Et, kap, cf, U00, vLegendre]
      · rw [Sig, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Et, kap]
        have c10 : cf 1 0 = 1 := by simp [cf]
        have c11 : cf 1 1 = 1/2 := by
          rw [cf]; norm_num [Nat.factorial]
        rw [c10, c11]
        simp [vLegendre, U10, U11]
  | n+1 => by
      obtain ⟨h0, h1⟩ := addition_pair a b w hw n
      refine ⟨h1, ?_⟩
      set R := (1 - a*a) * (1 - b*b) with hR
      set x := a*b + w.re with hx
      have hn : (n:ℝ) + 2 ≠ 0 := by positivity
      -- vLegendre (n+2) x by its recurrence
      have hv : ((n:ℝ)+2) * vLegendre (n+2) x =
          (2*(n:ℝ)+3) * x * vLegendre (n+1) x - ((n:ℝ)+1) * vLegendre n x := by
        simp only [vLegendre]
        field_simp
      -- shift and extend the lower levels
      have hs : w.re * Sig w (n+1) (kap a b (n+1)) = Sig w (n+2) (gsh R (kap a b (n+1))) :=
        shift w R hw (n+1) _ (kap_zero (by omega)) (kap_zero (by omega))
      have e1 : Sig w (n+2) (kap a b (n+1)) = Sig w (n+1) (kap a b (n+1)) :=
        sig_ext w (n+1) _ (kap_zero (by omega))
      have e0 : Sig w (n+2) (kap a b n) = Sig w n (kap a b n) := by
        rw [sig_ext w (n+1) _ (kap_zero (by omega)), sig_ext w n _ (kap_zero (by omega))]
      have key : ((n:ℝ)+2) * Sig w (n+2) (kap a b (n+2)) =
          (2*(n:ℝ)+3) * (a*b) * Sig w (n+2) (kap a b (n+1)) +
            (2*(n:ℝ)+3) * Sig w (n+2) (gsh R (kap a b (n+1))) -
            ((n:ℝ)+1) * Sig w (n+2) (kap a b n) := by
        rw [sig_smul, ← sig_lin]
        congr 1
        funext m
        exact kap_step a b R hR n m
      rw [e1, e0, ← hs, ← h0, ← h1] at key
      apply mul_left_cancel₀ hn
      rw [show n + 1 + 1 = n + 2 from rfl, hv, key, hx]
      ring

/-- The addition formula for `vLegendre`. -/
theorem addition (a b : ℝ) (w : ℂ) (hw : Complex.normSq w = (1 - a*a) * (1 - b*b)) (l : ℕ) :
    vLegendre l (a*b + w.re) = Sig w l (kap a b l) :=
  (addition_pair a b w hw l).1

/-! ### Real spherical harmonics and the two-point identity -/

theorem inner3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem unit3 {x : E} (hx : ‖x‖ = 1) : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by
  rw [← inner3, real_inner_self_eq_norm_sq, hx, one_pow]

/-- The first two coordinates as a complex number. -/
def xi (x : E) : ℂ := ⟨x 0, x 1⟩

theorem re_conj_pow (x y : E) (k : ℕ) :
    ((xi x)^k).re * ((xi y)^k).re + ((xi x)^k).im * ((xi y)^k).im =
      ((xi x * (starRingEnd ℂ) (xi y))^k).re := by
  rw [mul_pow, ← map_pow, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem cf_nonneg (l m : ℕ) : 0 ≤ cf l m := by
  unfold cf; positivity

/-- Real spherical harmonics of degree `l`, indexed by `Option (Fin l × Bool)`. -/
def Z (l : ℕ) : Option (Fin l × Bool) → E → ℝ
  | none, x => Real.sqrt (2*(l:ℝ)+1) * U l 0 (x 2)
  | some (k, true), x =>
      Real.sqrt (2*(2*(l:ℝ)+1) * cf l (k.1+1)) * U l (k.1+1) (x 2) * ((xi x)^(k.1+1)).re
  | some (k, false), x =>
      Real.sqrt (2*(2*(l:ℝ)+1) * cf l (k.1+1)) * U l (k.1+1) (x 2) * ((xi x)^(k.1+1)).im

/-- The two-point identity for the real spherical harmonics `Z l`. -/
theorem Z_sum (l : ℕ) (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∑ i, Z l i x * Z l i y = (2*(l:ℝ)+1) * vLegendre l ⟪x, y⟫ := by
  set w := xi x * (starRingEnd ℂ) (xi y) with hw
  have hnorm : Complex.normSq w = (1 - x 2 * x 2) * (1 - y 2 * y 2) := by
    rw [hw, Complex.normSq_mul, Complex.normSq_conj]
    simp only [xi, Complex.normSq_mk]
    have h1 := unit3 hx
    have h2 := unit3 hy
    rw [show (1 - x 2 * x 2) = x 0 * x 0 + x 1 * x 1 by linarith,
      show (1 - y 2 * y 2) = y 0 * y 0 + y 1 * y 1 by linarith]
  have hre : w.re = x 0 * y 0 + x 1 * y 1 := by
    rw [hw, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    simp only [xi]
    ring
  have hin : ⟪x, y⟫ = x 2 * y 2 + w.re := by
    rw [inner3, hre]; ring
  rw [hin, addition (x 2) (y 2) w hnorm l, sig_eq]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Z]
  have s0 : Real.sqrt (2*(l:ℝ)+1) * Real.sqrt (2*(l:ℝ)+1) = 2*(l:ℝ)+1 :=
    Real.mul_self_sqrt (by positivity)
  have c0 : cf l 0 = 1 := by
    rw [cf_of (r := l) (by ring), show 2*0 + l = l by ring]
    have : (l.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hk : ∀ k : ℕ,
      Real.sqrt (2*(2*(l:ℝ)+1) * cf l (k+1)) * U l (k+1) (x 2) * ((xi x)^(k+1)).re *
          (Real.sqrt (2*(2*(l:ℝ)+1) * cf l (k+1)) * U l (k+1) (y 2) * ((xi y)^(k+1)).re) +
        Real.sqrt (2*(2*(l:ℝ)+1) * cf l (k+1)) * U l (k+1) (x 2) * ((xi x)^(k+1)).im *
          (Real.sqrt (2*(2*(l:ℝ)+1) * cf l (k+1)) * U l (k+1) (y 2) * ((xi y)^(k+1)).im) =
      (2*(l:ℝ)+1) * (kap (x 2) (y 2) l (k+1) * (2 * (w^(k+1)).re)) := by
    intro k
    have hs := Real.mul_self_sqrt (show 0 ≤ 2*(2*(l:ℝ)+1) * cf l (k+1) by
      have := cf_nonneg l (k+1); positivity)
    have hc := re_conj_pow x y (k+1)
    rw [← hw] at hc
    rw [kap, ← hc]
    linear_combination (U l (k+1) (x 2) * U l (k+1) (y 2) *
      (((xi x)^(k+1)).re * ((xi y)^(k+1)).re + ((xi x)^(k+1)).im * ((xi y)^(k+1)).im)) * hs
  rw [Finset.sum_congr rfl (fun k _ => hk k.1),
    Fin.sum_univ_eq_sum_range
      (fun k => (2*(l:ℝ)+1) * (kap (x 2) (y 2) l (k+1) * (2 * (w^(k+1)).re))) l,
    ← Finset.mul_sum, kap, c0]
  linear_combination (U l 0 (x 2) * U l 0 (y 2)) * s0

/-! ### Summing over a point set -/

theorem vLegendre_one : ∀ l : ℕ, vLegendre l 1 = 1
  | 0 => by simp [vLegendre]
  | 1 => by simp [vLegendre]
  | j+2 => by
      rw [vLegendre, vLegendre_one (j+1), vLegendre_one j]
      have : (j:ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring

theorem pair_sum {n : ℕ} (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g i j = g j i) :
    ∑ i, ∑ j, g i j =
      ∑ i, g i i + 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j := by
  have split : ∀ i j, g i j = (if i < j then g i j else 0) + (if i = j then g i j else 0) +
      (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp
    · simp [h, h.ne', not_lt.mpr h.le]
  have hlow : ∑ i, ∑ j, (if j < i then g i j else 0) = ∑ i, ∑ j, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hg]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => split i j]
  simp only [Finset.sum_add_distrib, hlow, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_filter]
  ring

/-- Any family with the two-point identity gives the sum of squares for every point set. -/
theorem energy_identity (l : ℕ) (Y : Fin (2*l+1) → E → ℝ)
    (hY : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∑ j, Y j x * Y j y = (2*(l:ℝ)+1) * vLegendre l ⟪x,y⟫)
    (n : ℕ) (X : Points n) (hX : UnitPoints X) :
    n + 2 * Energy (dot (vLegendre l)) X = (∑ j, (∑ i, Y j (X i))^2) / (2*(l:ℝ)+1) := by
  have hl : (2*(l:ℝ)+1) ≠ 0 := by positivity
  have hsq : ∑ j, (∑ i, Y j (X i))^2 =
      (2*(l:ℝ)+1) * ∑ i, ∑ i', vLegendre l ⟪X i, X i'⟫ := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    exact hY (X i) (X i') (hX i) (hX i')
  have hpair := pair_sum (fun i i' : Fin n => vLegendre l ⟪X i, X i'⟫)
    (fun i i' => by simp only [real_inner_comm])
  have hdiag : ∑ i : Fin n, vLegendre l ⟪X i, X i⟫ = n := by
    have : ∀ i : Fin n, vLegendre l ⟪X i, X i⟫ = 1 := fun i => by
      rw [real_inner_self_eq_norm_sq, hX i, one_pow, vLegendre_one]
    rw [Finset.sum_congr rfl fun i _ => this i]
    simp
  have hE : Energy (dot (vLegendre l)) X =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), vLegendre l ⟪X i, X j⟫ := rfl
  rw [hsq, hE]
  field_simp
  linarith [hpair, hdiag]

/-- The family `Z l`, reindexed by `Fin (2l+1)`. -/
theorem harmonic_basis (l : ℕ) : ∃ Y : Fin (2*l+1) → E → ℝ,
    ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∑ j, Y j x * Y j y = (2*(l:ℝ)+1) * vLegendre l ⟪x,y⟫ := by
  have hcard : Fintype.card (Option (Fin l × Bool)) = 2*l+1 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun j => Z l (e.symm j), fun x y hx hy => ?_⟩
  rw [← Z_sum l x y hx hy]
  exact Equiv.sum_comp e.symm (fun i => Z l i x * Z l i y)

end Sphere.Work.M123
