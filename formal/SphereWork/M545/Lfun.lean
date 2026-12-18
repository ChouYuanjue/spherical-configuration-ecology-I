import SphereWork.M545.Arc

/-!
# M545：拉格朗日函数沿弧的一、二阶导数

对八条弧 `γ_i(s)`，`L(s) = ∑_{i<j} f(⟪γ_i, γ_j⟫) + β ∑_k ⟪γ_k, γ_{k+2}⟫` 的一阶导数 `L₁`
与二阶导数 `L₂` 由内积 `T` 及其导数给出。`f'`、`f''`、`f'''` 在 `t ≤ 1` 上有界，
故 `|L₂(s) - L₂(0)| ≤ C_L Θ³`（`Θ` 为各角的上界）；由中值定理 `L₁(1) ≥ L₁(0) + L₂(0) - C_L Θ³`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

section fdd
variable {k : ℕ} (w lam : Fin k → ℝ)

def fdd (t : ℝ) : ℝ := ∑ j, w j * lam j ^ 2 * Real.exp (lam j * t)
def fddd (t : ℝ) : ℝ := ∑ j, w j * lam j ^ 3 * Real.exp (lam j * t)
def F2 : ℝ := ∑ j, w j * lam j ^ 2 * Real.exp (lam j)
def F3 : ℝ := ∑ j, w j * lam j ^ 3 * Real.exp (lam j)

theorem hasDerivAt_exp_lin (a t : ℝ) :
    HasDerivAt (fun t => Real.exp (a * t)) (a * Real.exp (a * t)) t := by
  have h := ((hasDerivAt_id t).const_mul a).exp
  simpa [mul_comm] using h

theorem hasDerivAt_fd (t : ℝ) : HasDerivAt (fd w lam) (fdd w lam t) t := by
  unfold fd fdd
  have h := HasDerivAt.fun_sum (u := univ) fun j _ =>
    (hasDerivAt_exp_lin (lam j) t).const_mul (w j * lam j)
  convert h using 1
  refine sum_congr rfl fun j _ => ?_
  ring

theorem hasDerivAt_fdd (t : ℝ) : HasDerivAt (fdd w lam) (fddd w lam t) t := by
  unfold fdd fddd
  have h := HasDerivAt.fun_sum (u := univ) fun j _ =>
    (hasDerivAt_exp_lin (lam j) t).const_mul (w j * lam j ^ 2)
  convert h using 1
  refine sum_congr rfl fun j _ => ?_
  ring

theorem exp_le_of_le {a t : ℝ} (ha : 0 < a) (ht : t ≤ 1) : Real.exp (a * t) ≤ Real.exp a :=
  Real.exp_le_exp.mpr (by nlinarith)

/-- `t ≤ 1` 上的 Lipschitz 界。 -/
theorem lip_of_deriv {g g' : ℝ → ℝ} {C : ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
    (hb : ∀ t, t ≤ 1 → |g' t| ≤ C) {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    |g x - g y| ≤ C * |x - y| := by
  rcases le_total y x with h | h
  · have := abs_sub_le_of_deriv h hd (fun t ht => hb t (ht.2.trans hx))
    rwa [abs_of_nonneg (sub_nonneg.mpr h)]
  · have := abs_sub_le_of_deriv h hd (fun t ht => hb t (ht.2.trans hy))
    rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact this

variable (hpos : ∀ j, 0 < w j ∧ 0 < lam j)
include hpos

theorem fdd_bound {t : ℝ} (ht : t ≤ 1) : 0 ≤ fdd w lam t ∧ fdd w lam t ≤ F2 w lam := by
  unfold fdd F2
  refine ⟨sum_nonneg fun j _ => ?_, sum_le_sum fun j _ => ?_⟩
  · have h := hpos j
    exact mul_nonneg (mul_nonneg h.1.le (sq_nonneg _)) (Real.exp_pos _).le
  · have h := hpos j
    exact mul_le_mul_of_nonneg_left (exp_le_of_le h.2 ht)
      (mul_nonneg h.1.le (sq_nonneg _))

theorem fddd_bound {t : ℝ} (ht : t ≤ 1) : 0 ≤ fddd w lam t ∧ fddd w lam t ≤ F3 w lam := by
  unfold fddd F3
  refine ⟨sum_nonneg fun j _ => ?_, sum_le_sum fun j _ => ?_⟩
  · have h := hpos j
    exact mul_nonneg (mul_nonneg h.1.le (pow_nonneg h.2.le 3)) (Real.exp_pos _).le
  · have h := hpos j
    exact mul_le_mul_of_nonneg_left (exp_le_of_le h.2 ht)
      (mul_nonneg h.1.le (pow_nonneg h.2.le 3))

end fdd

section L
variable {k : ℕ} (w lam : Fin k → ℝ) (β : ℝ) (m n : Points 8) (θ : Fin 8 → ℝ)

def Tt (i j : Fin 8) (s : ℝ) : ℝ := PT (m i) (n i) (m j) (n j) (θ i) (θ j) s
def Tt1 (i j : Fin 8) (s : ℝ) : ℝ := PT1 (m i) (n i) (m j) (n j) (θ i) (θ j) s
def Tt2 (i j : Fin 8) (s : ℝ) : ℝ := PT2 (m i) (n i) (m j) (n j) (θ i) (θ j) s

def L1 (s : ℝ) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j), fd w lam (Tt m n θ i j s) * Tt1 m n θ i j s +
    β * ∑ k, Tt1 m n θ k (k + 2) s

def L2 (s : ℝ) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j), (fdd w lam (Tt m n θ i j s) * Tt1 m n θ i j s ^ 2 +
    fd w lam (Tt m n θ i j s) * Tt2 m n θ i j s) + β * ∑ k, Tt2 m n θ k (k + 2) s

theorem hasDerivAt_L1 (s : ℝ) : HasDerivAt (L1 w lam β m n θ) (L2 w lam β m n θ s) s := by
  have hT : ∀ i j, HasDerivAt (Tt m n θ i j) (Tt1 m n θ i j s) s := fun i j =>
    hasDerivAt_PT _ _ _ _ _ _ s
  have hT1 : ∀ i j, HasDerivAt (Tt1 m n θ i j) (Tt2 m n θ i j s) s := fun i j =>
    hasDerivAt_PT1 _ _ _ _ _ _ s
  have hfd : ∀ i j, HasDerivAt (fun s => fd w lam (Tt m n θ i j s))
      (fdd w lam (Tt m n θ i j s) * Tt1 m n θ i j s) s := fun i j =>
    (hasDerivAt_fd w lam _).comp s (hT i j)
  have hterm : ∀ i j, HasDerivAt (fun s => fd w lam (Tt m n θ i j s) * Tt1 m n θ i j s)
      (fdd w lam (Tt m n θ i j s) * Tt1 m n θ i j s ^ 2 +
        fd w lam (Tt m n θ i j s) * Tt2 m n θ i j s) s := by
    intro i j
    have := (hfd i j).mul (hT1 i j)
    convert this using 1
    ring
  have h1 := HasDerivAt.fun_sum (u := univ) fun i _ => HasDerivAt.fun_sum
    (u := univ.filter (fun j => i < j)) fun j _ => hterm i j
  have h2 := (HasDerivAt.fun_sum (u := univ) fun k _ => hT1 k (k + 2)).const_mul β
  exact h1.add h2

end L

section Lb
variable {k : ℕ} {w lam : Fin k → ℝ} (hpos : ∀ j, 0 < w j ∧ 0 < lam j) {β : ℝ} (hβ : 0 ≤ β)
  {m n : Points 8} {θ : Fin 8 → ℝ} {Θ : ℝ}
  (hm : ∀ i, ‖m i‖ = 1) (hn : ∀ i, ‖n i‖ ≤ 1) (ho : ∀ i, ⟪m i, n i⟫ = 0)
  (hθ : ∀ i, |θ i| ≤ Θ)
include hpos hβ hm hn ho hθ

/-- 二阶导数沿弧的变化。 -/
theorem L2_sub (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |L2 w lam β m n θ s - L2 w lam β m n θ 0| ≤
      (28 * (8 * F3 w lam + 24 * F2 w lam + 8 * Fm w lam) + 64 * β) * Θ ^ 3 := by
  have hΘ : 0 ≤ Θ := (abs_nonneg _).trans (hθ 0)
  -- 单条边的界
  have hT : ∀ i j, |Tt m n θ i j s - Tt m n θ i j 0| ≤ 2 * Θ := by
    intro i j
    have := abs_sub_le_of_deriv hs0 (fun x => hasDerivAt_PT (m i) (n i) (m j) (n j) (θ i)
      (θ j) x) (fun x _ => PT1_bound (hm i) (hn i) (ho i) (hm j) (hn j) (ho j) (hθ i) (hθ j) x)
    unfold Tt; nlinarith
  have hT1 : ∀ i j, |Tt1 m n θ i j s - Tt1 m n θ i j 0| ≤ 4 * Θ ^ 2 := by
    intro i j
    have := abs_sub_le_of_deriv hs0 (fun x => hasDerivAt_PT1 (m i) (n i) (m j) (n j) (θ i)
      (θ j) x) (fun x _ => PT2_bound (hm i) (hn i) (ho i) (hm j) (hn j) (ho j) (hθ i) (hθ j) x)
    unfold Tt1; nlinarith [sq_nonneg Θ]
  have hT2 : ∀ i j, |Tt2 m n θ i j s - Tt2 m n θ i j 0| ≤ 8 * Θ ^ 3 := by
    intro i j
    have := abs_sub_le_of_deriv hs0 (fun x => hasDerivAt_PT2 (m i) (n i) (m j) (n j) (θ i)
      (θ j) x) (fun x _ => PT3_bound (hm i) (hn i) (ho i) (hm j) (hn j) (ho j) (hθ i) (hθ j) x)
    unfold Tt2; nlinarith [pow_nonneg hΘ 3]
  have bT : ∀ i j x, |Tt m n θ i j x| ≤ 1 := fun i j x =>
    PT_bound (hm i) (hn i) (ho i) (hm j) (hn j) (ho j) x
  have bT1 : ∀ i j x, |Tt1 m n θ i j x| ≤ 2 * Θ := fun i j x =>
    PT1_bound (hm i) (hn i) (ho i) (hm j) (hn j) (ho j) (hθ i) (hθ j) x
  have bT2 : ∀ i j x, |Tt2 m n θ i j x| ≤ 4 * Θ ^ 2 := fun i j x =>
    PT2_bound (hm i) (hn i) (ho i) (hm j) (hn j) (ho j) (hθ i) (hθ j) x
  have le1 : ∀ i j x, Tt m n θ i j x ≤ 1 := fun i j x => (le_abs_self _).trans (bT i j x)
  have hedge : ∀ i j,
      |(fdd w lam (Tt m n θ i j s) * Tt1 m n θ i j s ^ 2 +
        fd w lam (Tt m n θ i j s) * Tt2 m n θ i j s) -
       (fdd w lam (Tt m n θ i j 0) * Tt1 m n θ i j 0 ^ 2 +
        fd w lam (Tt m n θ i j 0) * Tt2 m n θ i j 0)| ≤
      (8 * F3 w lam + 24 * F2 w lam + 8 * Fm w lam) * Θ ^ 3 := by
    intro i j
    set a := Tt m n θ i j s; set a0 := Tt m n θ i j 0
    set b := Tt1 m n θ i j s; set b0 := Tt1 m n θ i j 0
    set c := Tt2 m n θ i j s; set c0 := Tt2 m n θ i j 0
    have l3 : |fdd w lam a - fdd w lam a0| ≤ F3 w lam * |a - a0| :=
      lip_of_deriv (hasDerivAt_fdd w lam) (fun t ht => by
        rw [abs_of_nonneg (fddd_bound w lam hpos ht).1]; exact (fddd_bound w lam hpos ht).2)
        (le1 i j s) (le1 i j 0)
    have l2 : |fd w lam a - fd w lam a0| ≤ F2 w lam * |a - a0| :=
      lip_of_deriv (hasDerivAt_fd w lam) (fun t ht => by
        rw [abs_of_nonneg (fdd_bound w lam hpos ht).1]; exact (fdd_bound w lam hpos ht).2)
        (le1 i j s) (le1 i j 0)
    have f2a0 := fdd_bound w lam hpos (le1 i j 0)
    have f1a0 := fd_bound w lam hpos (le1 i j 0)
    have hF3 : 0 ≤ F3 w lam := (fddd_bound w lam hpos (le_refl (1 : ℝ))).1.trans
      (fddd_bound w lam hpos (le_refl (1 : ℝ))).2
    have hF2 : 0 ≤ F2 w lam := f2a0.1.trans f2a0.2
    have hFm : 0 ≤ Fm w lam := f1a0.1.trans f1a0.2
    have ha := hT i j; have hb := hT1 i j; have hc := hT2 i j
    have bb := bT1 i j s; have bb0 := bT1 i j 0; have bc := bT2 i j s
    -- 第一项
    have e1 : |fdd w lam a * b ^ 2 - fdd w lam a0 * b0 ^ 2| ≤
        (8 * F3 w lam + 16 * F2 w lam) * Θ ^ 3 := by
      have : fdd w lam a * b ^ 2 - fdd w lam a0 * b0 ^ 2 =
          (fdd w lam a - fdd w lam a0) * b ^ 2 + fdd w lam a0 * ((b - b0) * (b + b0)) := by ring
      rw [this]
      have t1 : |(fdd w lam a - fdd w lam a0) * b ^ 2| ≤ F3 w lam * (2 * Θ) * (4 * Θ ^ 2) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
        have hb2 : b ^ 2 ≤ 4 * Θ ^ 2 := by
          have := sq_abs b ▸ pow_le_pow_left₀ (abs_nonneg b) bb 2; nlinarith
        exact mul_le_mul (l3.trans (mul_le_mul_of_nonneg_left ha hF3)) hb2 (sq_nonneg _)
          (by positivity)
      have t2 : |fdd w lam a0 * ((b - b0) * (b + b0))| ≤ F2 w lam * (4 * Θ ^ 2 * (4 * Θ)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg f2a0.1]
        have hsum : |b + b0| ≤ 4 * Θ := (abs_add_le _ _).trans (by linarith)
        exact mul_le_mul f2a0.2 (mul_le_mul hb hsum (abs_nonneg _) (by positivity))
          (by positivity) hF2
      calc _ ≤ |(fdd w lam a - fdd w lam a0) * b ^ 2| +
            |fdd w lam a0 * ((b - b0) * (b + b0))| := abs_add_le _ _
        _ ≤ F3 w lam * (2 * Θ) * (4 * Θ ^ 2) + F2 w lam * (4 * Θ ^ 2 * (4 * Θ)) :=
            add_le_add t1 t2
        _ = (8 * F3 w lam + 16 * F2 w lam) * Θ ^ 3 := by ring
    -- 第二项
    have e2 : |fd w lam a * c - fd w lam a0 * c0| ≤ (8 * F2 w lam + 8 * Fm w lam) * Θ ^ 3 := by
      have : fd w lam a * c - fd w lam a0 * c0 =
          (fd w lam a - fd w lam a0) * c + fd w lam a0 * (c - c0) := by ring
      rw [this]
      have t1 : |(fd w lam a - fd w lam a0) * c| ≤ F2 w lam * (2 * Θ) * (4 * Θ ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul (l2.trans (mul_le_mul_of_nonneg_left ha hF2)) bc (abs_nonneg _)
          (by positivity)
      have t2 : |fd w lam a0 * (c - c0)| ≤ Fm w lam * (8 * Θ ^ 3) := by
        rw [abs_mul, abs_of_nonneg f1a0.1]
        exact mul_le_mul f1a0.2 hc (abs_nonneg _) hFm
      calc _ ≤ |(fd w lam a - fd w lam a0) * c| + |fd w lam a0 * (c - c0)| := abs_add_le _ _
        _ ≤ F2 w lam * (2 * Θ) * (4 * Θ ^ 2) + Fm w lam * (8 * Θ ^ 3) := add_le_add t1 t2
        _ = (8 * F2 w lam + 8 * Fm w lam) * Θ ^ 3 := by ring
    calc _ = |(fdd w lam a * b ^ 2 - fdd w lam a0 * b0 ^ 2) +
          (fd w lam a * c - fd w lam a0 * c0)| :=
          by ring_nf
      _ ≤ |fdd w lam a * b ^ 2 - fdd w lam a0 * b0 ^ 2| + |fd w lam a * c - fd w lam a0 * c0| :=
          abs_add_le _ _
      _ ≤ (8 * F3 w lam + 16 * F2 w lam) * Θ ^ 3 + (8 * F2 w lam + 8 * Fm w lam) * Θ ^ 3 :=
          add_le_add e1 e2
      _ = (8 * F3 w lam + 24 * F2 w lam + 8 * Fm w lam) * Θ ^ 3 := by ring
  -- 求和
  have hsum1 : |∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      ((fdd w lam (Tt m n θ i j s) * Tt1 m n θ i j s ^ 2 +
        fd w lam (Tt m n θ i j s) * Tt2 m n θ i j s) -
       (fdd w lam (Tt m n θ i j 0) * Tt1 m n θ i j 0 ^ 2 +
        fd w lam (Tt m n θ i j 0) * Tt2 m n θ i j 0))| ≤
      28 * ((8 * F3 w lam + 24 * F2 w lam + 8 * Fm w lam) * Θ ^ 3) := by
    rw [← sum_pairs_const]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hedge i j)
  have hsum2 : |∑ k, (Tt2 m n θ k (k + 2) s - Tt2 m n θ k (k + 2) 0)| ≤ 8 * (8 * Θ ^ 3) := by
    have h8 : ∑ _k : Fin 8, 8 * Θ ^ 3 = 8 * (8 * Θ ^ 3) := by simp
    rw [← h8]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => hT2 k (k + 2))
  have e : L2 w lam β m n θ s - L2 w lam β m n θ 0 =
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        ((fdd w lam (Tt m n θ i j s) * Tt1 m n θ i j s ^ 2 +
          fd w lam (Tt m n θ i j s) * Tt2 m n θ i j s) -
         (fdd w lam (Tt m n θ i j 0) * Tt1 m n θ i j 0 ^ 2 +
          fd w lam (Tt m n θ i j 0) * Tt2 m n θ i j 0)) +
      β * ∑ k, (Tt2 m n θ k (k + 2) s - Tt2 m n θ k (k + 2) 0) := by
    unfold L2
    simp only [sum_sub_distrib]
    ring
  rw [e]
  calc _ ≤ |∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        ((fdd w lam (Tt m n θ i j s) * Tt1 m n θ i j s ^ 2 +
          fd w lam (Tt m n θ i j s) * Tt2 m n θ i j s) -
         (fdd w lam (Tt m n θ i j 0) * Tt1 m n θ i j 0 ^ 2 +
          fd w lam (Tt m n θ i j 0) * Tt2 m n θ i j 0))| +
      |β * ∑ k, (Tt2 m n θ k (k + 2) s - Tt2 m n θ k (k + 2) 0)| := abs_add_le _ _
    _ ≤ 28 * ((8 * F3 w lam + 24 * F2 w lam + 8 * Fm w lam) * Θ ^ 3) + β * (8 * (8 * Θ ^ 3)) := by
        refine add_le_add hsum1 ?_
        rw [abs_mul, abs_of_nonneg hβ]
        exact mul_le_mul_of_nonneg_left hsum2 hβ
    _ = (28 * (8 * F3 w lam + 24 * F2 w lam + 8 * Fm w lam) + 64 * β) * Θ ^ 3 := by ring

/-- 由中值定理。 -/
theorem L1_one_ge :
    L1 w lam β m n θ 0 + L2 w lam β m n θ 0 -
      (28 * (8 * F3 w lam + 24 * F2 w lam + 8 * Fm w lam) + 64 * β) * Θ ^ 3 ≤
      L1 w lam β m n θ 1 := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (L1 w lam β m n θ) (L2 w lam β m n θ)
    (show (0 : ℝ) < 1 by norm_num)
    (fun x _ => (hasDerivAt_L1 w lam β m n θ x).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_L1 w lam β m n θ x)
  have h := L2_sub hpos hβ hm hn ho hθ ξ hξ.1.le hξ.2.le
  rw [sub_zero, div_one] at hslope
  rw [abs_le] at h
  linarith [h.1]

end Lb

end Sphere.Work.M545
