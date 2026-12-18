import SphereWork.M613.Coeff

noncomputable section
namespace Sphere.Proofs.M613Work
open scoped BigOperators Topology

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, ContDiffAt ℝ 4 (f i) 0) (n : ℕ) (hn : n ≤ 4) :
    coeff (fun t => ∑ i ∈ s, f i t) n = ∑ i ∈ s, coeff (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff]
  | insert a s ha ih =>
    have hₐ := h a (Finset.mem_insert_self a s)
    have hs : ∀ j ∈ s, ContDiffAt ℝ 4 (f j) 0 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert ha]
    rw [coeff_add hₐ (ContDiffAt.sum hs) n hn, ih hs]

/-- Evaluating only the five coefficients needed to take the fourth jet. -/
def evaluate4 (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 5, a i*r^i

theorem evaluate4_smooth (a : ℕ → ℝ) : ContDiffAt ℝ 4 (evaluate4 a) 0 :=
  ContDiffAt.sum (fun i _ => by fun_prop)

theorem evaluate4_coeff (a : ℕ → ℝ) (n : ℕ) (hn : n ≤ 4) :
    coeff (evaluate4 a) n = a n := by
  unfold evaluate4
  have hp (i : ℕ) : ContDiffAt ℝ 4 (fun r : ℝ => r^i) 0 := by fun_prop
  rw [coeff_sum _ (fun i r => a i*r^i) (fun i _ => (contDiffAt_const).mul (hp i)) n hn]
  rw [Finset.sum_eq_single n]
  · rw [coeff_const_mul _ (hp n) n hn, coeff_pow, if_pos rfl,mul_one]
  · intro i _ hi
    rw [coeff_const_mul _ (hp i) n hn, coeff_pow, if_neg (Ne.symm hi),mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

/-- A finite scalar jet is determined by its convolution with any denominator
whose zeroth coefficient is nonzero. -/
theorem quotientUnique (d v a b : ℕ → ℝ) (hd : d 0 ≠ 0)
    (ha : ∀ n ≤ 4, (∑ i ∈ Finset.range (n+1), d i*a (n-i)) = v n)
    (hb : ∀ n ≤ 4, (∑ i ∈ Finset.range (n+1), d i*b (n-i)) = v n)
    (n : ℕ) (hn : n ≤ 4) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hA := ha n hn
    have hB := hb n hn
    rw [Finset.sum_range_succ'] at hA hB
    have hr : (∑ i ∈ Finset.range n, d (i+1)*a (n-(i+1))) =
        ∑ i ∈ Finset.range n, d (i+1)*b (n-(i+1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hlt : n-(i+1) < n := by have := Finset.mem_range.mp hi; omega
      rw [ih _ hlt (by omega)]
    simp only [Nat.sub_zero] at hA hB
    rw [hr] at hA
    have he : d 0 * a n = d 0 * b n := by linarith
    exact mul_left_cancel₀ hd he

end Sphere.Proofs.M613Work
