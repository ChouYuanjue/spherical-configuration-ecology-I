import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.Pow

/- The polynomial factorization adapts accepted M407, rofmulc18k,
   commit c7cef88, CC BY-NC 4.0. The bounds are specialized to M437. -/

noncomputable section
open scoped BigOperators
open Sphere.Tasks

namespace Sphere.Proofs.M437Hermite

def Pz (k : ℕ) (A B z : ℝ) : ℝ :=
  let δ := B - A
  let cz := (B^k - A^k - δ * (k:ℝ) * A^(k-1)) / δ^2
  let ez := (k:ℝ) * (B^(k-1) - A^(k-1)) / δ^2 - 2 * cz / δ
  A^k + (k:ℝ) * A^(k-1) * (z - A) + (z - A)^2 * (cz + ez * (z - B))

def lz (k : ℕ) (A B : ℝ) : ℝ :=
  ((k:ℝ) * (A^(k-1) + B^(k-1)) * (B - A) - 2 * (B^k - A^k)) / (B - A)^3

lemma Rz_succ (k : ℕ) (A B z : ℝ) (hk : 1 ≤ k) (hAB : A ≠ B) :
    z^(k+1) - Pz (k+1) A B z =
      z * (z^k - Pz k A B z) + lz k A B * ((z-A)^2 * (z-B)^2) := by
  cases k with
  | zero => omega
  | succ n =>
    unfold Pz lz
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hδ : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
    field_simp [hδ]
    ring



lemma deriv_powF (s : ℝ) (k : ℕ) (x : ℝ) :
    deriv (fun y : ℝ => (s * (1 + y)) ^ k) x = s * (k : ℝ) * (s * (1 + x)) ^ (k - 1) := by
  have hlin : HasDerivAt (fun y : ℝ => s * (1 + y)) s x := by
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    simpa using h1.const_mul s
  have hp := hlin.pow k
  convert hp.deriv using 1
  ring

lemma cubicAt_eq_Pz (k : ℕ) (s a b t : ℝ) (hs : s ≠ 0) (hab : a < b) :
    cubicAt (fun x : ℝ => (s * (1 + x)) ^ k) a b t =
      Pz k (s*(1+a)) (s*(1+b)) (s*(1+t)) := by
  unfold cubicAt Pz
  rw [deriv_powF s k a, deriv_powF s k b]
  have hd : b - a ≠ 0 := by linarith
  have hδ : s*(1+b) - s*(1+a) ≠ 0 := by
    have : s*(1+b) - s*(1+a) = s*(b-a) := by ring
    rw [this]; exact mul_ne_zero hs (by linarith)
  field_simp [hd, hδ]
  ring



def Hpoly (k : ℕ) (A B z : ℝ) : ℝ :=
  z^(k-4) + ∑ j ∈ Finset.Ico 4 k, lz j A B * z^(k-1-j)

lemma Hpoly_succ (k : ℕ) (A B z : ℝ) (hk : 4 ≤ k) :
    Hpoly (k+1) A B z = z * Hpoly k A B z + lz k A B := by
  unfold Hpoly
  have h1 : k + 1 - 4 = (k - 4) + 1 := by omega
  have h2 : k + 1 - 1 = k := by omega
  rw [h1, h2, pow_succ]
  have hsum : ∑ j ∈ Finset.Ico 4 (k+1), lz j A B * z ^ (k - j) =
      (∑ j ∈ Finset.Ico 4 k, lz j A B * z ^ (k - j)) + lz k A B := by
    rw [Finset.sum_Ico_succ_top (by omega)]
    simp
  rw [hsum]
  have hsum2 : ∑ j ∈ Finset.Ico 4 k, lz j A B * z ^ (k - j) =
      z * ∑ j ∈ Finset.Ico 4 k, lz j A B * z ^ (k - 1 - j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjk : k - j = (k - 1 - j) + 1 := by omega
    rw [hjk, pow_succ]
    ring
  rw [hsum2]
  ring

lemma Rz_base4 (A B z : ℝ) (hAB : A ≠ B) :
    z^4 - Pz 4 A B z = (z-A)^2 * (z-B)^2 := by
  unfold Pz
  have hδ : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
  norm_num
  field_simp [hδ]
  ring

lemma Rz_factor (k : ℕ) (A B z : ℝ) (hk : 4 ≤ k) (hAB : A ≠ B) :
    z^k - Pz k A B z = (z-A)^2 * (z-B)^2 * Hpoly k A B z := by
  induction k, hk using Nat.le_induction with
  | base => simpa [Hpoly] using Rz_base4 A B z hAB
  | succ k hk ih =>
    have hk1 : 1 ≤ k := by omega
    rw [Rz_succ k A B z hk1 hAB, ih, Hpoly_succ k A B z hk]
    ring


private def a : ℝ := -39/50
private def b : ℝ := 13/50

private lemma lz_fixed (j : ℕ) (hj : 4 ≤ j) (hj' : j < 19) :
    0 ≤ lz j ((3/4)*(1+a)) ((3/4)*(1+b)) := by
  interval_cases j <;> norm_num [lz, a, b]

private lemma Hpoly_pos_mono (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 19)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ Hpoly k ((3/4)*(1+a)) ((3/4)*(1+b)) x ∧
    Hpoly k ((3/4)*(1+a)) ((3/4)*(1+b)) x ≤ Hpoly k ((3/4)*(1+a)) ((3/4)*(1+b)) y := by
  unfold Hpoly
  constructor
  · refine add_nonneg (pow_nonneg hx _) (Finset.sum_nonneg (fun j hj => ?_))
    have hjl := (Finset.mem_Ico.mp hj).2
    exact mul_nonneg (lz_fixed j (Finset.mem_Ico.mp hj).1 (by omega)) (pow_nonneg hx _)
  · refine add_le_add (pow_le_pow_left₀ hx hxy _) (Finset.sum_le_sum (fun j hj => ?_))
    have hjl := (Finset.mem_Ico.mp hj).2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _)
      (lz_fixed j (Finset.mem_Ico.mp hj).1 (by omega))

def remM (k : ℕ) (t : ℝ) := remPower k (3/4) (-39/50) (13/50) t

private lemma R_factor (k : ℕ) (hk : 4 ≤ k) (t : ℝ) :
    remM k t = ((3/4*(1+t)-3/4*(1+a))^2 * (3/4*(1+t)-3/4*(1+b))^2) *
      Hpoly k (3/4*(1+a)) (3/4*(1+b)) (3/4*(1+t)) := by
  change remPower k (3/4) a b t = _
  simp only [remPower]
  rw [cubicAt_eq_Pz k (3/4) a b t (by norm_num) (by norm_num [a,b])]
  exact Rz_factor k (3/4*(1+a)) (3/4*(1+b)) (3/4*(1+t)) hk (by norm_num [a,b])

lemma R_nonneg (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 19) (t : ℝ) (ht : -1 ≤ t) :
    0 ≤ remM k t := by
  rw [R_factor k hk t]
  have hh : 0 ≤ (3/4:ℝ)*(1+t) := by linarith
  exact mul_nonneg (by positivity) (Hpoly_pos_mono k hk hk' _ _ hh le_rfl).1

lemma R_at_right (k : ℕ) (hk : 4 ≤ k) : remM k (13/50) = 0 := by
  rw [R_factor k hk (13/50)]
  simp [b]

lemma R_right_mono (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 19)
    {x y : ℝ} (hx : 13/50 ≤ x) (hxy : x ≤ y) : remM k x ≤ remM k y := by
  rw [R_factor k hk x, R_factor k hk y]
  have C : (3/4:ℝ)*(1+x) ≤ (3/4)*(1+y) := by linarith
  have n : 0 ≤ (3/4:ℝ)*(1+x) := by linarith
  have A : 0 ≤ (3/4:ℝ)*(1+x)-3/4*(1+a) := by rw [a]; linarith
  have B : 0 ≤ (3/4:ℝ)*(1+x)-3/4*(1+b) := by rw [b]; linarith
  have hA := pow_le_pow_left₀ A (sub_le_sub_right C (3/4*(1+a))) 2
  have hB := pow_le_pow_left₀ B (sub_le_sub_right C (3/4*(1+b))) 2
  have h := Hpoly_pos_mono k hk hk' _ _ n C
  exact mul_le_mul (mul_le_mul hA hB (by positivity) (by positivity))
    h.2 h.1 (by positivity)

lemma R_edge_bound (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 19)
    (z t : ℝ) (ht : -1 ≤ t) (hzt : z ≤ t) : remM k (max (13/50) z) ≤ remM k t := by
  by_cases htb : (13:ℝ)/50 ≤ t
  · exact R_right_mono k hk hk' (le_max_left _ _) (max_le htb hzt)
  · rw [max_eq_left (hzt.trans (lt_of_not_ge htb).le), R_at_right k hk]
    exact R_nonneg k hk hk' t ht

private def G (k : ℕ) (t : ℝ) := (3/4)*(k:ℝ)*((3/4)*(1+t))^(k-1)
private def C (k : ℕ) := ((3/4*(1+b))^k-(3/4*(1+a))^k-(b-a)*G k a)/(b-a)^2
private def D (k : ℕ) := (G k b-G k a-2*(b-a)*C k)/(b-a)^2

def c0 (k : ℕ) := (3/4*(1+a))^k - a*G k a + a^2*(C k-b*D k)
def c1 (k : ℕ) := G k a - 2*a*(C k-b*D k) + a^2*D k
def c2 (k : ℕ) := C k-(b+2*a)*D k
def c3 (k : ℕ) := D k

lemma coeff_nonneg (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 19) :
    0 ≤ c1 k ∧ 0 ≤ c2 k ∧ 0 ≤ c3 k := by
  interval_cases k <;> norm_num [c1,c2,c3,G,C,D,a,b]

lemma split_power (k : ℕ) (t : ℝ) :
    (3/4*(1+t))^k = remM k t + (c0 k + c1 k*t + c2 k*t^2 + c3 k*t^3) := by
  change (3/4*(1+t))^k = remPower k (3/4) a b t + _
  simp only [remPower, cubicAt, deriv_powF, c0,c1,c2,c3,G,C,D]
  ring

end Sphere.Proofs.M437Hermite
