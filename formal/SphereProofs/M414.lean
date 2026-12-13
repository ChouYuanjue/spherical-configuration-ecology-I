import SphereTasks.Part4
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private theorem qbound (hM405 : M405) (p : ℕ) :
    shiftSum qEight p ≤ 8*((4:ℝ)/3)^p + 4*((2:ℝ)/3)^p + 8*((8:ℝ)/7)^p + 8*((2:ℝ)/9)^p := by
  have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlo : (7:ℝ)/5 < Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 < (3:ℝ)/2 := by nlinarith
  have hinv1 : (2:ℝ)/3 ≤ 1/Real.sqrt 2 := by rw [le_div_iff₀ hp]; nlinarith
  have hinv2 : 1/Real.sqrt 2 ≤ (5:ℝ)/7 := by rw [div_le_iff₀ hp]; nlinarith
  have h405 := (hM405.2.2.2.2 (1/3) (by norm_num) (by norm_num)).2.1 (fun x => (1+x)^p)
  unfold qEight shiftSum
  rw [h405]
  unfold squareEnergy
  have hid1 : 1 + (-((1:ℝ)/3) + (1 - 1/3) / Real.sqrt 2) = (2/3)*(1+1/Real.sqrt 2) := by ring
  have hid2 : 1 + (-((1:ℝ)/3) - (1 - 1/3) / Real.sqrt 2) = (2/3)*(1-1/Real.sqrt 2) := by ring
  have hinv3 : 1/Real.sqrt 2 ≤ 1 := (div_le_one hp).2 (by linarith)
  have hinv0 : 0 ≤ 1/Real.sqrt 2 := by positivity
  have h1 : (1 + (-((1:ℝ)/3) + (1 - 1/3) / Real.sqrt 2)) ≤ 8/7 := by rw [hid1]; linarith
  have h2 : (1 + (-((1:ℝ)/3) - (1 - 1/3) / Real.sqrt 2)) ≤ 2/9 := by rw [hid2]; linarith
  have hn1 : 0 ≤ 1 + (-((1:ℝ)/3) + (1 - 1/3) / Real.sqrt 2) := by rw [hid1]; positivity
  have hn2 : 0 ≤ 1 + (-((1:ℝ)/3) - (1 - 1/3) / Real.sqrt 2) := by rw [hid2]; positivity
  have hh1 := pow_le_pow_left₀ hn1 h1 p
  have hh2 := pow_le_pow_left₀ hn2 h2 p
  norm_num only at *
  nlinarith

private theorem cap_power (q b : ℝ) (n : ℕ) (hq : 0 ≤ q) (hqb : q ≤ b) :
    q^(17+n) ≤ q^17*b^n := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqb n) (pow_nonneg hq _)

private theorem numerical_bound (k : Fin 3) (n : ℕ) :
    8*((4:ℝ)/3)^(17+n) + 4*((2:ℝ)/3)^(17+n) + 8*((8:ℝ)/7)^(17+n) + 8*((2:ℝ)/9)^(17+n) <
      ((k.val+1:ℕ):ℝ) * (1+frontLimit k)^(17+n) := by
  have hb : (4:ℝ)/3 ≤ 1+frontLimit k := by fin_cases k <;> norm_num [frontLimit]
  have hbpos : 0 < 1+frontLimit k := by linarith
  have hnum : 8*((4:ℝ)/3)^17 + 4*((2:ℝ)/3)^17 + 8*((8:ℝ)/7)^17 + 8*((2:ℝ)/9)^17 < ((k.val+1:ℕ):ℝ)*(1+frontLimit k)^17 := by
    fin_cases k <;> norm_num [frontLimit]
  have h1 := cap_power (4/3) (1+frontLimit k) n (by norm_num) hb
  have h2 := cap_power (2/3) (1+frontLimit k) n (by norm_num) (by linarith)
  have h3 := cap_power (8/7) (1+frontLimit k) n (by norm_num) (by linarith)
  have h4 := cap_power (2/9) (1+frontLimit k) n (by norm_num) (by linarith)
  have hm := mul_lt_mul_of_pos_right hnum (pow_pos hbpos n)
  rw [show (1+frontLimit k)^(17+n) = (1+frontLimit k)^17*(1+frontLimit k)^n by rw [pow_add]]
  nlinarith

private theorem edge_nonneg (X : Points 8) (hX : Configuration X) (e : Fin 8 × Fin 8) :
    0 ≤ 1 + dGram X e.1 e.2 := by
  have h := abs_real_inner_le_norm (X e.1) (X e.2)
  rw [hX.2 e.1, hX.2 e.2, one_mul] at h
  have hh := neg_abs_le ⟪X e.1, X e.2⟫
  dsimp [dGram]
  linarith

private theorem group_lower (X : Points 8) (hX : Configuration X) (A : Finset (Fin 8 × Fin 8))
    (m : ℕ) (hm : 0 < m) (hcard : A.card = m) (t : ℝ) (ht : 0 ≤ 1+t)
    (hsum : (m:ℝ)*t ≤ ∑ e ∈ A, dGram X e.1 e.2) (p : ℕ) :
    (m:ℝ)*(1+t)^p ≤ ∑ e ∈ A, (1+dGram X e.1 e.2)^p := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  have hweights : (∑ _e ∈ A, (1:ℝ)/(m:ℝ)) = 1 := by
    simp [hcard, hmpos.ne']
  have hj := (convexOn_pow p : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x^p)).map_sum_le
    (t := A) (w := fun _ => (1:ℝ)/m) (p := fun e => 1+dGram X e.1 e.2)
    (by intro i hi; positivity) hweights (by intro e he; exact edge_nonneg X hX e)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hsum' : (m:ℝ)*(1+t) ≤ ∑ e ∈ A, (1+dGram X e.1 e.2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    nlinarith
  have havg : 1+t ≤ (1/(m:ℝ)) * ∑ e ∈ A, (1+dGram X e.1 e.2) := by
    rw [div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ hmpos).2 (by nlinarith [hsum'])
  have hpow := pow_le_pow_left₀ ht havg p
  have hh := mul_le_mul_of_nonneg_left (le_trans hpow hj) hmpos.le
  have hcancel : (m:ℝ) * (1 / (m:ℝ)) = 1 := by field_simp
  rw [← mul_assoc, hcancel, one_mul] at hh
  exact hh

private theorem group_le_energy (X : Points 8) (hX : Configuration X) (A : Finset (Fin 8 × Fin 8))
    (hA : ∀ e ∈ A, e.1 < e.2) (p : ℕ) :
    (∑ e ∈ A, (1+dGram X e.1 e.2)^p) ≤ shiftSum X p := by
  classical
  let edges : Finset (Fin 8 × Fin 8) := (Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun e => e.1 < e.2)
  have hsub : A ⊆ edges := by
    intro e he
    exact Finset.mem_filter.mpr ⟨by simp [edges], hA e he⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => pow_nonneg (edge_nonneg X hX e) p)
  have heq : (∑ e ∈ edges, (1+dGram X e.1 e.2)^p) = shiftSum X p := by
    unfold edges
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp [shiftSum, Energy, dot, dGram, Finset.sum_filter]
  exact hle.trans_eq heq

set_option maxHeartbeats 2000000 in
theorem verifiedM414 (hM405 : M405) : M414 := by
  intro X hX k hmiss p hp
  have hm : 0 < k.val+1 := by omega
  have ht : 0 ≤ 1+frontLimit k := by fin_cases k <;> norm_num [frontLimit]
  unfold missesFront meanBelow at hmiss
  push_neg at hmiss
  obtain ⟨A, hcard, hA, hsum⟩ := hmiss
  have hgroup := group_lower X hX A (k.val+1) hm hcard (frontLimit k) ht hsum p
  have henergy := group_le_energy X hX A hA p
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hp
  rw [hn] at hgroup henergy ⊢
  exact lt_of_lt_of_le ((qbound hM405 _).trans_lt (numerical_bound k n)) (le_trans hgroup henergy)
end Sphere.Proofs
