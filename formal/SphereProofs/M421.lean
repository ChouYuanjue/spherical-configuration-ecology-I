import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part4
import Mathlib.Analysis.Matrix.Spectrum

noncomputable section
set_option maxHeartbeats 400000
namespace Sphere.Proofs
open Sphere.Tasks
open Sphere
open scoped RealInnerProductSpace BigOperators

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private def splitHead3 (k : ℕ) : (Fin (k + 1) → Fin 3) ≃ Fin 3 × (Fin k → Fin 3) where
  toFun f := (f 0, fun j => f j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext (Fin.cases rfl (fun _ => rfl))
  right_inv _ := Prod.ext rfl (funext (fun _ => rfl))

private lemma sum_prod_mul_eq_inner_pow (x y : E) :
    ∀ k : ℕ, ∑ a : Fin k → Fin 3, ∏ j : Fin k, (x (a j) * y (a j)) = ⟪x, y⟫ ^ k
  | 0 => by simp
  | k + 1 => by
      have hsplit :
          ∑ a : Fin (k + 1) → Fin 3, ∏ j : Fin (k + 1), (x (a j) * y (a j)) =
          ∑ p : Fin 3 × (Fin k → Fin 3),
            (x p.1 * y p.1) * ∏ j : Fin k, (x (p.2 j) * y (p.2 j)) := by
        refine Fintype.sum_equiv (splitHead3 k) _ _ fun f => ?_
        simpa [splitHead3] using Fin.prod_univ_succ (fun j : Fin (k + 1) => x (f j) * y (f j))
      rw [hsplit, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_prod_mul_eq_inner_pow x y k, ← inner_eq_sum_fin3 x y, pow_succ']

private lemma tensorSq_eq_cubeNorm (X : Points 8) :
    tensorSq X 3 = cubeNorm X := by
  unfold tensorSq cubeNorm dGram
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hprod :
      ∑ a : Fin 3 → Fin 3, (∏ j : Fin 3, X i (a j)) * (∏ j : Fin 3, X l (a j)) =
      ∑ a : Fin 3 → Fin 3, ∏ j : Fin 3, (X i (a j) * X l (a j)) :=
    Finset.sum_congr rfl fun a _ => (Finset.prod_mul_distrib).symm
  rw [hprod, sum_prod_mul_eq_inner_pow (X i) (X l) 3]

private def fin3Equiv : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 where
  toFun f := (f 0, f 1, f 2)
  invFun p := fun i => if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
  left_inv f := by
    funext i
    fin_cases i <;> simp
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    simp

private def T3 (X : Points 8) (a b c : Fin 3) : ℝ :=
  ∑ i : Fin 8, X i a * X i b * X i c

private lemma cubeNorm_eq_T3 (X : Points 8) :
    cubeNorm X = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (T3 X a b c)^2 := by
  rw [← tensorSq_eq_cubeNorm]
  unfold tensorSq
  refine (Fintype.sum_equiv fin3Equiv
    (fun f : Fin 3 → Fin 3 => (∑ i : Fin 8, ∏ j : Fin 3, X i (f j)) ^ 2)
    (fun p : Fin 3 × Fin 3 × Fin 3 =>
      (∑ i : Fin 8, X i p.1 * X i p.2.1 * X i p.2.2) ^ 2) ?_).trans ?_
  · intro f
    simp [fin3Equiv, Fin.prod_univ_three]
  · simp only [Fintype.sum_prod_type]
    rfl

private lemma sum_all_pairs_eq {n : ℕ} (g : Fin n → Fin n → ℝ) (hsym : ∀ i j, g i j = g j i) :
    ∑ i : Fin n, ∑ j : Fin n, g i j =
      (∑ i : Fin n, g i i) + 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j := by
  have hrow (i : Fin n) :
      ∑ j : Fin n, g i j =
        g i i + (∑ j ∈ Finset.univ.filter (fun j => i < j), g i j) +
        (∑ j ∈ Finset.univ.filter (fun j => j < i), g i j) := by
    simp only [Finset.sum_filter]
    rw [add_assoc, ← Finset.sum_add_distrib]
    have hdiag : g i i = ∑ j : Fin n, if j = i then g i j else 0 := by simp
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [hlt.ne, hlt.not_gt, hlt]
    · simp
    · simp [hgt.ne', hgt, hgt.not_gt]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hswap :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j < i), g i j =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [hsym i j]
  rw [hswap]
  ring

private lemma two_moment3 (X : Points 8) (hU : UnitPoints X) :
    2 * moment X 3 = tensorSq X 3 - 8 := by
  have htensor : tensorSq X 3 = ∑ i : Fin 8, ∑ l : Fin 8, ⟪X i, X l⟫ ^ 3 := by
    rw [tensorSq_eq_cubeNorm]
    rfl
  have hsplit := sum_all_pairs_eq (fun i j : Fin 8 => ⟪X i, X j⟫ ^ 3)
    (fun i j => by rw [real_inner_comm])
  have hdiag : ∑ i : Fin 8, ⟪X i, X i⟫ ^ 3 = 8 := by
    have h1 (i : Fin 8) : ⟪X i, X i⟫ ^ 3 = 1 := by
      rw [real_inner_self_eq_norm_sq, hU i]
      norm_num
    calc ∑ i : Fin 8, ⟪X i, X i⟫ ^ 3 = ∑ _i : Fin 8, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ => h1 i
      _ = 8 := by simp
  have hmom : moment X 3 = ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
      ⟪X i, X j⟫ ^ 3 := by
    unfold moment Energy dot
    rfl
  linarith [htensor, hsplit, hdiag, hmom]

private lemma moment3_eq (X : Points 8) (hU : UnitPoints X) :
    moment X 3 = (traceFree3Sq X + 3 * ‖∑ i : Fin 8, X i‖ ^ 2 / 5 - 8) / 2 := by
  have h := two_moment3 X hU
  rw [tensorSq_eq_cubeNorm] at h
  unfold traceFree3Sq
  have hrhs : (cubeNorm X - 3 * ‖∑ i : Fin 8, X i‖ ^ 2 / 5 + 3 * ‖∑ i : Fin 8, X i‖ ^ 2 / 5 - 8) / 2
      = (cubeNorm X - 8) / 2 := by ring
  rw [hrhs]
  linarith

private lemma shiftSum4_eq (X : Points 8) (hM122 : M122) (hU : UnitPoints X) :
    shiftSum X 4 = 36 + (16/5 : ℝ) * ‖∑ i : Fin 8, X i‖ ^ 2 +
      2 * traceFree3Sq X + 3 * frameError X + moment X 4 := by
  have h122 := hM122 8 X hU
  have hm3 := moment3_eq X hU
  -- pointwise expansion
  have hpoint : ∀ i j : Fin 8,
      (1 + ⟪X i, X j⟫) ^ 4 =
        1 + 4 * ⟪X i, X j⟫ + 6 * (⟪X i, X j⟫ ^ 2) + 4 * (⟪X i, X j⟫ ^ 3) + (⟪X i, X j⟫ ^ 4) := by
    intro i j; ring
  have hsum : shiftSum X 4 =
      ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
        (1 + 4 * ⟪X i, X j⟫ + 6 * (⟪X i, X j⟫ ^ 2) + 4 * (⟪X i, X j⟫ ^ 3) + (⟪X i, X j⟫ ^ 4)) := by
    unfold shiftSum Energy dot
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact hpoint i j
  rw [hsum]
  have h1nat : (∑ i : Fin 8, ((Finset.univ.filter (fun j : Fin 8 => i < j)).card)) = 28 := by
    decide
  have h1 : (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (1:ℝ)) = 28 := by
    have hc : ∀ i : Fin 8, (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (1:ℝ)) =
        ((Finset.univ.filter (fun j : Fin 8 => i < j)).card : ℝ) := by
      intro i; simp
    simp_rw [hc]
    exact_mod_cast h1nat
  have hm1 : moment X 1 = ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), ⟪X i, X j⟫ := by
    unfold moment Energy dot; simp
  have hm2 : moment X 2 = ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), ⟪X i, X j⟫ ^ 2 := by
    unfold moment Energy dot; simp
  have hm3 : moment X 3 = ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), ⟪X i, X j⟫ ^ 3 := by
    unfold moment Energy dot; simp
  have hm4 : moment X 4 = ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), ⟪X i, X j⟫ ^ 4 := by
    unfold moment Energy dot; simp
  simp only [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  rw [h1, ← hm1, ← hm2, ← hm3, ← hm4]
  -- goal: 28 + 4*M1 + 6*M2 + 4*M3 + M4 = 36 + ...
  rw [hm3] at hm3
  -- use local moment3_eq with sum expression? moment3_eq gives moment X 3 = ...
  have h3 := moment3_eq X hU
  have h1m : 2 * moment X 1 = ‖∑ i : Fin 8, X i‖ ^ 2 - 8 := h122.1
  have h2m : moment X 2 = (8:ℝ)^2/6 - 8/2 + frameError X / 2 := h122.2
  nlinarith [h1m, h2m, h3, hm1]
private lemma sqrt2_gt : (14142/10000 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt2_lt : Real.sqrt 2 < (14143/10000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma sqrt6_gt : (2449/1000 : ℝ) < Real.sqrt 6 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt6_lt : Real.sqrt 6 < (2450/1000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma b_bounds :
    (706/1000 : ℝ) < Real.sqrt 96 * (1/3 - sqMin) ∧
    Real.sqrt 96 * (1/3 - sqMin) < 707/1000 := by
  have h2lo := sqrt2_gt
  have h2hi := sqrt2_lt
  have hden_pos : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  have hsqMin_gt : (5000/19143 : ℝ) < sqMin := by
    unfold sqMin
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hsqMin_lt : sqMin < (2500/9571 : ℝ) := by
    unfold sqMin
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have hq_gt : (2071/28713 : ℝ) < 1/3 - sqMin := by linarith
  have hq_lt : 1/3 - sqMin < (1381/19143 : ℝ) := by linarith
  have hq_lo_pos : (0 : ℝ) < 2071/28713 := by norm_num
  have hq_pos : 0 < 1/3 - sqMin := lt_trans hq_lo_pos hq_gt
  have hsq_lo : (2071/28713 : ℝ)^2 < (1/3 - sqMin)^2 := by
    have h := mul_pos (sub_pos.mpr hq_gt) (add_pos hq_pos (by norm_num : (0:ℝ) < 2071/28713))
    nlinarith [h]
  have hsq_hi : (1/3 - sqMin)^2 < (1381/19143 : ℝ)^2 := by
    have hq_hi_pos : (0 : ℝ) < 1381/19143 := by norm_num
    have h := mul_pos (sub_pos.mpr hq_lt) (add_pos hq_hi_pos hq_pos)
    nlinarith [h]
  have h96 : 0 ≤ (96 : ℝ) := by norm_num
  have hb2_lo : (706/1000 : ℝ)^2 < (Real.sqrt 96 * (1/3 - sqMin))^2 := by
    rw [mul_pow, Real.sq_sqrt h96]
    have h1 : (706/1000 : ℝ)^2 < 96 * (2071/28713 : ℝ)^2 := by norm_num
    nlinarith
  have hb2_hi : (Real.sqrt 96 * (1/3 - sqMin))^2 < (707/1000 : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt h96]
    have h1 : 96 * (1381/19143 : ℝ)^2 < (707/1000 : ℝ)^2 := by norm_num
    nlinarith
  have hb_nonneg : 0 ≤ Real.sqrt 96 * (1/3 - sqMin) := by positivity
  constructor
  · have := (sq_lt_sq).mp hb2_lo
    rw [abs_of_nonneg hb_nonneg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 706/1000)] at this
    exact this
  · have := (sq_lt_sq).mp hb2_hi
    rw [abs_of_nonneg hb_nonneg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 707/1000)] at this
    exact this

private lemma c_bounds :
    (0 : ℝ) < 4/(7*Real.sqrt 6) ∧
    (233/1000 : ℝ) < 4/(7*Real.sqrt 6) ∧
    4/(7*Real.sqrt 6) < 234/1000 := by
  have h6lo := sqrt6_gt
  have h6hi := sqrt6_lt
  have h6pos : 0 < Real.sqrt 6 := by linarith
  have hden : 0 < 7 * Real.sqrt 6 := by positivity
  have hcpos : 0 < 4/(7*Real.sqrt 6) := by positivity
  have hclt : 4/(7*Real.sqrt 6) < 234/1000 := by
    rw [div_lt_iff₀ hden]
    nlinarith
  have hcgt : (233/1000 : ℝ) < 4/(7*Real.sqrt 6) := by
    rw [lt_div_iff₀ hden]
    nlinarith
  exact ⟨hcpos, hcgt, hclt⟩

private lemma frameA_le_16_15 {g : ℝ} (hg0 : 0 ≤ g) :
    frameA g ≤ 16/15 := by
  have hc := c_bounds.1
  have hcg : 0 ≤ (4/(7*Real.sqrt 6))*g := mul_nonneg (le_of_lt hc) hg0
  have hg2 : 0 ≤ g^2 := sq_nonneg g
  unfold frameA
  have heq : 4 * g / (7 * Real.sqrt 6) = (4/(7*Real.sqrt 6))*g := by ring
  rw [heq]
  linarith

private lemma frameA_pos_le_14 {g : ℝ} (hg0 : 0 ≤ g) (hg14 : g ≤ 14/10) :
    0 < frameA g := by
  obtain ⟨hcpos, hcgt, hclt⟩ := c_bounds
  have hcg_le : (4/(7*Real.sqrt 6))*g ≤ (234/1000)*g :=
    mul_le_mul_of_nonneg_right (le_of_lt hclt) hg0
  have hcg_le2 : (234/1000)*g ≤ (234/1000)*(14/10) :=
    mul_le_mul_of_nonneg_left hg14 (by norm_num)
  have hg2 : g^2 ≤ (14/10)^2 := by
    have h := mul_nonneg hg0 (sub_nonneg.mpr hg14)
    nlinarith [h]
  unfold frameA
  have heq : 4 * g / (7 * Real.sqrt 6) = (4/(7*Real.sqrt 6))*g := by ring
  rw [heq]
  norm_num at hg2 ⊢
  nlinarith


private lemma sqrt96_eq : Real.sqrt 96 = 4 * Real.sqrt 6 := by
  have h : (96:ℝ) = 16 * 6 := by norm_num
  rw [h, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16)]
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16:ℝ)=4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h16]
private lemma frameW_eq_poly (x : ℝ) :
    frameW x = 35/2304*x^4 + 5*Real.sqrt 6/216*x^3 + 2/9*x^2 - 16*Real.sqrt 6/81*x + 284/81 := by
  set s := Real.sqrt 6 with hsdef
  have hs : s^2 = 6 := by rw [hsdef, Real.sq_sqrt (by norm_num)]
  have hs3 : s^3 = 6*s := by linear_combination s * hs
  have hs4 : s^4 = 36 := by linear_combination (s^2 + 6) * hs
  have hne : s ≠ 0 := by rw [hsdef]; positivity
  unfold frameW frameA
  rw [← hsdef]
  field_simp
  ring_nf
  rw [hs3, hs]
  ring
private lemma fourthRaw_sub_eq_frameW (d : ℝ) :
    fourthRaw (1/3 - d / Real.sqrt 96) = frameW d := by
  set s := Real.sqrt 6 with hsdef
  have hs : s^2 = 6 := by rw [hsdef, Real.sq_sqrt (by norm_num)]
  have hs3 : s^3 = 6*s := by linear_combination s * hs
  have hs4 : s^4 = 36 := by linear_combination (s^2 + 6) * hs
  have hne : s ≠ 0 := by rw [hsdef]; positivity
  unfold fourthRaw frameW frameA
  rw [sqrt96_eq, ← hsdef]
  field_simp
  ring_nf
  rw [hs4]
  rw [hs3, hs]
  ring
  
private lemma fourthShift_sub_eq (d : ℝ) :
    fourthShift (1/3 - d / Real.sqrt 96) = frameW d + 3*d^2 := by
  unfold fourthShift
  rw [fourthRaw_sub_eq_frameW]
  have hs96 : (Real.sqrt 96)^2 = 96 := by rw [Real.sq_sqrt (by norm_num)]
  have hne96 : Real.sqrt 96 ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [hs96]
  ring
private lemma frameW_sub_factor (g d : ℝ) :
    frameW g - frameW d = (g - d) * (
      35/2304*(g^3 + g^2*d + g*d^2 + d^3) +
      5*Real.sqrt 6/216*(g^2 + g*d + d^2) +
      2/9*(g + d) - 16*Real.sqrt 6/81) := by
  rw [frameW_eq_poly g, frameW_eq_poly d]
  ring

private lemma dWpoly_bound (b : ℝ) (hb0 : 0 ≤ b) (hbhi : b < 707/1000) :
    35/576*b^3 + 5*Real.sqrt 6/72*b^2 + 4/9*b - 16*Real.sqrt 6/81 ≤ 0 := by
  have h6lo := sqrt6_gt
  have h6hi := sqrt6_lt
  have hb2 : b^2 ≤ (707/1000 : ℝ)^2 := by
    have := mul_nonneg hb0 (sub_nonneg.mpr hbhi.le)
    nlinarith
  have hb3 : b^3 ≤ (707/1000 : ℝ)^3 := by
    have hsq : (0:ℝ) ≤ b^2 := sq_nonneg b
    calc b^3 = b^2 * b := by ring
      _ ≤ (707/1000)^2 * (707/1000) := by
          exact mul_le_mul hb2 hbhi.le (by linarith) (by norm_num)
      _ = (707/1000)^3 := by ring
  have h1 : 35/576*b^3 ≤ 35/576*(707/1000)^3 :=
    mul_le_mul_of_nonneg_left hb3 (by norm_num)
  have h2 : 5*Real.sqrt 6/72*b^2 ≤ 5*(2450/1000)/72*(707/1000)^2 := by
    have hsq_nonneg : (0:ℝ) ≤ b^2 := sq_nonneg b
    have h6b : Real.sqrt 6 * b^2 ≤ (2450/1000) * (707/1000)^2 :=
      mul_le_mul h6hi.le hb2 hsq_nonneg (by norm_num)
    nlinarith [h6b]
  have h3 : 4/9*b ≤ 4/9*(707/1000) := by nlinarith [hbhi]
  have h4 : 16*Real.sqrt 6/81 ≥ 16*(2449/1000)/81 := by nlinarith [h6lo]
  nlinarith [h1,h2,h3,h4]

private lemma frameW_le_of_le {g d b : ℝ} (hg0 : 0 ≤ g) (hgd : g ≤ d) (hdb : d ≤ b)
    (hb0 : 0 ≤ b) (hbhi : b < 707/1000) : frameW d ≤ frameW g := by
  have hgd0 : 0 ≤ d := le_trans hg0 hgd
  have hb3 : b^3 ≥ 0 := pow_nonneg hb0 3
  have hb2 : b^2 ≥ 0 := sq_nonneg b
  have h1 : g^3 + g^2*d + g*d^2 + d^3 ≤ 4*b^3 := by
    have hg3 : g^3 ≤ b^3 := pow_le_pow_left₀ hg0 (le_trans hgd hdb) 3
    have hg2d : g^2*d ≤ b^3 := by
      have hg2 : g^2 ≤ b^2 := pow_le_pow_left₀ hg0 (le_trans hgd hdb) 2
      calc g^2*d ≤ b^2*b := mul_le_mul hg2 hdb hgd0 hb2
        _ = b^3 := by ring
    have hd2b : d^2 ≤ b^2 := pow_le_pow_left₀ hgd0 hdb 2
    have hgd2 : g*d^2 ≤ b^3 := by
      calc g*d^2 ≤ b*b^2 := mul_le_mul (le_trans hgd hdb) hd2b (sq_nonneg d) hb0
        _ = b^3 := by ring
    have hd3 : d^3 ≤ b^3 := pow_le_pow_left₀ hgd0 hdb 3
    nlinarith [hg3,hg2d,hd2b,hgd2,hd3]
  have h2 : g^2 + g*d + d^2 ≤ 3*b^2 := by
    have hg2 : g^2 ≤ b^2 := pow_le_pow_left₀ hg0 (le_trans hgd hdb) 2
    have hgdle : g*d ≤ b^2 := by
      calc g*d ≤ b*b := mul_le_mul (le_trans hgd hdb) hdb hgd0 hb0
        _ = b^2 := by ring
    have hd2 : d^2 ≤ b^2 := pow_le_pow_left₀ hgd0 hdb 2
    nlinarith [hg2,hgdle,hd2]
  have h3 : g + d ≤ 2*b := by linarith
  have hB1 : 35/2304*(g^3 + g^2*d + g*d^2 + d^3) ≤ 35/2304*(4*b^3) :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hB2 : 5*Real.sqrt 6/216*(g^2 + g*d + d^2) ≤ 5*Real.sqrt 6/216*(3*b^2) := by
    have hpos : 0 ≤ 5*Real.sqrt 6/216 := by positivity
    exact mul_le_mul_of_nonneg_left h2 hpos
  have hB3 : 2/9*(g + d) ≤ 2/9*(2*b) := by linarith
  have hBd : 35/2304*(g^3 + g^2*d + g*d^2 + d^3) +
      5*Real.sqrt 6/216*(g^2 + g*d + d^2) + 2/9*(g + d) - 16*Real.sqrt 6/81 ≤
      35/576*b^3 + 5*Real.sqrt 6/72*b^2 + 4/9*b - 16*Real.sqrt 6/81 := by
    nlinarith [hB1,hB2,hB3]
  have hP := dWpoly_bound b hb0 hbhi
  have hBle : 35/2304*(g^3 + g^2*d + g*d^2 + d^3) +
      5*Real.sqrt 6/216*(g^2 + g*d + d^2) + 2/9*(g + d) - 16*Real.sqrt 6/81 ≤ 0 := by
    linarith
  have hfac := frameW_sub_factor g d
  have hprod : 0 ≤ (g - d) * (35/2304*(g^3 + g^2*d + g*d^2 + d^3) +
      5*Real.sqrt 6/216*(g^2 + g*d + d^2) + 2/9*(g + d) - 16*Real.sqrt 6/81) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hgd) hBle
  linarith


private def vc (X : Points 8) (c : Fin 3) : ℝ := ∑ i : Fin 8, X i c

private lemma T3_swap12 (X : Points 8) (a b c : Fin 3) :
    T3 X a b c = T3 X b a c := by
  unfold T3
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma T3_swap23 (X : Points 8) (a b c : Fin 3) :
    T3 X a b c = T3 X a c b := by
  unfold T3
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma T3_swap13 (X : Points 8) (a b c : Fin 3) :
    T3 X a b c = T3 X c b a := by
  unfold T3
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma sum_coord_sq_unit (X : Points 8) (hU : UnitPoints X) (i : Fin 8) :
    ∑ a : Fin 3, X i a * X i a = 1 := by
  rw [← inner_eq_sum_fin3 (X i) (X i), real_inner_self_eq_norm_sq, hU i]
  norm_num

private lemma T3_trace (X : Points 8) (hU : UnitPoints X) (c : Fin 3) :
    ∑ a : Fin 3, T3 X a a c = vc X c := by
  unfold T3 vc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ a : Fin 3, X i a * X i a * X i c
      = (∑ a : Fin 3, X i a * X i a) * X i c := by rw [Finset.sum_mul]
    _ = 1 * X i c := by rw [sum_coord_sq_unit X hU i]
    _ = X i c := by ring

private lemma dot_delta12 (X : Points 8) (hU : UnitPoints X) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      T3 X a b c * (if a = b then vc X c else 0) = ∑ c : Fin 3, (vc X c)^2 := by
  calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        T3 X a b c * (if a = b then vc X c else 0)
      = ∑ a : Fin 3, ∑ c : Fin 3, T3 X a a c * vc X c := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          simp [show a ≠ b from fun h => hb h.symm]
        · intro ha; simp at ha
    _ = ∑ c : Fin 3, (∑ a : Fin 3, T3 X a a c) * vc X c := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.sum_mul]
    _ = ∑ c : Fin 3, (vc X c)^2 := by
        apply Finset.sum_congr rfl; intro c _
        rw [T3_trace X hU c]
        ring

private lemma dot_delta13 (X : Points 8) (hU : UnitPoints X) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      T3 X a b c * (if a = c then vc X b else 0) = ∑ b : Fin 3, (vc X b)^2 := by
  calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        T3 X a b c * (if a = c then vc X b else 0)
      = ∑ a : Fin 3, ∑ b : Fin 3, T3 X a b a * vc X b := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hc
          simp [show a ≠ c from fun h => hc h.symm]
        · intro ha; simp at ha
    _ = ∑ b : Fin 3, ∑ a : Fin 3, T3 X a b a * vc X b := by rw [Finset.sum_comm]
    _ = ∑ b : Fin 3, (∑ a : Fin 3, T3 X a a b) * vc X b := by
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [T3_swap23, T3_swap12]
    _ = ∑ b : Fin 3, (vc X b)^2 := by
        apply Finset.sum_congr rfl; intro b _
        rw [T3_trace X hU b]
        ring

private lemma dot_delta23 (X : Points 8) (hU : UnitPoints X) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      T3 X a b c * (if b = c then vc X a else 0) = ∑ a : Fin 3, (vc X a)^2 := by
  calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        T3 X a b c * (if b = c then vc X a else 0)
      = ∑ a : Fin 3, ∑ b : Fin 3, T3 X a b b * vc X a := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hc
          simp [show b ≠ c from fun h => hc h.symm]
        · intro hb; simp at hb
    _ = ∑ a : Fin 3, (∑ b : Fin 3, T3 X a b b) * vc X a := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_mul]
    _ = ∑ a : Fin 3, (vc X a)^2 := by
        apply Finset.sum_congr rfl; intro a _
        have ht : (∑ b : Fin 3, T3 X a b b) = vc X a := by
          calc ∑ b : Fin 3, T3 X a b b = ∑ b : Fin 3, T3 X b b a := by
                apply Finset.sum_congr rfl; intro b _
                rw [T3_swap12, T3_swap23]
           _ = vc X a := T3_trace X hU a
        rw [ht]
        ring

private lemma dot_C_formula (X : Points 8) (hU : UnitPoints X) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      T3 X a b c * ((if a = b then vc X c else 0) +
        (if a = c then vc X b else 0) + (if b = c then vc X a else 0)) =
      3 * ∑ c : Fin 3, (vc X c)^2 := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [dot_delta12 X hU, dot_delta13 X hU, dot_delta23 X hU]
  ring

private def C3 (X : Points 8) (a b c : Fin 3) : ℝ :=
  (if a = b then vc X c else 0) +
    (if a = c then vc X b else 0) + (if b = c then vc X a else 0)

private lemma C3_norm_sq (X : Points 8) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (C3 X a b c)^2 =
      15 * ∑ c : Fin 3, (vc X c)^2 := by
  unfold C3
  simp only [Fin.sum_univ_three]
  simp
  ring

private lemma s_eq_vc_sq (X : Points 8) :
    ‖∑ i : Fin 8, X i‖^2 = ∑ c : Fin 3, (vc X c)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro c _
  congr 1

private lemma traceFree3Sq_eq_sos (X : Points 8) (hU : UnitPoints X) :
    traceFree3Sq X =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (T3 X a b c - (1/5) * C3 X a b c)^2 := by
  have hdot : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      T3 X a b c * C3 X a b c) = 3 * ∑ c : Fin 3, (vc X c)^2 := by
    unfold C3
    exact dot_C_formula X hU
  have hC := C3_norm_sq X
  have hcube := cubeNorm_eq_T3 X
  have hs := s_eq_vc_sq X
  have hexp : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      (T3 X a b c - (1/5) * C3 X a b c)^2) =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (T3 X a b c)^2)
        - (2/5) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            T3 X a b c * C3 X a b c)
        + (1/25) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (C3 X a b c)^2) := by
    have hterm : ∀ a b c : Fin 3,
        (T3 X a b c - (1/5) * C3 X a b c)^2 =
        (T3 X a b c)^2 - (2/5) * (T3 X a b c * C3 X a b c)
          + (1/25) * (C3 X a b c)^2 := by
      intro a b c; ring
    simp_rw [hterm]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [← Finset.mul_sum]
  rw [hexp, hdot, hC]
  unfold traceFree3Sq
  rw [← hcube, hs]
  ring

private lemma traceFree3Sq_nonneg (X : Points 8) (hU : UnitPoints X) :
    0 ≤ traceFree3Sq X := by
  rw [traceFree3Sq_eq_sos X hU]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => sq_nonneg _


private lemma frameError_nonneg (X : Points 8) : 0 ≤ frameError X := by
  unfold frameError
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _

private lemma sqMin_pos : (0 : ℝ) < sqMin := by
  unfold sqMin
  positivity

private lemma h_bounds (X : Points 8) :
    sqMin ≤ sharedH X sqMin ∧ sharedH X sqMin ≤ 1/3 := by
  have hb := b_bounds
  have hs96 : 0 < Real.sqrt 96 := Real.sqrt_pos.mpr (by norm_num)
  have hsub : 0 < 1/3 - sqMin := by
    by_contra h
    push_neg at h
    have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs96) h
    nlinarith [hb.1]
  constructor
  · unfold sharedH; exact le_max_left _ _
  · unfold sharedH hStar
    apply max_le
    · linarith
    · have hsqrt : 0 ≤ Real.sqrt ((‖∑ i : Fin 8, X i‖ ^ 2 + frameError X) / 96) := Real.sqrt_nonneg _
      linarith

private lemma d_eq_min (X : Points 8) :
    Real.sqrt 96 * (1/3 - sharedH X sqMin) =
      min (Real.sqrt 96 * (1/3 - sqMin)) (Real.sqrt (frameError X + ‖∑ i : Fin 8, X i‖ ^ 2)) := by
  have h96 : (0:ℝ) ≤ 96 := by norm_num
  have hA : 0 ≤ frameError X + ‖∑ i : Fin 8, X i‖ ^ 2 := by
    have := frameError_nonneg X; positivity
  have hs96 : 0 < Real.sqrt 96 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_div : Real.sqrt 96 * Real.sqrt ((frameError X + ‖∑ i : Fin 8, X i‖ ^ 2) / 96) =
      Real.sqrt (frameError X + ‖∑ i : Fin 8, X i‖ ^ 2) := by
    rw [← Real.sqrt_mul h96]
    congr 1
    field_simp
  unfold sharedH hStar
  have hmaxgen : ∀ x y : ℝ, Real.sqrt 96 * (1/3 - max x y) =
      min (Real.sqrt 96 * (1/3 - x)) (Real.sqrt 96 * (1/3 - y)) := by
    intro x y
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]
      have hle : Real.sqrt 96 * (1/3 - y) ≤ Real.sqrt 96 * (1/3 - x) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hs96)
      rw [min_eq_right hle]
    · rw [max_eq_left hxy]
      have hle : Real.sqrt 96 * (1/3 - x) ≤ Real.sqrt 96 * (1/3 - y) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hs96)
      rw [min_eq_left hle]
  rw [hmaxgen]
  have hdiv : (‖∑ i : Fin 8, X i‖ ^ 2 + frameError X) / 96 =
      (frameError X + ‖∑ i : Fin 8, X i‖ ^ 2) / 96 := by ring
  rw [hdiv]
  have hsecond : Real.sqrt 96 *
      (1/3 - (1/3 - Real.sqrt ((frameError X + ‖∑ i : Fin 8, X i‖ ^ 2) / 96))) =
      Real.sqrt (frameError X + ‖∑ i : Fin 8, X i‖ ^ 2) := by
    have : 1/3 - (1/3 - Real.sqrt ((frameError X + ‖∑ i : Fin 8, X i‖ ^ 2) / 96)) =
        Real.sqrt ((frameError X + ‖∑ i : Fin 8, X i‖ ^ 2) / 96) := by ring
    rw [this]
    exact hsqrt_div
  rw [hsecond]

private lemma d_sq_identity (X : Points 8) :
    (16/5 : ℝ) * ‖∑ i : Fin 8, X i‖ ^ 2 +
      3 * (frameError X - (min (Real.sqrt 96 * (1/3 - sqMin))
        (Real.sqrt (frameError X + ‖∑ i : Fin 8, X i‖ ^ 2)))^2) =
    ‖∑ i : Fin 8, X i‖ ^ 2 / 5 +
      3 * max 0 (frameError X + ‖∑ i : Fin 8, X i‖ ^ 2 - (Real.sqrt 96 * (1/3 - sqMin))^2) := by
  set b := Real.sqrt 96 * (1/3 - sqMin) with hbdef
  set s := ‖∑ i : Fin 8, X i‖ ^ 2 with hsdef
  set G := frameError X with hGdef
  have hb0 : 0 ≤ b := by
    have := b_bounds.1
    linarith
  have hA0 : 0 ≤ G + s := by
    have := frameError_nonneg X; positivity
  by_cases hle : Real.sqrt (G + s) ≤ b
  · have hmin : min b (Real.sqrt (G + s)) = Real.sqrt (G + s) := min_eq_right hle
    rw [hmin]
    have hsq : Real.sqrt (G + s) ^ 2 = G + s := Real.sq_sqrt hA0
    have hle_sq : G + s ≤ b^2 := by
      have h1 : (Real.sqrt (G + s))^2 ≤ b^2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rwa [Real.sq_sqrt hA0] at h1
    have hmax : max 0 (G + s - b^2) = 0 := max_eq_left (by linarith)
    rw [hsq, hmax]
    ring
  · have hb_lt : b < Real.sqrt (G + s) := lt_of_not_ge hle
    have hmin : min b (Real.sqrt (G + s)) = b := min_eq_left (le_of_lt hb_lt)
    rw [hmin]
    have hgt : b^2 < G + s := by
      have h := (Real.lt_sqrt hb0).mp hb_lt
      exact h
    have hmax : max 0 (G + s - b^2) = G + s - b^2 := max_eq_right (by linarith)
    rw [hmax]
    ring

private lemma shiftSum_diff_eq (X : Points 8) (hM122 : M122) (hM416 : M416)
    (hX : Configuration X) :
    shiftSum X 4 - shiftSum (antiprism (sharedH X sqMin)) 4 =
      moment X 4 - frameW (Real.sqrt 96 * (1/3 - sharedH X sqMin)) +
        ‖∑ i : Fin 8, X i‖ ^ 2 / 5 + 2 * traceFree3Sq X +
        3 * max 0 (frameError X + ‖∑ i : Fin 8, X i‖ ^ 2 - (Real.sqrt 96 * (1/3 - sqMin))^2) := by
  have hU : UnitPoints X := hX.2
  have hsx := shiftSum4_eq X hM122 hU
  have hb := h_bounds X
  have hp := hM416
  -- instantiate hM416 last component
  have hant := (hM416.2.2.2 (sharedH X sqMin) hb.1 hb.2).2.2.2.2
  -- hant : shiftSum (antiprism (sharedH X sqMin)) 4 = 36 + fourthShift (sharedH X sqMin)
  rw [hsx, hant]
  set h := sharedH X sqMin with hh
  set d := Real.sqrt 96 * (1/3 - h) with hd
  have hd_eq : h = 1/3 - d / Real.sqrt 96 := by
    rw [hd]; field_simp; ring
  have hs96ne : Real.sqrt 96 ≠ 0 := by positivity
  have hshift : fourthShift h = frameW d + 3*d^2 := by
    rw [hd_eq, fourthShift_sub_eq]
  rw [hshift]
  have hdmin : d = min (Real.sqrt 96 * (1/3 - sqMin)) (Real.sqrt (frameError X + ‖∑ i : Fin 8, X i‖ ^ 2)) := by
    rw [hd]; exact d_eq_min X
  have hid := d_sq_identity X
  rw [← hdmin] at hid
  -- combine
  have hG : frameError X = (Real.sqrt (frameError X))^2 := by
    rw [Real.sq_sqrt (frameError_nonneg X)]
  -- use ring with hid
  nlinarith [hid]


private lemma main_nonneg_eq (hM420 : M420) (X : Points 8) (hX : Configuration X) :
    let g := Real.sqrt (frameError X)
    let b := Real.sqrt 96 * (1/3 - sqMin)
    let s := ‖∑ i : Fin 8, X i‖ ^ 2
    let r := traceFree3Sq X
    let d := Real.sqrt 96 * (1/3 - sharedH X sqMin)
    0 ≤ moment X 4 - frameW d + s/5 + 2*r + 3*max 0 (g^2+s-b^2) ∧
    (moment X 4 - frameW d + s/5 + 2*r + 3*max 0 (g^2+s-b^2) = 0 →
      s = 0 ∧ r = 0 ∧ g ≤ b ∧ moment X 4 = frameW g) := by
  dsimp only
  have h420 := hM420 X hX
  dsimp only at h420
  set g := Real.sqrt (frameError X) with hg
  set b := Real.sqrt 96 * (1/3 - sqMin) with hbdef
  set s := ‖∑ i : Fin 8, X i‖ ^ 2 with hsdef
  set r := traceFree3Sq X with hrdef
  set d := Real.sqrt 96 * (1/3 - sharedH X sqMin) with hddef
  set E := moment X 4 - frameW d + s/5 + 2*r + 3*max 0 (g^2+s-b^2) with hEdef
  have hb := b_bounds
  have hb0 : 0 ≤ b := by rw [hbdef]; linarith [hb.1]
  have hbhi : b < 707/1000 := by rw [hbdef]; exact hb.2
  have hg0 : 0 ≤ g := by rw [hg]; exact Real.sqrt_nonneg _
  have hg2 : g^2 = frameError X := by rw [hg, Real.sq_sqrt (frameError_nonneg X)]
  have hs0 : 0 ≤ s := by rw [hsdef]; exact sq_nonneg _
  have hr0 : 0 ≤ r := by rw [hrdef]; exact traceFree3Sq_nonneg X hX.2
  have hd_eq : d = min b (Real.sqrt (frameError X + s)) := by
    rw [hddef, d_eq_min X, ← hsdef]
  change 0 ≤ E ∧ (E = 0 → s = 0 ∧ r = 0 ∧ g ≤ b ∧ moment X 4 = frameW g)
  by_cases hgb : g ≤ b
  · have hdg_le : g ≤ d := by
      rw [hd_eq]
      apply le_min
      · exact hgb
      · have hsq : g^2 ≤ frameError X + s := by linarith [hg2, hs0]
        calc g = Real.sqrt (g^2) := (Real.sqrt_sq hg0).symm
          _ ≤ Real.sqrt (frameError X + s) := Real.sqrt_le_sqrt hsq
    have hdb : d ≤ b := by rw [hd_eq]; exact min_le_left _ _
    have hWdg : frameW d ≤ frameW g :=
      frameW_le_of_le hg0 hdg_le hdb hb0 hbhi
    have hmin : min g b = g := min_eq_left hgb
    have hmax0 : max 0 (g^2 - b^2) = 0 := max_eq_left (by
      have := pow_le_pow_left₀ hg0 hgb 2
      linarith)
    rw [hmin, hmax0] at h420
    by_cases hL : s + r < 4/3
    · have hWg := h420.2 hgb hL
      have hplus : (0:ℝ) ≤ 2*r + s/5 := by linarith [hs0, hr0]
      have hmaxnn : (0:ℝ) ≤ max 0 (g^2+s-b^2) := le_max_left _ _
      have hEge : E ≥ (4/1000)*(2*r+s/5) + 3*max 0 (g^2+s-b^2) := by
        have h1 : moment X 4 - frameW g ≥ -(996/1000)*(2*r+s/5) := by linarith [hWg]
        have h2 : frameW g - frameW d ≥ 0 := by linarith [hWdg]
        rw [hEdef]
        linarith [h1, h2]
      have hnn1 : (0:ℝ) ≤ (4/1000)*(2*r+s/5) := by linarith [hplus]
      have hnn2 : (0:ℝ) ≤ 3*max 0 (g^2+s-b^2) := by linarith [hmaxnn]
      constructor
      · linarith [hEge, hnn1, hnn2]
      · intro hE0
        have hzsum : (4/1000)*(2*r+s/5) + 3*max 0 (g^2+s-b^2) = 0 := by linarith [hEge, hE0]
        have hz1 : (4/1000)*(2*r+s/5) = 0 := by linarith [hzsum, hnn1, hnn2]
        have hz2 : 3*max 0 (g^2+s-b^2) = 0 := by linarith [hzsum, hnn1, hnn2]
        have hsr0 : 2*r+s/5 = 0 := by linarith [hz1]
        have hs_eq : s = 0 := by linarith [hsr0, hs0, hr0]
        have hr_eq : r = 0 := by linarith [hsr0, hs0, hr0]
        have hmax_le : g^2+s-b^2 ≤ 0 := by
          have := le_max_right 0 (g^2+s-b^2)
          linarith [hz2]
        have hd_eqg : d = g := by
          rw [hd_eq, hs_eq, ← hg2]
          simp only [add_zero]
          rw [Real.sqrt_sq hg0]
          exact min_eq_right hgb
        have hM4 : moment X 4 = frameW g := by
          have hexpr : moment X 4 - frameW d + s/5 + 2*r + 3*max 0 (g^2+s-b^2) = 0 := by
            linarith [hEdef, hE0]
          rw [hs_eq, hr_eq] at hexpr
          have hmaxle0 : max 0 (g^2+0-b^2) = 0 := max_eq_left (by linarith)
          rw [hmaxle0] at hexpr
          have hmd : moment X 4 - frameW d = 0 := by linarith
          rw [hd_eqg] at hmd
          linarith
        exact ⟨hs_eq, hr_eq, hgb, hM4⟩
    · have hLge : 4/3 ≤ s + r := le_of_not_gt hL
      have hWg09 := h420.1
      have hEpos : 0 < E := by
        have h1 : moment X 4 - frameW g ≥ -(9/10)*(s+r) := by linarith [hWg09]
        have h2 : frameW g - frameW d ≥ 0 := by linarith [hWdg]
        have hconst : (0:ℝ) < (11/10)*(4/3) - 9/5*b^2 := by
          have hb2le : b^2 ≤ (707/1000)^2 := by
            have := pow_le_pow_left₀ hb0 hbhi.le 2
            simpa using this
          nlinarith [hb2le]
        have hl : (11/10)*(4/3) ≤ (11/10)*(s+r) := by linarith [hLge]
        by_cases hsb : s ≤ b^2
        · have hmaxnn : (0:ℝ) ≤ max 0 (g^2+s-b^2) := le_max_left _ _
          have hlow : E ≥ -(9/10)*(s+r) + s/5 + 2*r := by
            rw [hEdef]
            linarith [h1, h2, hmaxnn]
          have hlow2 : -(9/10)*(s+r) + s/5 + 2*r ≥ (11/10)*(s+r) - 9/5*b^2 := by
            linarith [hsb]
          linarith
        · have hsb' : b^2 < s := lt_of_not_ge hsb
          have hmaxeq : max 0 (g^2+s-b^2) = g^2+s-b^2 := by
            apply max_eq_right
            nlinarith [hsb', sq_nonneg g]
          have hlow : E ≥ -(9/10)*(s+r) + s/5 + 2*r + 3*(g^2+s-b^2) := by
            rw [hEdef]
            rw [hmaxeq]
            linarith [h1, h2]
          have hlow2 : -(9/10)*(s+r) + s/5 + 2*r + 3*(g^2+s-b^2) ≥
              (11/10)*(s+r) - 9/5*b^2 := by
            nlinarith [hsb', sq_nonneg g]
          linarith
      constructor
      · exact le_of_lt hEpos
      · intro hE0; linarith
  · have hgbgt : b < g := lt_of_not_ge hgb
    have hmin : min g b = b := min_eq_right hgbgt.le
    have hg2b2 : 0 < g^2 - b^2 := by
      have hprod : 0 < (g-b)*(g+b) := by
        apply mul_pos (sub_pos.mpr hgbgt)
        linarith
      nlinarith [hprod]
    have hmaxeq : max 0 (g^2-b^2) = g^2-b^2 := max_eq_right hg2b2.le
    rw [hmin, hmaxeq] at h420
    have hd_eqb : d = b := by
      rw [hd_eq]
      apply min_eq_left
      have hle : g ≤ Real.sqrt (frameError X + s) := by
        have hsq : g^2 ≤ frameError X + s := by linarith [hg2, hs0]
        calc g = Real.sqrt (g^2) := (Real.sqrt_sq hg0).symm
          _ ≤ Real.sqrt (frameError X + s) := Real.sqrt_le_sqrt hsq
      linarith
    have hmaxeq2 : max 0 (g^2+s-b^2) = g^2+s-b^2 := by
      apply max_eq_right
      linarith [hg2b2, hs0]
    have hEpos : 0 < E := by
      have h1 : frameW b - moment X 4 ≤ 0.9*(s+r) + 0.1*(g^2-b^2) := h420.1
      have hlow : E ≥ -(9/10*(s+r) + 1/10*(g^2-b^2)) + s/5 + 2*r + 3*(g^2+s-b^2) := by
        rw [hEdef]
        rw [hd_eqb, hmaxeq2]
        linarith [h1]
      have hpos2 : (0:ℝ) < -(9/10*(s+r) + 1/10*(g^2-b^2)) + s/5 + 2*r + 3*(g^2+s-b^2) := by
        nlinarith [hg2b2, hs0, hr0]
      linarith
    constructor
    · exact le_of_lt hEpos
    · intro hE0; linarith
private def stdBasis (k : Fin 3) : E :=
  WithLp.toLp 2 fun j : Fin 3 => if j = k then (1 : ℝ) else 0

private lemma inner_stdBasis (x : E) (k : Fin 3) : inner ℝ x (stdBasis k) = x.ofLp k := by
  rw [PiLp.inner_apply]
  fin_cases k <;> simp [stdBasis]

private lemma norm_stdBasis (k : Fin 3) : ‖stdBasis k‖ = 1 := by
  have hsq : ‖stdBasis k‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_stdBasis]
    fin_cases k <;> simp [stdBasis]
  nlinarith [norm_nonneg (stdBasis k)]

private lemma thirdZero_of_orth {X : Points 8} (Q : O) (hT : thirdZero X) :
    thirdZero (fun i => Q (X i)) := by
  intro a b c
  let u := Q.symm (stdBasis a)
  let v := Q.symm (stdBasis b)
  let w := Q.symm (stdBasis c)
  have hexpand : ∀ (z : E) (x : E), inner ℝ x z = ∑ p : Fin 3, z.ofLp p * x.ofLp p := by
    intro z x
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
  have hterm : ∀ i : Fin 8, (Q (X i)).ofLp a * (Q (X i)).ofLp b * (Q (X i)).ofLp c =
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
        u.ofLp p * v.ofLp q * w.ofLp r * ((X i).ofLp p * (X i).ofLp q * (X i).ofLp r) := by
    intro i
    have ha : (Q (X i)).ofLp a = inner ℝ (X i) u := by
      rw [← inner_stdBasis (Q (X i)) a]
      simpa [u] using (Q.symm.inner_map_map (Q (X i)) (stdBasis a)).symm
    have hb : (Q (X i)).ofLp b = inner ℝ (X i) v := by
      rw [← inner_stdBasis (Q (X i)) b]
      simpa [v] using (Q.symm.inner_map_map (Q (X i)) (stdBasis b)).symm
    have hc : (Q (X i)).ofLp c = inner ℝ (X i) w := by
      rw [← inner_stdBasis (Q (X i)) c]
      simpa [w] using (Q.symm.inner_map_map (Q (X i)) (stdBasis c)).symm
    rw [ha, hb, hc, hexpand u (X i), hexpand v (X i), hexpand w (X i)]
    calc (∑ p : Fin 3, u.ofLp p * (X i).ofLp p) *
          (∑ q : Fin 3, v.ofLp q * (X i).ofLp q) *
          (∑ r : Fin 3, w.ofLp r * (X i).ofLp r)
        = (∑ p : Fin 3, ∑ q : Fin 3, u.ofLp p * v.ofLp q *
            ((X i).ofLp p * (X i).ofLp q)) *
          (∑ r : Fin 3, w.ofLp r * (X i).ofLp r) := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
            u.ofLp p * v.ofLp q * w.ofLp r *
              ((X i).ofLp p * (X i).ofLp q * (X i).ofLp r) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← Finset.mul_sum, hT p q r, mul_zero]

private lemma shape_eq_of_orth {X : Points 8} (Q : O) :
    shape X = shape (fun i => Q (X i)) := by
  rw [shape_eq_iff]
  exact ⟨Q.symm, Equiv.refl _, fun i => by simp⟩

private lemma shape_squarePair_of_orth_conditions
    (hM326 : M326) (X : Points 8) (Q : O) (h : ℝ)
    (hX : Configuration X)
    (hh0 : 0 < h) (hh1 : h < 1)
    (hcent : Centered (fun i => Q (X i)))
    (hthird : thirdZero (fun i => Q (X i)))
    (hz : ∀ i, (Q (X i)) 2 ^ 2 = h)
    (hoff : ∀ a b : Fin 3, a ≠ b → ∑ i, (Q (X i)) a * (Q (X i)) b = 0)
    (heq : (∑ i, (Q (X i)) 0 ^ 2) = ∑ i, (Q (X i)) 1 ^ 2) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi/4 ∧ shape X = shape (squarePair h θ) := by
  let Y : Points 8 := fun i => Q (X i)
  have hY : Configuration Y := by
    refine ⟨fun i j hij => hX.1 ?_, fun i => ?_⟩
    · apply Q.injective
      exact hij
    · dsimp [Y]
      rw [Q.norm_map, hX.2 i]
  rcases hM326 Y h hY hh0 hh1 hcent hthird hz hoff heq with ⟨θ, hθ0, hθ1, hshape⟩
  refine ⟨θ, hθ0, hθ1, ?_⟩
  calc shape X = shape Y := shape_eq_of_orth Q
    _ = shape (squarePair h θ) := hshape


private lemma centered_of_norm_sq_zero (X : Points 8)
    (hs : ‖∑ i : Fin 8, X i‖ ^ 2 = 0) : Centered X := by
  have hnorm : ‖∑ i : Fin 8, X i‖ = 0 := by
    have := sq_eq_zero_iff.mp hs
    simpa using this
  exact norm_eq_zero.mp hnorm

private lemma design2_of_frameError_zero (X : Points 8) (hcent : Centered X)
    (hfe : frameError X = 0) : IsDesign2 X := by
  refine ⟨hcent, fun a b => ?_⟩
  have hsum0 : ∑ a : Fin 3, ∑ b : Fin 3,
      (∑ i : Fin 8, X i a * X i b - (if a = b then (8 : ℝ) / 3 else 0)) ^ 2 = 0 := by
    unfold frameError at hfe
    simpa using hfe
  have hterm : ∀ a : Fin 3, ∑ b : Fin 3,
      (∑ i : Fin 8, X i a * X i b - (if a = b then (8 : ℝ) / 3 else 0)) ^ 2 = 0 := by
    intro a
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)).mp hsum0 a (Finset.mem_univ a)
    exact h
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => sq_nonneg (∑ i : Fin 8, X i a * X i b -
      (if a = b then (8 : ℝ) / 3 else 0)))).mp (hterm a) b (Finset.mem_univ b)
  have hz : ∑ i : Fin 8, X i a * X i b - (if a = b then (8 : ℝ) / 3 else 0) = 0 := by
    simpa using sq_eq_zero_iff.mp h
  linarith

private lemma thirdZero_of_s0_r0 (X : Points 8)
    (hs : ‖∑ i : Fin 8, X i‖ ^ 2 = 0) (hr : traceFree3Sq X = 0) : thirdZero X := by
  have hcube : cubeNorm X = 0 := by
    unfold traceFree3Sq at hr
    rw [hs] at hr
    linarith
  have hsum := cubeNorm_eq_T3 X
  rw [hcube] at hsum
  have hsum0 : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (T3 X a b c) ^ 2 = 0 := hsum.symm
  intro a b c
  have ha := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => sq_nonneg _)).mp hsum0 a (Finset.mem_univ a)
  have hb := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => Finset.sum_nonneg fun c _ => sq_nonneg _)).mp ha b (Finset.mem_univ b)
  have hc := (Finset.sum_eq_zero_iff_of_nonneg
    (fun c _ => sq_nonneg (T3 X a b c))).mp hb c (Finset.mem_univ c)
  have := sq_eq_zero_iff.mp hc
  simpa [T3] using this

private lemma shape_of_squares (X : Points 8) (hX : Configuration X) (hS : Squares X) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi/4 ∧ shape X = shape (squarePair (1/3) θ) := by
  rcases hS with ⟨Q, φ, hφ0, hφ1, hrange⟩
  have hreach : ∀ i : Fin 8, ∃ j : Fin 8, Q.symm (squarePair (1/3) φ j) = X i := by
    intro i
    have hmem : Q (X i) ∈ Set.range (fun i => Q (X i)) := ⟨i, rfl⟩
    rw [hrange] at hmem
    rcases hmem with ⟨j, hs, hsign, hp⟩
    have hsq_val : Real.sqrt (1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    have hsq23 : Real.sqrt (1 - Real.sqrt (1 / 3) ^ 2) = Real.sqrt (2 / 3) := by
      rw [hsq_val]; norm_num
    have hsqn23 : Real.sqrt (1 - (-Real.sqrt (1 / 3)) ^ 2) = Real.sqrt (2 / 3) := by
      rw [neg_sq, hsq_val]; norm_num
    have hinv3 : Real.sqrt (1 / 3 : ℝ) = 1 / Real.sqrt 3 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    rcases hsign with rfl | rfl
    · refine ⟨⟨j.val, by omega⟩, ?_⟩
      have hlt : (⟨j.val, by omega⟩ : Fin 8).val < 4 := j.isLt
      have hj : (⟨j.val, by omega⟩ : Fin 8).val = j.val := rfl
      have hsp : squarePair (1/3) φ ⟨j.val, by omega⟩ =
          xyz (Real.sqrt (2/3) * Real.cos (j.val * (Real.pi/2)))
              (Real.sqrt (2/3) * Real.sin (j.val * (Real.pi/2))) (1 / Real.sqrt 3) := by
        simp only [squarePair, hlt, ↓reduceIte, polar]
        rw [hsq23, hinv3]
      have hpx : xyz (Real.sqrt (2/3) * Real.cos (j.val * (Real.pi/2)))
          (Real.sqrt (2/3) * Real.sin (j.val * (Real.pi/2))) (1 / Real.sqrt 3) = Q (X i) := by
        rw [hp]; simp
      rw [hsp, hpx, Q.symm_apply_apply]
    · refine ⟨⟨j.val + 4, by omega⟩, ?_⟩
      have hnlt : ¬(⟨j.val + 4, by omega⟩ : Fin 8).val < 4 := by dsimp; omega
      have hsub : (((⟨j.val + 4, by omega⟩ : Fin 8).val : ℝ) - 4) = (j.val : ℝ) := by
        dsimp; push_cast; ring
      have hsp : squarePair (1/3) φ ⟨j.val + 4, by omega⟩ =
          xyz (Real.sqrt (2/3) * Real.cos (j.val * (Real.pi/2) + φ))
              (Real.sqrt (2/3) * Real.sin (j.val * (Real.pi/2) + φ)) (-(1 / Real.sqrt 3)) := by
        simp only [squarePair, hnlt, ↓reduceIte]
        rw [hsub, add_comm ((j.val : ℝ) * (Real.pi/2)) φ, polar]
        rw [hsqn23, hinv3]
      have hpx : xyz (Real.sqrt (2/3) * Real.cos (j.val * (Real.pi/2) + φ))
          (Real.sqrt (2/3) * Real.sin (j.val * (Real.pi/2) + φ)) (-(1 / Real.sqrt 3)) = Q (X i) := by
        rw [hp]
        have hne : (-1 : ℝ) ≠ 1 := by norm_num
        have ha : (j.val : ℝ) * (Real.pi/2) + (if (-1 : ℝ) = 1 then 0 else φ) =
            (j.val : ℝ) * (Real.pi/2) + φ := by simp [hne]
        have hz : (-1 : ℝ) / Real.sqrt 3 = -(1 / Real.sqrt 3) := by ring
        rw [← ha, ← hz]
      rw [hsp, hpx, Q.symm_apply_apply]
  let f : Fin 8 → Fin 8 := fun i => Classical.choose (hreach i)
  have hf_spec (i : Fin 8) : Q.symm (squarePair (1/3) φ (f i)) = X i := Classical.choose_spec (hreach i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply hX.1
    rw [← hf_spec i, ← hf_spec j, hij]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective f hf_bij
  refine ⟨φ, hφ0, hφ1, (Sphere.shape_eq_iff X (squarePair (1/3) φ)).mpr ⟨Q.symm, σ, fun i => ?_⟩⟩
  exact (hf_spec i).symm


open Matrix Unitary
namespace M421Work

def del (i j : Fin 3) : ℝ := if i = j then (1 : ℝ) else 0

def matIp (B C : Form3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, B i j * C i j
def matTr (B : Form3) : ℝ := ∑ i : Fin 3, B i i
def matMul (B C : Form3) : Form3 := fun i j => ∑ k : Fin 3, B i k * C k j
def matSq (B : Form3) : Form3 := matMul B B
def M2 (X : Points 8) : Form3 := fun a b => ∑ i : Fin 8, X i a * X i b
def Smat (X : Points 8) : Form3 := fun a b => M2 X a b - (8/3 : ℝ) * del a b
def Umat (A : Form3) : Form3 := fun i j => matSq A i j - (1/3 : ℝ) * del i j

lemma del_symm : ∀ i j : Fin 3, del i j = del j i := by
  intro i j
  unfold del
  by_cases h : i = j <;> simp [h, eq_comm]

lemma matIp_comm (B C : Form3) : matIp B C = matIp C B := by
  unfold matIp
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma matIp_add_left (B C D : Form3) :
    matIp (fun i j => B i j + C i j) D = matIp B D + matIp C D := by
  unfold matIp
  simp only [add_mul, Finset.sum_add_distrib]

lemma matIp_smul_left (r : ℝ) (B D : Form3) :
    matIp (fun i j => r * B i j) D = r * matIp B D := by
  unfold matIp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma matIp_sub_left (B C D : Form3) :
    matIp (fun i j => B i j - C i j) D = matIp B D - matIp C D := by
  unfold matIp
  simp only [sub_mul, Finset.sum_sub_distrib]

lemma matIp_add_right (B C D : Form3) :
    matIp D (fun i j => B i j + C i j) = matIp D B + matIp D C := by
  rw [matIp_comm, matIp_add_left, matIp_comm D B, matIp_comm D C]

lemma matIp_smul_right (r : ℝ) (B D : Form3) :
    matIp D (fun i j => r * B i j) = r * matIp D B := by
  rw [matIp_comm, matIp_smul_left, matIp_comm B D]

lemma matIp_sub_right (B C D : Form3) :
    matIp D (fun i j => B i j - C i j) = matIp D B - matIp D C := by
  rw [matIp_comm, matIp_sub_left, matIp_comm B D, matIp_comm C D]

lemma matIp_del_del : matIp del del = 3 := by
  unfold matIp del
  simp only [Fin.sum_univ_three]
  norm_num

lemma matTr_del : matTr del = 3 := by
  unfold matTr del
  simp only [Fin.sum_univ_three]
  norm_num

lemma matIp_del (B : Form3) : matIp del B = matTr B := by
  unfold matIp matTr del
  simp only [Fin.sum_univ_three]
  norm_num

lemma matTr_smul (r : ℝ) (B : Form3) : matTr (fun i j => r * B i j) = r * matTr B := by
  unfold matTr
  rw [Finset.mul_sum]

lemma matTr_sub (B C : Form3) : matTr (fun i j => B i j - C i j) = matTr B - matTr C := by
  unfold matTr
  rw [← Finset.sum_sub_distrib]

lemma unit_norm_sq (x : E) : ∑ i : Fin 3, (x i)^2 = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

lemma sum_unit_norm_sq (X : Points 8) (hU : UnitPoints X) :
    ∑ i : Fin 8, ‖X i‖^2 = 8 := by
  have h : ∀ i : Fin 8, ‖X i‖^2 = (1 : ℝ) := by
    intro i
    rw [hU i]
    norm_num
  simp [h]

lemma M2_trace (X : Points 8) (hU : UnitPoints X) : matTr (M2 X) = 8 := by
  unfold matTr M2
  rw [Finset.sum_comm]
  calc ∑ i : Fin 8, ∑ a : Fin 3, X i a * X i a
      = ∑ i : Fin 8, ∑ a : Fin 3, (X i a)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = ∑ i : Fin 8, ‖X i‖^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [unit_norm_sq]
    _ = 8 := sum_unit_norm_sq X hU

lemma Smat_trace (X : Points 8) (hU : UnitPoints X) : matTr (Smat X) = 0 := by
  unfold matTr Smat
  have h : ∑ i : Fin 3, (M2 X i i - (8/3) * del i i) =
      (∑ i : Fin 3, M2 X i i) - (8/3) * (∑ i : Fin 3, del i i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [h]
  have hm : (∑ i : Fin 3, M2 X i i) = 8 := M2_trace X hU
  have hd : (∑ i : Fin 3, del i i) = 3 := by
    unfold del
    simp only [Fin.sum_univ_three]
    norm_num
  rw [hm, hd]
  norm_num

lemma frameError_eq_matIp_S (X : Points 8) :
    frameError X = matIp (Smat X) (Smat X) := by
  unfold frameError matIp Smat M2
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold del
  by_cases h : a = b <;> simp [h] <;> ring

lemma matTr_matSq (A : Form3) (hA : ∀ i j, A i j = A j i) :
    matTr (matSq A) = matIp A A := by
  unfold matTr matSq matMul matIp
  simp only [Fin.sum_univ_three]
  have hA10 : A 1 0 = A 0 1 := (hA 0 1).symm
  have hA20 : A 2 0 = A 0 2 := (hA 0 2).symm
  have hA21 : A 2 1 = A 1 2 := (hA 1 2).symm
  rw [hA10, hA20, hA21]

lemma matSq_symm (A : Form3) (hA : ∀ i j, A i j = A j i) :
    ∀ i j, matSq A i j = matSq A j i := by
  intro i j
  unfold matSq matMul
  apply Finset.sum_congr rfl
  intro k _
  rw [hA k j, hA i k]
  ring

lemma trace_four_traceless (A : Form3)
    (hA : ∀ i j, A i j = A j i) (htr : matTr A = 0) :
    matTr (matSq (matSq A)) = (1/2) * (matIp A A)^2 := by
  have htr' : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [matTr, Fin.sum_univ_three] using htr
  have hA10 : A 1 0 = A 0 1 := (hA 0 1).symm
  have hA20 : A 2 0 = A 0 2 := (hA 0 2).symm
  have hA21 : A 2 1 = A 1 2 := (hA 1 2).symm
  unfold matTr matSq matMul matIp
  simp only [Fin.sum_univ_three]
  rw [hA10, hA20, hA21]
  have hc : A 2 2 = -A 0 0 - A 1 1 := by linarith
  rw [hc]
  ring

lemma Umat_trace (A : Form3) (hA : ∀ i j, A i j = A j i)
    (hn : matIp A A = 1) : matTr (Umat A) = 0 := by
  unfold Umat
  rw [matTr_sub, matTr_smul, matTr_del, matTr_matSq A hA, hn]
  norm_num

lemma matIp_A2_del (A : Form3) (_hA : ∀ i j, A i j = A j i) :
    matIp (matSq A) del = matTr (matSq A) := by
  rw [matIp_comm]
  exact matIp_del (matSq A)

lemma matIp_A2_A2 (A : Form3) (hA : ∀ i j, A i j = A j i) :
    matIp (matSq A) (matSq A) = matTr (matSq (matSq A)) := by
  rw [matIp_comm]
  exact (matTr_matSq (matSq A) (matSq_symm A hA)).symm

lemma trA4_eq_half (A : Form3) (hA : ∀ i j, A i j = A j i)
    (htr : matTr A = 0) (hn : matIp A A = 1) :
    matTr (matSq (matSq A)) = 1/2 := by
  rw [trace_four_traceless A hA htr, hn]
  norm_num

lemma matIp_Umat_Umat (A : Form3) (hA : ∀ i j, A i j = A j i)
    (htr : matTr A = 0) (hn : matIp A A = 1) : matIp (Umat A) (Umat A) = 1/6 := by
  let c : ℝ := 1/3
  have hU : Umat A = fun i j => matSq A i j - c * del i j := rfl
  rw [hU]
  have h1 : matIp (fun i j => matSq A i j - c * del i j)
      (fun i j => matSq A i j - c * del i j) =
      matIp (matSq A) (matSq A) - c * matIp del (matSq A)
        - c * (matIp (matSq A) del - c * matIp del del) := by
    simp only [matIp_sub_left, matIp_smul_left, matIp_sub_right, matIp_smul_right]
  have hA2 : matIp (matSq A) (matSq A) = 1/2 := by
    rw [matIp_A2_A2 A hA, trA4_eq_half A hA htr hn]
  have hA2del : matIp (matSq A) del = 1 := by
    rw [matIp_A2_del A hA, matTr_matSq A hA, hn]
  have hdelA2 : matIp del (matSq A) = 1 := by
    rw [matIp_comm]
    exact hA2del
  rw [h1, hA2, hA2del, hdelA2, matIp_del_del]
  norm_num [c]

lemma sum_qact_norm_sq (X : Points 8) (A : Form3)
    (hA : ∀ i j, A i j = A j i) :
    ∑ k : Fin 8, ‖qact A (X k)‖^2 = matIp (M2 X) (matSq A) := by
  have hterm : ∀ k : Fin 8, ‖qact A (X k)‖^2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        A i j * A i l * X k j * X k l := by
    intro k
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j : Fin 3, A i j * X k j)^2 =
      ∑ j : Fin 3, ∑ l : Fin 3, A i j * A i l * X k j * X k l
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [hterm]
  unfold matIp M2 matSq matMul
  calc ∑ k : Fin 8, ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        A i j * A i l * X k j * X k l
      = ∑ i : Fin 3, ∑ k : Fin 8, ∑ j : Fin 3, ∑ l : Fin 3,
        A i j * A i l * X k j * X k l := by rw [Finset.sum_comm]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 8, ∑ l : Fin 3,
        A i j * A i l * X k j * X k l := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 8,
        A i j * A i l * X k j * X k l := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ i : Fin 3, ∑ l : Fin 3, ∑ k : Fin 8,
        A i j * A i l * X k j * X k l := by rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, ∑ k : Fin 8,
        A i j * A i l * X k j * X k l := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 8, ∑ i : Fin 3,
        A i j * A i l * X k j * X k l := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ l : Fin 3, (∑ k : Fin 8, X k j * X k l) *
        (∑ i : Fin 3, A j i * A i l) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hA j i]
        ring

lemma matIp_S_A2 (X : Points 8) (A : Form3)
    (hA : ∀ i j, A i j = A j i) (hn : matIp A A = 1) :
    matIp (Smat X) (matSq A) = matIp (M2 X) (matSq A) - 8/3 := by
  unfold Smat
  rw [matIp_sub_left, matIp_smul_left, matIp_comm del (matSq A), matIp_A2_del A hA,
      matTr_matSq A hA, hn]
  ring

lemma frameContraction_eq_matIp_S_A2 (X : Points 8) (A : Form3)
    (hA : ∀ i j, A i j = A j i) (hn : matIp A A = 1) :
    frameContraction X A = matIp (Smat X) (matSq A) := by
  unfold frameContraction
  rw [sum_qact_norm_sq X A hA, matIp_S_A2 X A hA hn]

lemma matIp_S_Umat (X : Points 8) (A : Form3)
    (hU : UnitPoints X) (hA : ∀ i j, A i j = A j i) (hn : matIp A A = 1) :
    matIp (Smat X) (Umat A) = frameContraction X A := by
  unfold Umat
  rw [matIp_sub_right, matIp_smul_right]
  have hSdel : matIp (Smat X) del = 0 := by
    rw [matIp_comm, matIp_del, Smat_trace X hU]
  rw [hSdel, frameContraction_eq_matIp_S_A2 X A hA hn]
  ring

lemma frameContraction_lower_bound (X : Points 8) (hU : UnitPoints X) (A : Form3)
    (hA : ∀ i j, A i j = A j i) (htr : matTr A = 0) (hn : matIp A A = 1) :
    -(Real.sqrt (frameError X) / Real.sqrt 6) ≤ frameContraction X A := by
  have hprod : matIp (Smat X) (Umat A) =
      ∑ p : Fin 3 × Fin 3, Smat X p.1 p.2 * Umat A p.1 p.2 := by
    unfold matIp
    rw [Fintype.sum_prod_type]
  have hSp : (∑ p : Fin 3 × Fin 3, (Smat X p.1 p.2)^2) = frameError X := by
    rw [frameError_eq_matIp_S]
    unfold matIp
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hUp : (∑ p : Fin 3 × Fin 3, (Umat A p.1 p.2)^2) = 1/6 := by
    have h := matIp_Umat_Umat A hA htr hn
    unfold matIp at h
    rw [Fintype.sum_prod_type]
    simpa [sq] using h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p : Fin 3 × Fin 3 => Smat X p.1 p.2)
    (fun p : Fin 3 × Fin 3 => Umat A p.1 p.2)
  have hCeq := matIp_S_Umat X A hU hA hn
  have hCsum : frameContraction X A =
      ∑ p : Fin 3 × Fin 3, Smat X p.1 p.2 * Umat A p.1 p.2 := by
    rw [← hCeq, hprod]
  rw [hSp, hUp] at hcs
  have hC2 : (frameContraction X A)^2 ≤ frameError X * (1/6) := by
    rw [hCsum]
    exact hcs
  have hfE : 0 ≤ frameError X := by
    rw [frameError_eq_matIp_S]
    unfold matIp
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  let t : ℝ := Real.sqrt (frameError X) / Real.sqrt 6
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht_sq : t^2 = frameError X / 6 := by
    dsimp [t]
    rw [div_pow, Real.sq_sqrt hfE, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hC2t : (frameContraction X A)^2 ≤ t^2 := by
    rw [ht_sq]
    nlinarith [hC2]
  exact (abs_le_of_sq_le_sq' hC2t ht_nonneg).1

end M421Work


namespace M421Aux

open M421Work

private lemma matrix_isHermitian_of_symm (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i j, A i j = A j i) : A.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  exact hs j i

private lemma trace_sq_eq_sum_eig (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, (hA.eigenvalues i)^2 := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := hA.eigenvectorUnitary
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hAu : A = U * D * star U := by
    simpa [U, D, conjStarAlgAut_apply] using hA.spectral_theorem
  have hcoe : star U * U = 1 := by
    dsimp [U]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h2 : (U * D * star U) * (U * D * star U) = U * (D * D) * star U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U (D * star U), hcoe, Matrix.one_mul]
  have htr : (U * (D * D) * star U).trace = (D * D).trace := by
    rw [Matrix.trace_mul_comm (U * (D * D)) (star U),
      ← Matrix.mul_assoc (star U) U (D * D), hcoe, Matrix.one_mul]
  calc (A * A).trace = ((U * (D * D) * star U)).trace := by rw [hAu, h2]
    _ = (D * D).trace := htr
    _ = ∑ i, (hA.eigenvalues i)^2 := by
      simp [D, Matrix.trace_diagonal, sq]

private lemma trace_cube_eq_sum_eig (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A.IsHermitian) :
    (A * A * A).trace = ∑ i, (hA.eigenvalues i)^3 := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := hA.eigenvectorUnitary
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hAu : A = U * D * star U := by
    simpa [U, D, conjStarAlgAut_apply] using hA.spectral_theorem
  have hcoe : star U * U = 1 := by
    dsimp [U]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h3 : (U * D * star U) * (U * D * star U) * (U * D * star U) =
      U * (D * D * D) * star U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U (D * star U), hcoe, Matrix.one_mul]
    rw [← Matrix.mul_assoc (star U) U (D * (D * star U)), hcoe, Matrix.one_mul]
  have htr : (U * (D * D * D) * star U).trace = (D * D * D).trace := by
    rw [Matrix.trace_mul_comm (U * (D * D * D)) (star U),
      ← Matrix.mul_assoc (star U) U (D * D * D), hcoe, Matrix.one_mul]
  calc (A * A * A).trace = ((U * (D * D * D) * star U)).trace := by
        rw [hAu]; exact congrArg Matrix.trace h3
    _ = (D * D * D).trace := htr
    _ = ∑ i, (hA.eigenvalues i)^3 := by
      simp [D, Matrix.trace_diagonal]
      ring

private lemma trace_mul_eq_matIp (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i j, A i j = A j i) :
    (A * A).trace = matIp (A : Form3) (A : Form3) := by
  simp [matIp, Matrix.trace, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [hs j i]

private lemma trace_cube_eq_matIp_sq (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i j, A i j = A j i) :
    (A * A * A).trace = matIp (A : Form3) (matSq (A : Form3)) := by
  simp [matIp, matSq, matMul, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  have h10 := hs 1 0
  have h20 := hs 2 0
  have h21 := hs 2 1
  rw [show A 1 0 = A 0 1 from h10, show A 2 0 = A 0 2 from h20,
      show A 2 1 = A 1 2 from h21]
  ring

private lemma qact_mulVec (A : Form3) (x : E) :
    qact A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
  ext a
  simp [qact, Matrix.mulVec, dotProduct]

private noncomputable def qactLin (A : Form3) : E →ₗ[ℝ] E where
  toFun := qact A
  map_add' x y := by
    ext a
    simp [qact, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext a
    simp only [qact, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring

private lemma qactLin_apply (A : Form3) (x : E) : qactLin A x = qact A x := rfl

private lemma eigenvector_action (A : Form3) (hA : Matrix.IsHermitian (A : Matrix (Fin 3) (Fin 3) ℝ))
    (j : Fin 3) :
    qact A (hA.eigenvectorBasis j) = (hA.eigenvalues j) • (hA.eigenvectorBasis j) := by
  ext a
  rw [qact_mulVec]
  have hm := congr_fun (hA.mulVec_eigenvectorBasis j) a
  simpa [Matrix.mulVec, dotProduct] using hm

private lemma spectral_double (A : Form3) (hs : ∀ i j, A i j = A j i)
    (htr : ∑ i : Fin 3, A i i = 0) (hn : matIp A A = 1)
    (hcubesq : (matIp A (matSq A))^2 = 1/6) :
    ∃ (e : E) (α : ℝ), ‖e‖ = 1 ∧ α^2 = 1/6 ∧
      qact A e = (-2*α) • e ∧ ∀ w : E, ⟪e,w⟫ = 0 → qact A w = α • w := by
  let hA : Matrix.IsHermitian (A : Matrix (Fin 3) (Fin 3) ℝ) :=
    matrix_isHermitian_of_symm (A : Matrix (Fin 3) (Fin 3) ℝ) hs
  let b := hA.eigenvectorBasis
  let lam := hA.eigenvalues
  have hsum : lam 0 + lam 1 + lam 2 = 0 := by
    have h := hA.trace_eq_sum_eigenvalues
    rw [Fin.sum_univ_three] at h
    have htr' : Matrix.trace (A : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
      simpa [Matrix.trace, Matrix.diag] using htr
    rw [htr'] at h
    have h' : hA.eigenvalues 0 + hA.eigenvalues 1 + hA.eigenvalues 2 = 0 := h.symm
    simpa [lam] using h'
  have hsq : lam 0^2 + lam 1^2 + lam 2^2 = 1 := by
    have h := trace_sq_eq_sum_eig (A : Matrix (Fin 3) (Fin 3) ℝ) hA
    rw [Fin.sum_univ_three] at h
    rw [trace_mul_eq_matIp (A : Matrix (Fin 3) (Fin 3) ℝ) hs, hn] at h
    have h' : hA.eigenvalues 0 ^ 2 + hA.eigenvalues 1 ^ 2 + hA.eigenvalues 2 ^ 2 = 1 := h.symm
    simpa [lam] using h'
  have hcube : (lam 0^3 + lam 1^3 + lam 2^3)^2 = 1/6 := by
    have h := trace_cube_eq_sum_eig (A : Matrix (Fin 3) (Fin 3) ℝ) hA
    rw [Fin.sum_univ_three] at h
    rw [trace_cube_eq_matIp_sq (A : Matrix (Fin 3) (Fin 3) ℝ) hs] at h
    have h' := congrArg (fun x => x^2) h
    rw [hcubesq] at h'
    simpa [lam] using h'.symm
  have hdisc : (lam 0 - lam 1)^2 * (lam 0 - lam 2)^2 * (lam 1 - lam 2)^2 = 0 := by
    have h2 : lam 2 = -lam 0 - lam 1 := by linarith
    have hpoly : (lam 0 - lam 1)^2 * (lam 0 - lam 2)^2 * (lam 1 - lam 2)^2 =
        (lam 0^2 + lam 1^2 + lam 2^2)^3 / 2 -
          3 * (lam 0^3 + lam 1^3 + lam 2^3)^2 := by
      rw [h2]; ring
    rw [hpoly, hsq, hcube]
    norm_num
  have hpair : lam 0 = lam 1 ∨ lam 0 = lam 2 ∨ lam 1 = lam 2 := by
    have hsqzero : (lam 0 - lam 1)^2 = 0 ∨ (lam 0 - lam 2)^2 = 0 ∨
        (lam 1 - lam 2)^2 = 0 := by
      rcases mul_eq_zero.mp hdisc with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    rcases hsqzero with h1 | h2 | h3
    · exact Or.inl (sub_eq_zero.mp (sq_eq_zero_iff.mp h1))
    · exact Or.inr (Or.inl (sub_eq_zero.mp (sq_eq_zero_iff.mp h2)))
    · exact Or.inr (Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp h3)))
  have build : ∀ (k : Fin 3) (α : ℝ), lam k = -2*α → α^2 = 1/6 →
      (∀ l : Fin 3, l ≠ k → lam l = α) →
      ∃ (e : E) (α : ℝ), ‖e‖ = 1 ∧ α^2 = 1/6 ∧
        qact A e = (-2*α) • e ∧
        ∀ w : E, ⟪e,w⟫ = 0 → qact A w = α • w := by
    intro k α hsingle hα2 hother
    refine ⟨b k, α, ?_, hα2, ?_, ?_⟩
    · simpa [b] using b.orthonormal.1 k
    · change qact A (hA.eigenvectorBasis k) =
        (-2 * α) • hA.eigenvectorBasis k
      rw [eigenvector_action A hA k]
      have hk : hA.eigenvalues k = -2 * α := by
        have hk' := hsingle
        dsimp [lam] at hk'
        exact hk'
      rw [hk]
    · intro w hw
      have hrepr : w = ∑ l : Fin 3, ⟪b l, w⟫ • b l := (b.sum_repr' w).symm
      have hck : ⟪b k, w⟫ = 0 := by simpa [b] using hw
      calc qact A w = qactLin A (∑ l : Fin 3, ⟪b l, w⟫ • b l) := by
            rw [← hrepr]; rfl
        _ = ∑ l : Fin 3, ⟪b l, w⟫ • qactLin A (b l) := by
              rw [map_sum]
              apply Finset.sum_congr rfl; intro l _
              exact map_smul (qactLin A) (⟪b l, w⟫) (b l)
        _ = ∑ l : Fin 3, ⟪b l, w⟫ • (lam l • b l) := by
              apply Finset.sum_congr rfl; intro l _
              have hq : qactLin A (b l) = lam l • b l := by
                rw [qactLin_apply]
                exact eigenvector_action A hA l
              rw [hq]
        _ = α • ∑ l : Fin 3, ⟪b l, w⟫ • b l := by
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl; intro l _
              by_cases hlk : l = k
              · subst hlk
                rw [hck, hsingle]
                simp
              · rw [hother l hlk]
                rw [smul_smul, smul_smul, mul_comm]
        _ = α • w := by rw [← hrepr]
  rcases hpair with h01 | h02 | h12
  · have hsingle : lam 2 = -2 * lam 0 := by linarith
    have hα2 : (lam 0)^2 = 1/6 := by
      rw [h01, hsingle] at hsq
      nlinarith
    refine build 2 (lam 0) hsingle hα2 ?_
    intro l hl; fin_cases l
    · rfl
    · exact h01.symm
    · exact (hl rfl).elim
  · have hsingle : lam 1 = -2 * lam 0 := by linarith
    have hα2 : (lam 0)^2 = 1/6 := by
      rw [h02, hsingle] at hsq
      nlinarith
    refine build 1 (lam 0) hsingle hα2 ?_
    intro l hl; fin_cases l
    · rfl
    · exact (hl rfl).elim
    · exact h02.symm
  · have hsingle : lam 0 = -2 * lam 1 := by linarith
    have hα2 : (lam 1)^2 = 1/6 := by
      rw [h12, hsingle] at hsq
      nlinarith
    refine build 0 (lam 1) hsingle hα2 ?_
    intro l hl; fin_cases l
    · exact (hl rfl).elim
    · rfl
    · exact h12.symm

end M421Aux

namespace M421Mom

open M421Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private def splitHead3 (k : ℕ) : (Fin (k + 1) → Fin 3) ≃ Fin 3 × (Fin k → Fin 3) where
  toFun f := (f 0, fun j => f j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext (Fin.cases rfl (fun _ => rfl))
  right_inv _ := Prod.ext rfl (funext (fun _ => rfl))

private lemma sum_prod_mul_eq_inner_pow (x y : E) :
    ∀ k : ℕ, ∑ a : Fin k → Fin 3, ∏ j : Fin k, (x (a j) * y (a j)) = ⟪x, y⟫ ^ k
  | 0 => by simp
  | k + 1 => by
      have hsplit :
          ∑ a : Fin (k + 1) → Fin 3, ∏ j : Fin (k + 1), (x (a j) * y (a j)) =
          ∑ p : Fin 3 × (Fin k → Fin 3),
            (x p.1 * y p.1) * ∏ j : Fin k, (x (p.2 j) * y (p.2 j)) := by
        refine Fintype.sum_equiv (splitHead3 k) _ _ fun f => ?_
        simpa [splitHead3] using Fin.prod_univ_succ (fun j : Fin (k + 1) => x (f j) * y (f j))
      rw [hsplit, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_prod_mul_eq_inner_pow x y k, ← inner_eq_sum_fin3 x y, pow_succ']

private lemma tensorSq_eq_cubeNorm (X : Points 8) :
    tensorSq X 3 = cubeNorm X := by
  unfold tensorSq cubeNorm dGram
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hprod :
      ∑ a : Fin 3 → Fin 3, (∏ j : Fin 3, X i (a j)) * (∏ j : Fin 3, X l (a j)) =
      ∑ a : Fin 3 → Fin 3, ∏ j : Fin 3, (X i (a j) * X l (a j)) :=
    Finset.sum_congr rfl fun a _ => (Finset.prod_mul_distrib).symm
  rw [hprod, sum_prod_mul_eq_inner_pow (X i) (X l) 3]

private def fin3Equiv : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 where
  toFun f := (f 0, f 1, f 2)
  invFun p := fun i => if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
  left_inv f := by
    funext i
    fin_cases i <;> simp
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    simp

private def T3 (X : Points 8) (a b c : Fin 3) : ℝ :=
  ∑ i : Fin 8, X i a * X i b * X i c

private def vc (X : Points 8) (c : Fin 3) : ℝ := ∑ i : Fin 8, X i c

private lemma cubeNorm_eq_T3 (X : Points 8) :
    cubeNorm X = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (T3 X a b c)^2 := by
  rw [← tensorSq_eq_cubeNorm]
  unfold tensorSq
  refine (Fintype.sum_equiv fin3Equiv
    (fun f : Fin 3 → Fin 3 => (∑ i : Fin 8, ∏ j : Fin 3, X i (f j)) ^ 2)
    (fun p : Fin 3 × Fin 3 × Fin 3 =>
      (∑ i : Fin 8, X i p.1 * X i p.2.1 * X i p.2.2) ^ 2) ?_).trans ?_
  · intro f
    simp [fin3Equiv, Fin.prod_univ_three]
  · simp only [Fintype.sum_prod_type]
    rfl

private lemma T3_swap12 (X : Points 8) (a b c : Fin 3) :
    T3 X a b c = T3 X b a c := by
  unfold T3
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma T3_swap23 (X : Points 8) (a b c : Fin 3) :
    T3 X a b c = T3 X a c b := by
  unfold T3
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma T3_swap13 (X : Points 8) (a b c : Fin 3) :
    T3 X a b c = T3 X c b a := by
  unfold T3
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma sum_coord_sq_unit (X : Points 8) (hU : UnitPoints X) (i : Fin 8) :
    ∑ a : Fin 3, X i a * X i a = 1 := by
  rw [← inner_eq_sum_fin3 (X i) (X i), real_inner_self_eq_norm_sq, hU i]
  norm_num

private lemma T3_trace (X : Points 8) (hU : UnitPoints X) (c : Fin 3) :
    ∑ a : Fin 3, T3 X a a c = vc X c := by
  unfold T3 vc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ a : Fin 3, X i a * X i a * X i c
      = (∑ a : Fin 3, X i a * X i a) * X i c := by rw [Finset.sum_mul]
    _ = 1 * X i c := by rw [sum_coord_sq_unit X hU i]
    _ = X i c := by ring

private lemma dot_delta12 (X : Points 8) (hU : UnitPoints X) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      T3 X a b c * (if a = b then vc X c else 0) = ∑ c : Fin 3, (vc X c)^2 := by
  calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        T3 X a b c * (if a = b then vc X c else 0)
      = ∑ a : Fin 3, ∑ c : Fin 3, T3 X a a c * vc X c := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          simp [show a ≠ b from fun h => hb h.symm]
        · intro ha; simp at ha
    _ = ∑ c : Fin 3, (∑ a : Fin 3, T3 X a a c) * vc X c := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.sum_mul]
    _ = ∑ c : Fin 3, (vc X c)^2 := by
        apply Finset.sum_congr rfl; intro c _
        rw [T3_trace X hU c]
        ring

private lemma dot_delta13 (X : Points 8) (hU : UnitPoints X) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      T3 X a b c * (if a = c then vc X b else 0) = ∑ b : Fin 3, (vc X b)^2 := by
  calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        T3 X a b c * (if a = c then vc X b else 0)
      = ∑ a : Fin 3, ∑ b : Fin 3, T3 X a b a * vc X b := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hc
          simp [show a ≠ c from fun h => hc h.symm]
        · intro ha; simp at ha
    _ = ∑ b : Fin 3, ∑ a : Fin 3, T3 X a b a * vc X b := by rw [Finset.sum_comm]
    _ = ∑ b : Fin 3, (∑ a : Fin 3, T3 X a a b) * vc X b := by
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [T3_swap23, T3_swap12]
    _ = ∑ b : Fin 3, (vc X b)^2 := by
        apply Finset.sum_congr rfl; intro b _
        rw [T3_trace X hU b]
        ring

private lemma dot_delta23 (X : Points 8) (hU : UnitPoints X) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      T3 X a b c * (if b = c then vc X a else 0) = ∑ a : Fin 3, (vc X a)^2 := by
  calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        T3 X a b c * (if b = c then vc X a else 0)
      = ∑ a : Fin 3, ∑ b : Fin 3, T3 X a b b * vc X a := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hc
          simp [show b ≠ c from fun h => hc h.symm]
        · intro hb; simp at hb
    _ = ∑ a : Fin 3, (∑ b : Fin 3, T3 X a b b) * vc X a := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_mul]
    _ = ∑ a : Fin 3, (vc X a)^2 := by
        apply Finset.sum_congr rfl; intro a _
        have ht : (∑ b : Fin 3, T3 X a b b) = vc X a := by
          calc ∑ b : Fin 3, T3 X a b b = ∑ b : Fin 3, T3 X b b a := by
                apply Finset.sum_congr rfl; intro b _
                rw [T3_swap12, T3_swap23]
           _ = vc X a := T3_trace X hU a
        rw [ht]
        ring

private lemma dot_C_formula (X : Points 8) (hU : UnitPoints X) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      T3 X a b c * ((if a = b then vc X c else 0) +
        (if a = c then vc X b else 0) + (if b = c then vc X a else 0)) =
      3 * ∑ c : Fin 3, (vc X c)^2 := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [dot_delta12 X hU, dot_delta13 X hU, dot_delta23 X hU]
  ring

private def C3 (X : Points 8) (a b c : Fin 3) : ℝ :=
  (if a = b then vc X c else 0) +
    (if a = c then vc X b else 0) + (if b = c then vc X a else 0)

private lemma C3_norm_sq (X : Points 8) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (C3 X a b c)^2 =
      15 * ∑ c : Fin 3, (vc X c)^2 := by
  unfold C3
  simp only [Fin.sum_univ_three]
  simp
  ring

private lemma s_eq_vc_sq (X : Points 8) :
    ‖∑ i : Fin 8, X i‖^2 = ∑ c : Fin 3, (vc X c)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro c _
  congr 1

private lemma traceFree3Sq_eq_sos (X : Points 8) (hU : UnitPoints X) :
    traceFree3Sq X =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (T3 X a b c - (1/5) * C3 X a b c)^2 := by
  have hdot : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      T3 X a b c * C3 X a b c) = 3 * ∑ c : Fin 3, (vc X c)^2 := by
    unfold C3
    exact dot_C_formula X hU
  have hC := C3_norm_sq X
  have hcube := cubeNorm_eq_T3 X
  have hs := s_eq_vc_sq X
  have hexp : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      (T3 X a b c - (1/5) * C3 X a b c)^2) =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (T3 X a b c)^2)
        - (2/5) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            T3 X a b c * C3 X a b c)
        + (1/25) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (C3 X a b c)^2) := by
    have hterm : ∀ a b c : Fin 3,
        (T3 X a b c - (1/5) * C3 X a b c)^2 =
        (T3 X a b c)^2 - (2/5) * (T3 X a b c * C3 X a b c)
          + (1/25) * (C3 X a b c)^2 := by
      intro a b c; ring
    simp_rw [hterm]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [← Finset.mul_sum]
  rw [hexp, hdot, hC]
  unfold traceFree3Sq
  rw [← hcube, hs]
  ring

private lemma traceFree3Sq_nonneg (X : Points 8) (hU : UnitPoints X) :
    0 ≤ traceFree3Sq X := by
  rw [traceFree3Sq_eq_sos X hU]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => sq_nonneg _


private lemma frameError_nonneg (X : Points 8) : 0 ≤ frameError X := by
  unfold frameError
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _


private lemma sqrt2_gt : (14142/10000 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt2_lt : Real.sqrt 2 < (14143/10000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma sqrt6_gt : (2449/1000 : ℝ) < Real.sqrt 6 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt6_lt : Real.sqrt 6 < (2450/1000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma b_bounds :
    (706/1000 : ℝ) < Real.sqrt 96 * (1/3 - sqMin) ∧
    Real.sqrt 96 * (1/3 - sqMin) < 707/1000 := by
  have h2lo := sqrt2_gt
  have h2hi := sqrt2_lt
  have hden_pos : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  have hsqMin_gt : (5000/19143 : ℝ) < sqMin := by
    unfold sqMin
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hsqMin_lt : sqMin < (2500/9571 : ℝ) := by
    unfold sqMin
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have hq_gt : (2071/28713 : ℝ) < 1/3 - sqMin := by linarith
  have hq_lt : 1/3 - sqMin < (1381/19143 : ℝ) := by linarith
  have hq_lo_pos : (0 : ℝ) < 2071/28713 := by norm_num
  have hq_pos : 0 < 1/3 - sqMin := lt_trans hq_lo_pos hq_gt
  have hsq_lo : (2071/28713 : ℝ)^2 < (1/3 - sqMin)^2 := by
    have h := mul_pos (sub_pos.mpr hq_gt) (add_pos hq_pos (by norm_num : (0:ℝ) < 2071/28713))
    nlinarith [h]
  have hsq_hi : (1/3 - sqMin)^2 < (1381/19143 : ℝ)^2 := by
    have hq_hi_pos : (0 : ℝ) < 1381/19143 := by norm_num
    have h := mul_pos (sub_pos.mpr hq_lt) (add_pos hq_hi_pos hq_pos)
    nlinarith [h]
  have h96 : 0 ≤ (96 : ℝ) := by norm_num
  have hb2_lo : (706/1000 : ℝ)^2 < (Real.sqrt 96 * (1/3 - sqMin))^2 := by
    rw [mul_pow, Real.sq_sqrt h96]
    have h1 : (706/1000 : ℝ)^2 < 96 * (2071/28713 : ℝ)^2 := by norm_num
    nlinarith
  have hb2_hi : (Real.sqrt 96 * (1/3 - sqMin))^2 < (707/1000 : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt h96]
    have h1 : 96 * (1381/19143 : ℝ)^2 < (707/1000 : ℝ)^2 := by norm_num
    nlinarith
  have hb_nonneg : 0 ≤ Real.sqrt 96 * (1/3 - sqMin) := by positivity
  constructor
  · have := (sq_lt_sq).mp hb2_lo
    rw [abs_of_nonneg hb_nonneg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 706/1000)] at this
    exact this
  · have := (sq_lt_sq).mp hb2_hi
    rw [abs_of_nonneg hb_nonneg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 707/1000)] at this
    exact this

private lemma c_bounds :
    (0 : ℝ) < 4/(7*Real.sqrt 6) ∧
    (233/1000 : ℝ) < 4/(7*Real.sqrt 6) ∧
    4/(7*Real.sqrt 6) < 234/1000 := by
  have h6lo := sqrt6_gt
  have h6hi := sqrt6_lt
  have h6pos : 0 < Real.sqrt 6 := by linarith
  have hden : 0 < 7 * Real.sqrt 6 := by positivity
  have hcpos : 0 < 4/(7*Real.sqrt 6) := by positivity
  have hclt : 4/(7*Real.sqrt 6) < 234/1000 := by
    rw [div_lt_iff₀ hden]
    nlinarith
  have hcgt : (233/1000 : ℝ) < 4/(7*Real.sqrt 6) := by
    rw [lt_div_iff₀ hden]
    nlinarith
  exact ⟨hcpos, hcgt, hclt⟩

private lemma frameA_le_16_15 {g : ℝ} (hg0 : 0 ≤ g) :
    frameA g ≤ 16/15 := by
  have hc := c_bounds.1
  have hcg : 0 ≤ (4/(7*Real.sqrt 6))*g := mul_nonneg (le_of_lt hc) hg0
  have hg2 : 0 ≤ g^2 := sq_nonneg g
  unfold frameA
  have heq : 4 * g / (7 * Real.sqrt 6) = (4/(7*Real.sqrt 6))*g := by ring
  rw [heq]
  linarith

private lemma frameA_pos_le_14 {g : ℝ} (hg0 : 0 ≤ g) (hg14 : g ≤ 14/10) :
    0 < frameA g := by
  obtain ⟨hcpos, hcgt, hclt⟩ := c_bounds
  have hcg_le : (4/(7*Real.sqrt 6))*g ≤ (234/1000)*g :=
    mul_le_mul_of_nonneg_right (le_of_lt hclt) hg0
  have hcg_le2 : (234/1000)*g ≤ (234/1000)*(14/10) :=
    mul_le_mul_of_nonneg_left hg14 (by norm_num)
  have hg2 : g^2 ≤ (14/10)^2 := by
    have h := mul_nonneg hg0 (sub_nonneg.mpr hg14)
    nlinarith [h]
  unfold frameA
  have heq : 4 * g / (7 * Real.sqrt 6) = (4/(7*Real.sqrt 6))*g := by ring
  rw [heq]
  norm_num at hg2 ⊢
  nlinarith

private lemma frameA_b_pos_and_lt_084 {b : ℝ}
    (hb_lo : (706/1000 : ℝ) < b) (hb_hi : b < 707/1000) :
    0 < frameA b ∧ frameA b < 84/100 := by
  obtain ⟨hcpos, hcgt, hclt⟩ := c_bounds
  have hbpos : 0 < b := by linarith
  have hb2_lo : (706/1000 : ℝ)^2 < b^2 := by
    have h := mul_pos (sub_pos.mpr hb_lo) (add_pos hbpos (by norm_num : (0:ℝ) < 706/1000))
    nlinarith [h]
  have hb2_hi : b^2 < (707/1000 : ℝ)^2 := by
    have h := mul_pos (sub_pos.mpr hb_hi) (add_pos (by norm_num : (0:ℝ) < 707/1000) hbpos)
    nlinarith [h]
  have hcb_lt : (4/(7*Real.sqrt 6))*b < (234/1000)*b :=
    mul_lt_mul_of_pos_right hclt hbpos
  have hcb_gt : (233/1000)*b < (4/(7*Real.sqrt 6))*b :=
    mul_lt_mul_of_pos_right hcgt hbpos
  have hcb_lt2 : (234/1000)*b < (234/1000)*(707/1000) :=
    mul_lt_mul_of_pos_left hb_hi (by norm_num)
  have hcb_gt2 : (233/1000)*(706/1000) < (233/1000)*b :=
    mul_lt_mul_of_pos_left hb_lo (by norm_num)
  unfold frameA
  have heq : 4 * b / (7 * Real.sqrt 6) = (4/(7*Real.sqrt 6))*b := by ring
  rw [heq]
  constructor <;> norm_num at hb2_lo hb2_hi ⊢ <;> nlinarith

private lemma frameA_diff_bound {g b : ℝ}
    (hb_lo : (706/1000 : ℝ) < b) (hbg : b < g) :
    frameA b - frameA g ≤ (293/1000) * (g^2 - b^2) := by
  obtain ⟨hcpos, hcgt, hclt⟩ := c_bounds
  have hgb : (1412/1000 : ℝ) < g + b := by linarith
  have hc_lt : 4/(7*Real.sqrt 6) < (21/125)*(g+b) := by
    have h1 : (21/125)*(1412/1000) < (21/125)*(g+b) :=
      mul_lt_mul_of_pos_left hgb (by norm_num)
    have h2 : 4/(7*Real.sqrt 6) < (21/125)*(1412/1000) := by
      have := hclt
      norm_num at this ⊢
      linarith
    linarith
  have hdiffpos : 0 < g - b := sub_pos.mpr hbg
  have hprod := mul_le_mul_of_nonneg_left (le_of_lt hc_lt) (le_of_lt hdiffpos)
  have hδ : (g - b)*(g + b) = g^2 - b^2 := by ring
  have heq : frameA b - frameA g =
      (g - b)*(4/(7*Real.sqrt 6)) + (g^2 - b^2)/8 := by
    unfold frameA
    ring
  rw [heq]
  have hprod2 : (g - b)*(4/(7*Real.sqrt 6)) ≤ (21/125)*(g^2 - b^2) := by
    calc (g - b)*(4/(7*Real.sqrt 6)) ≤ (g - b)*((21/125)*(g+b)) := hprod
      _ = (21/125)*((g-b)*(g+b)) := by ring
      _ = (21/125)*(g^2-b^2) := by rw [hδ]
  have hcoef : (21/125 : ℝ) + 1/8 ≤ 293/1000 := by norm_num
  nlinarith [hprod2, hcoef, hδ]


private lemma sqrt_two_thirds_lt : Real.sqrt (2/3 : ℝ) < 817/1000 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

end M421Mom




namespace M421Geom

def stdBasis (k : Fin 3) : E :=
  WithLp.toLp 2 fun j : Fin 3 => if j = k then (1 : ℝ) else 0

lemma inner_stdBasis (x : E) (k : Fin 3) : inner ℝ x (stdBasis k) = x.ofLp k := by
  rw [PiLp.inner_apply]
  fin_cases k <;> simp [stdBasis]

lemma norm_stdBasis (k : Fin 3) : ‖stdBasis k‖ = 1 := by
  have hsq : ‖stdBasis k‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_stdBasis]
    fin_cases k <;> simp [stdBasis]
  nlinarith [norm_nonneg (stdBasis k)]

lemma thirdZero_of_orth {X : Points 8} (Q : O) (hT : thirdZero X) :
    thirdZero (fun i => Q (X i)) := by
  intro a b c
  let u := Q.symm (stdBasis a)
  let v := Q.symm (stdBasis b)
  let w := Q.symm (stdBasis c)
  have hexpand : ∀ (z : E) (x : E), inner ℝ x z = ∑ p : Fin 3, z.ofLp p * x.ofLp p := by
    intro z x
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
  have hterm : ∀ i : Fin 8, (Q (X i)).ofLp a * (Q (X i)).ofLp b * (Q (X i)).ofLp c =
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
        u.ofLp p * v.ofLp q * w.ofLp r * ((X i).ofLp p * (X i).ofLp q * (X i).ofLp r) := by
    intro i
    have ha : (Q (X i)).ofLp a = inner ℝ (X i) u := by
      rw [← inner_stdBasis (Q (X i)) a]
      simpa [u] using (Q.symm.inner_map_map (Q (X i)) (stdBasis a)).symm
    have hb : (Q (X i)).ofLp b = inner ℝ (X i) v := by
      rw [← inner_stdBasis (Q (X i)) b]
      simpa [v] using (Q.symm.inner_map_map (Q (X i)) (stdBasis b)).symm
    have hc : (Q (X i)).ofLp c = inner ℝ (X i) w := by
      rw [← inner_stdBasis (Q (X i)) c]
      simpa [w] using (Q.symm.inner_map_map (Q (X i)) (stdBasis c)).symm
    rw [ha, hb, hc, hexpand u (X i), hexpand v (X i), hexpand w (X i)]
    calc (∑ p : Fin 3, u.ofLp p * (X i).ofLp p) *
          (∑ q : Fin 3, v.ofLp q * (X i).ofLp q) *
          (∑ r : Fin 3, w.ofLp r * (X i).ofLp r)
        = (∑ p : Fin 3, ∑ q : Fin 3, u.ofLp p * v.ofLp q *
            ((X i).ofLp p * (X i).ofLp q)) *
          (∑ r : Fin 3, w.ofLp r * (X i).ofLp r) := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
            u.ofLp p * v.ofLp q * w.ofLp r *
              ((X i).ofLp p * (X i).ofLp q * (X i).ofLp r) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← Finset.mul_sum, hT p q r, mul_zero]

lemma orth_map_unit_to_z (e : E) (he : ‖e‖ = 1) : ∃ Q : O, Q e = stdBasis 2 := by
  let e2 := stdBasis 2
  by_cases h : e = e2
  · exact ⟨LinearIsometryEquiv.refl ℝ E, h⟩
  · let d := e - e2
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr h
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    let u := (‖d‖⁻¹) • d
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
    have hu_sq : inner ℝ u u = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    let R : O :=
      { toFun := fun x => x - (2 * inner ℝ x u) • u
        invFun := fun x => x - (2 * inner ℝ x u) • u
        left_inv := fun x => by
          dsimp only
          have hin : inner ℝ (x - (2 * inner ℝ x u) • u) u = -inner ℝ x u := by
            rw [inner_sub_left, real_inner_smul_left, hu_sq]
            ring
          rw [hin]
          simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
        right_inv := fun x => by
          dsimp only
          have hin : inner ℝ (x - (2 * inner ℝ x u) • u) u = -inner ℝ x u := by
            rw [inner_sub_left, real_inner_smul_left, hu_sq]
            ring
          rw [hin]
          simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
        map_add' := fun x y => by
          rw [inner_add_left]
          simp only [mul_add, add_smul]
          abel
        map_smul' := fun r x => by
          rw [real_inner_smul_left]
          simp only [RingHom.id_apply, smul_sub, smul_smul]
          congr 2; ring
        norm_map' := fun x => by
          let c : ℝ := 2 * inner ℝ x u
          have h1 : inner ℝ (c • u) (c • u) = c ^ 2 := by
            rw [real_inner_smul_left, real_inner_smul_right, hu_sq]
            ring
          have h2 : inner ℝ x (c • u) = c * inner ℝ x u := real_inner_smul_right x u c
          have h3 : inner ℝ (c • u) x = c * inner ℝ x u := by
            rw [real_inner_comm]
            exact h2
          have hsq : ‖x - c • u‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
            rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]
            dsimp [c]
            ring
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
    refine ⟨R, ?_⟩
    have hd_sq : ‖d‖ ^ 2 = 2 * inner ℝ e d := by
      have he2 : ‖e2‖ = 1 := norm_stdBasis 2
      have h1 : ‖d‖ ^ 2 = inner ℝ e e - 2 * inner ℝ e e2 + inner ℝ e2 e2 := by
        dsimp [d]
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm e2 e]
        ring
      have h2 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
      have h3 : inner ℝ e2 e2 = 1 := by rw [real_inner_self_eq_norm_sq, he2, one_pow]
      have h4 : inner ℝ e d = inner ℝ e e - inner ℝ e e2 := by dsimp [d]; rw [inner_sub_right]
      linarith only [h1, h2, h3, h4]
    have hcoeff : 2 * inner ℝ e u = ‖d‖ := by
      dsimp [u]
      rw [real_inner_smul_right]
      have : 2 * (‖d‖⁻¹ * inner ℝ e d) = ‖d‖⁻¹ * (2 * inner ℝ e d) := by ring
      rw [this, ← hd_sq, sq, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
    calc R e = e - (2 * inner ℝ e u) • u := rfl
      _ = e - ‖d‖ • ((‖d‖⁻¹) • d) := by rw [hcoeff]
      _ = e - d := by rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      _ = e2 := sub_sub_cancel e e2



lemma design3_of_orth {X : Points 8} (Q : O) (hd3 : Design3 X) :
    Design3 (fun i => Q (X i)) := by
  have hexpand : ∀ (u : E) (x : E), inner ℝ x u = ∑ p : Fin 3, u.ofLp p * x.ofLp p := by
    intro u x
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · calc ∑ i : Fin 8, Q (X i) = Q (∑ i : Fin 8, X i) := (map_sum Q _ _).symm
      _ = Q 0 := by rw [hd3.1.1]
      _ = 0 := Q.map_zero
  · intro a b
    let u := Q.symm (stdBasis a)
    let v := Q.symm (stdBasis b)
    have hterm : ∀ i : Fin 8, (Q (X i)).ofLp a * (Q (X i)).ofLp b =
        ∑ p : Fin 3, ∑ q : Fin 3, u.ofLp p * v.ofLp q * ((X i).ofLp p * (X i).ofLp q) := by
      intro i
      have ha : (Q (X i)).ofLp a = inner ℝ (X i) u := by
        rw [← inner_stdBasis (Q (X i)) a]
        simpa [u] using (Q.symm.inner_map_map (Q (X i)) (stdBasis a)).symm
      have hb : (Q (X i)).ofLp b = inner ℝ (X i) v := by
        rw [← inner_stdBasis (Q (X i)) b]
        simpa [v] using (Q.symm.inner_map_map (Q (X i)) (stdBasis b)).symm
      rw [ha, hb, hexpand u (X i), hexpand v (X i), Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    calc ∑ p : Fin 3, ∑ i : Fin 8, ∑ q : Fin 3,
          u.ofLp p * v.ofLp q * ((X i).ofLp p * (X i).ofLp q)
        = ∑ p : Fin 3, ∑ q : Fin 3,
            u.ofLp p * v.ofLp q * (∑ i : Fin 8, (X i).ofLp p * (X i).ofLp q) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ p : Fin 3, ∑ q : Fin 3,
            u.ofLp p * v.ofLp q * (if p = q then (8 : ℝ) / 3 else 0) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [hd3.1.2 p q]
      _ = (8 / 3 : ℝ) * ∑ p : Fin 3, u.ofLp p * v.ofLp p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          fin_cases p <;> simp <;> ring
      _ = (8 / 3 : ℝ) * inner ℝ u v := by
          congr 1
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [RCLike.inner_apply, conj_trivial, mul_comm]
      _ = (8 / 3 : ℝ) * inner ℝ (stdBasis a) (stdBasis b) := by
          congr 1
          exact Q.symm.inner_map_map (stdBasis a) (stdBasis b)
      _ = if a = b then 8 / 3 else 0 := by
          rw [PiLp.inner_apply]
          fin_cases a <;> fin_cases b <;>
            simp [stdBasis, RCLike.inner_apply]
  · intro a b c
    let u := Q.symm (stdBasis a)
    let v := Q.symm (stdBasis b)
    let w := Q.symm (stdBasis c)
    have hterm : ∀ i : Fin 8, (Q (X i)).ofLp a * (Q (X i)).ofLp b * (Q (X i)).ofLp c =
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
          u.ofLp p * v.ofLp q * w.ofLp r * ((X i).ofLp p * (X i).ofLp q * (X i).ofLp r) := by
      intro i
      have ha : (Q (X i)).ofLp a = inner ℝ (X i) u := by
        rw [← inner_stdBasis (Q (X i)) a]
        simpa [u] using (Q.symm.inner_map_map (Q (X i)) (stdBasis a)).symm
      have hb : (Q (X i)).ofLp b = inner ℝ (X i) v := by
        rw [← inner_stdBasis (Q (X i)) b]
        simpa [v] using (Q.symm.inner_map_map (Q (X i)) (stdBasis b)).symm
      have hc : (Q (X i)).ofLp c = inner ℝ (X i) w := by
        rw [← inner_stdBasis (Q (X i)) c]
        simpa [w] using (Q.symm.inner_map_map (Q (X i)) (stdBasis c)).symm
      rw [ha, hb, hc, hexpand u (X i), hexpand v (X i), hexpand w (X i)]
      calc (∑ p : Fin 3, u.ofLp p * (X i).ofLp p) * (∑ q : Fin 3, v.ofLp q * (X i).ofLp q) *
            (∑ r : Fin 3, w.ofLp r * (X i).ofLp r)
          = (∑ p : Fin 3, ∑ q : Fin 3, u.ofLp p * v.ofLp q * ((X i).ofLp p * (X i).ofLp q)) *
              (∑ r : Fin 3, w.ofLp r * (X i).ofLp r) := by
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
        _ = ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
              u.ofLp p * v.ofLp q * w.ofLp r * ((X i).ofLp p * (X i).ofLp q * (X i).ofLp r) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.mul_sum, hd3.2 p q r, mul_zero]



lemma shape_eq_of_orth {X : Points 8} (Q : O) :
    shape X = shape (fun i => Q (X i)) := by
  rw [shape_eq_iff]
  exact ⟨Q.symm, Equiv.refl _, fun i => by simp⟩

lemma shape_squarePair_of_orth_conditions
    (hM326 : M326) (X : Points 8) (Q : O) (h : ℝ)
    (hX : Configuration X)
    (hh0 : 0 < h) (hh1 : h < 1)
    (hcent : Centered (fun i => Q (X i)))
    (hthird : thirdZero (fun i => Q (X i)))
    (hz : ∀ i, (Q (X i)) 2 ^ 2 = h)
    (hoff : ∀ a b : Fin 3, a ≠ b → ∑ i, (Q (X i)) a * (Q (X i)) b = 0)
    (heq : (∑ i, (Q (X i)) 0 ^ 2) = ∑ i, (Q (X i)) 1 ^ 2) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi/4 ∧ shape X = shape (squarePair h θ) := by
  let Y : Points 8 := fun i => Q (X i)
  have hY : Configuration Y := by
    refine ⟨fun i j hij => hX.1 ?_, fun i => ?_⟩
    · apply Q.injective
      exact hij
    · dsimp [Y]
      rw [Q.norm_map, hX.2 i]
  rcases hM326 Y h hY hh0 hh1 hcent hthird hz hoff heq with ⟨θ, hθ0, hθ1, hshape⟩
  refine ⟨θ, hθ0, hθ1, ?_⟩
  calc shape X = shape Y := shape_eq_of_orth Q
    _ = shape (squarePair h θ) := hshape


end M421Geom

namespace M421Eq
open M421Work M421Aux M421Mom

private lemma sum_eq_zero_of_norm_sq_zero (V : E) (h : ‖V‖ ^ 2 = 0) : V = 0 := by
  have hnorm : ‖V‖ = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num : (2:ℕ) ≠ 0) |>.mp h
    exact this
  exact norm_eq_zero.mp hnorm

private lemma thirdZero_of_traceFree_zero (X : Points 8) (hU : UnitPoints X)
    (hs : ‖∑ i : Fin 8, X i‖ ^ 2 = 0) (hr : traceFree3Sq X = 0) :
    thirdZero X := by
  have hSX : (∑ i : Fin 8, X i) = 0 := sum_eq_zero_of_norm_sq_zero _ hs
  have hv : ∀ d : Fin 3, (∑ i : Fin 8, X i d) = 0 := by
    intro d
    have := congr_fun (congrArg WithLp.ofLp hSX) d
    simpa using this
  have hC3 : ∀ a b c : Fin 3, C3 X a b c = 0 := by
    intro a b c
    simp [C3, vc, hv]
  have hSOS := traceFree3Sq_eq_sos X hU
  rw [hr] at hSOS
  have hterm0 : ∀ a b c : Fin 3, (T3 X a b c - (1/5 : ℝ) * C3 X a b c) ^ 2 = 0 := by
    intro a b c
    have hnn1 : ∀ a : Fin 3, 0 ≤ ∑ b : Fin 3, ∑ c : Fin 3,
        (T3 X a b c - (1/5 : ℝ) * C3 X a b c) ^ 2 :=
      fun a => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => sq_nonneg _
    have hnn2 : ∀ a b : Fin 3, 0 ≤ ∑ c : Fin 3,
        (T3 X a b c - (1/5 : ℝ) * C3 X a b c) ^ 2 :=
      fun a b => Finset.sum_nonneg fun c _ => sq_nonneg _
    have hSOSsymm : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (T3 X a b c - (1/5 : ℝ) * C3 X a b c) ^ 2) = 0 := hSOS.symm
    have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hnn1 a)).mp hSOSsymm
    have ha := houter a (Finset.mem_univ a)
    have hmid := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnn2 a b)).mp ha
    have hbc := hmid b (Finset.mem_univ b)
    have hfin := (Finset.sum_eq_zero_iff_of_nonneg
      (fun c _ => sq_nonneg (T3 X a b c - (1/5 : ℝ) * C3 X a b c))).mp hbc
    exact hfin c (Finset.mem_univ c)
  intro a b c
  have ht := hterm0 a b c
  have hz : T3 X a b c = 0 := by
    have hsub : T3 X a b c - (1/5 : ℝ) * C3 X a b c = 0 := sq_eq_zero_iff.mp ht
    rw [hC3 a b c] at hsub
    linarith
  simpa [thirdZero, T3] using hz

private lemma sum_inner_X' (X : Points 8) (b : E) :
    (∑ i : Fin 8, ⟪X i, b⟫) = ⟪∑ i : Fin 8, X i, b⟫ := by
  rw [sum_inner]

private lemma sum_quad_vals_eq_matIp_S' (X : Points 8) (A : Form3)
    (hAsym : ∀ i j, A i j = A j i) (hAtr : ∑ i : Fin 3, A i i = 0) :
    (∑ i : Fin 8, ⟪X i, qact A (X i)⟫) = matIp A (Smat X) := by
  have hqapp : ∀ (x : E) (a : Fin 3), qact A x a = ∑ b : Fin 3, A a b * x b := by
    intro x a; simp [qact]
  have hinner : ∀ i : Fin 8, ⟪X i, qact A (X i)⟫ =
      ∑ a : Fin 3, ∑ b : Fin 3, A a b * X i a * X i b := by
    intro i
    rw [inner_eq_sum_fin3]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hqapp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hinner]
  have hswap : (∑ i : Fin 8, ∑ a : Fin 3, ∑ b : Fin 3, A a b * X i a * X i b) =
      ∑ a : Fin 3, ∑ b : Fin 3, A a b * (∑ i : Fin 8, X i a * X i b) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    ring
  rw [hswap]
  have hsumA : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [Fin.sum_univ_three] using hAtr
  have h10 := hAsym 1 0
  have h20 := hAsym 2 0
  have h21 := hAsym 2 1
  simp [Smat, M2, matIp, del, Fin.sum_univ_three, h10, h20, h21]
  ring_nf
  nlinarith [hsumA]


private lemma affine_constant_of_thirdZero (X : Points 8)
    (hSX : (∑ i : Fin 8, X i) = 0) (hthird : thirdZero X)
    (A : Form3) (hAff : affineForm8 X A) :
    ∃ μ : ℝ, (∀ i, ⟪X i, qact A (X i)⟫ = μ) ∧
      quadEnergy X A = 8 * μ^2 := by
  obtain ⟨⟨hAsym, hAtr⟩, hNormSum, b, c0, hvals⟩ := hAff
  let u : Fin 8 → ℝ := fun i => ⟪X i, qact A (X i)⟫
  let μ : ℝ := (∑ i : Fin 8, u i) / 8
  have hv : ∀ d : Fin 3, (∑ i : Fin 8, X i d) = 0 := by
    intro d
    have := congr_fun (congrArg WithLp.ofLp hSX) d
    simpa using this
  have hmean : μ = c0 := by
    have hsumu : (∑ i : Fin 8, u i) = 8 * c0 := by
      dsimp [u]
      simp_rw [hvals]
      rw [Finset.sum_add_distrib, sum_inner_X', hSX]
      simp
    dsimp [μ]
    rw [hsumu]
    ring
  have huc : ∀ i : Fin 8, u i - μ = ⟪X i, b⟫ := by
    intro i
    dsimp [u]
    rw [hmean, hvals i]
    ring
  have hqapp : ∀ (x : E) (a : Fin 3), qact A x a = ∑ j : Fin 3, A a j * x j := by
    intro x a; simp [qact]
  have hu_coord : ∀ i : Fin 8, u i =
      ∑ a : Fin 3, ∑ j : Fin 3, A a j * X i a * X i j := by
    intro i
    dsimp [u]
    rw [M421Mom.inner_eq_sum_fin3]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hqapp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcoord : ∀ c : Fin 3, (∑ i : Fin 8, (u i - μ) * X i c) = 0 := by
    intro c
    calc (∑ i : Fin 8, (u i - μ) * X i c)
        = (∑ i : Fin 8, u i * X i c) - μ * (∑ i : Fin 8, X i c) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          ring
      _ = ∑ i : Fin 8, u i * X i c := by rw [hv c]; ring
      _ = ∑ i : Fin 8, (∑ a : Fin 3, ∑ j : Fin 3,
            A a j * X i a * X i j) * X i c := by
          apply Finset.sum_congr rfl; intro i _
          rw [hu_coord i]
      _ = ∑ a : Fin 3, ∑ j : Fin 3,
            A a j * (∑ i : Fin 8, X i a * X i j * X i c) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          ring
      _ = 0 := by
          apply Finset.sum_eq_zero; intro a _
          apply Finset.sum_eq_zero; intro j _
          rw [hthird a j c, mul_zero]
  have hres : (∑ i : Fin 8, (u i - μ)^2) = 0 := by
    have hinner : ∀ i : Fin 8, ⟪X i, b⟫ = ∑ c : Fin 3, X i c * b c := by
      intro i
      rw [M421Mom.inner_eq_sum_fin3]
    have h1 : (∑ i : Fin 8, (u i - μ)^2) =
        ∑ i : Fin 8, (u i - μ) * ⟪X i, b⟫ := by
      apply Finset.sum_congr rfl; intro i _
      rw [← huc i]
      ring
    rw [h1]
    simp_rw [hinner]
    calc (∑ i : Fin 8, (u i - μ) * ∑ c : Fin 3, X i c * b c)
        = ∑ c : Fin 3, (∑ i : Fin 8, (u i - μ) * X i c) * b c := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          ring
      _ = 0 := by simp [hcoord]
  have huconst : ∀ i : Fin 8, u i = μ := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (u j - μ))).mp hres i (Finset.mem_univ i)
    have := sq_eq_zero_iff.mp hi
    linarith
  refine ⟨μ, ?_, ?_⟩
  · intro i
    exact huconst i
  · change (∑ i : Fin 8, (u i)^2) = 8 * μ^2
    simp_rw [huconst]
    simp [sq]

private lemma smat_eq_of_contraction_eq (X : Points 8) (hU : UnitPoints X) (A : Form3)
    (hAsym : ∀ i j, A i j = A j i) (hAtr : ∑ i : Fin 3, A i i = 0)
    (hn : matIp A A = 1) (g : ℝ) (hg2 : g^2 = frameError X)
    (hC : frameContraction X A = -g / Real.sqrt 6) :
    ∀ i j : Fin 3, Smat X i j = -Real.sqrt 6 * g * Umat A i j := by
  let S := Smat X
  let U := Umat A
  let c : ℝ := -Real.sqrt 6 * g
  have hSS : matIp S S = g^2 := by
    rw [hg2]
    exact (M421Work.frameError_eq_matIp_S X).symm
  have hUU : matIp U U = 1/6 := matIp_Umat_Umat A hAsym hAtr hn
  have hSU : matIp S U = -g / Real.sqrt 6 := by
    dsimp [S, U]
    rw [matIp_S_Umat X A hU hAsym hn]
    exact hC
  have hsq : (∑ i : Fin 3, ∑ j : Fin 3, (S i j - c * U i j)^2) =
      matIp (fun i j => S i j - c * U i j) (fun i j => S i j - c * U i j) := by
    unfold matIp
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hexp : matIp (fun i j => S i j - c * U i j) (fun i j => S i j - c * U i j) =
      matIp S S - 2 * c * matIp S U + c^2 * matIp U U := by
    have h1 := matIp_sub_right S (fun i j => c * U i j) (fun i j => S i j - c * U i j)
    -- just unfold all
    unfold matIp
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hsqrt_sq : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 6 ≠ 0 := by positivity
  have hzero_val : matIp S S - 2 * c * matIp S U + c^2 * matIp U U = 0 := by
    rw [hSS, hUU, hSU]
    dsimp [c]
    field_simp [hsqrt_ne]
    ring_nf
    rw [hsqrt_sq]
    ring
  have hzero : (∑ i : Fin 3, ∑ j : Fin 3, (S i j - c * U i j)^2) = 0 := by
    rw [hsq, hexp, hzero_val]
  have hterm : ∀ i j : Fin 3, (S i j - c * U i j)^2 = 0 := by
    intro i j
    have houter := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (S i j - c * U i j))).mp hzero
    have hi := houter i (Finset.mem_univ i)
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (S i j - c * U i j))).mp hi
    exact hinner j (Finset.mem_univ j)
  intro i j
  have hsub : S i j - c * U i j = 0 := sq_eq_zero_iff.mp (hterm i j)
  have := sub_eq_zero.mp hsub
  simpa [S, U, c] using this

private lemma inner_eq_sum_coord' (x y : E) : ⟪x,y⟫ = ∑ a : Fin 3, x a * y a := by
  rw [inner_eq_sum_fin3]

private lemma sum_inner_inner_eq (X : Points 8) (v w : E) :
    (∑ i : Fin 8, ⟪X i, v⟫ * ⟪X i, w⟫) =
      (8/3 : ℝ) * ⟪v, w⟫ + ∑ a : Fin 3, ∑ b : Fin 3,
        v a * Smat X a b * w b := by
  have hterm : ∀ i : Fin 8, ⟪X i, v⟫ * ⟪X i, w⟫ =
      ∑ a : Fin 3, ∑ b : Fin 3, v a * (X i a * X i b) * w b := by
    intro i
    rw [inner_eq_sum_coord' (X i) v, inner_eq_sum_coord' (X i) w]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    ring
  simp_rw [hterm]
  calc (∑ i : Fin 8, ∑ a : Fin 3, ∑ b : Fin 3, v a * (X i a * X i b) * w b)
      = ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 8,
          v a * (X i a * X i b) * w b := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
    _ = ∑ a : Fin 3, ∑ b : Fin 3, v a * M2 X a b * w b := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        unfold M2
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = (8/3 : ℝ) * ⟪v, w⟫ + ∑ a : Fin 3, ∑ b : Fin 3,
          v a * Smat X a b * w b := by
        have hM2 : ∀ a b : Fin 3, M2 X a b =
            Smat X a b + (8/3 : ℝ) * del a b := by
          intro a b; unfold Smat; ring
        simp only [hM2, mul_add, add_mul, Finset.sum_add_distrib]
        have hdelta : (∑ a : Fin 3, ∑ b : Fin 3,
            v a * ((8/3 : ℝ) * del a b) * w b) = (8/3 : ℝ) * ⟪v, w⟫ := by
          rw [inner_eq_sum_coord' v w, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          simp [del, mul_assoc, mul_left_comm, mul_comm]
        rw [hdelta]
        ring

private lemma inner_qact_eq_matSq (A : Form3) (hAsym : ∀ i j, A i j = A j i)
    (v w : E) :
    ⟪qact A v, qact A w⟫ =
      ∑ a : Fin 3, ∑ b : Fin 3, v a * matSq A a b * w b := by
  have hq : ∀ (x : E) (a : Fin 3), qact A x a = ∑ b : Fin 3, A a b * x b := by
    intro x a; simp [qact]
  rw [inner_eq_sum_coord']
  calc (∑ a : Fin 3, qact A v a * qact A w a)
      = ∑ a : Fin 3, (∑ b : Fin 3, A a b * v b) *
          (∑ c : Fin 3, A a c * w c) := by
        apply Finset.sum_congr rfl; intro a _
        rw [hq, hq]
    _ = ∑ b : Fin 3, ∑ c : Fin 3, v b * (∑ a : Fin 3, A a b * A a c) * w c := by
        have hstep1 : (∑ a : Fin 3, (∑ b : Fin 3, A a b * v b) *
            (∑ c : Fin 3, A a c * w c)) =
            ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
              (A a b * v b) * (A a c * w c) := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum]
        rw [hstep1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        ring
    _ = ∑ b : Fin 3, ∑ c : Fin 3, v b * matSq A b c * w c := by
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro c _
        congr 2
        unfold matSq matMul
        apply Finset.sum_congr rfl; intro a _
        rw [hAsym a b]

private lemma sum_inner_inner_of_eigen (X : Points 8) (A : Form3)
    (hU : UnitPoints X) (hAsym : ∀ i j, A i j = A j i)
    (hAtr : ∑ i : Fin 3, A i i = 0)
    (g : ℝ) (hS : ∀ i j : Fin 3, Smat X i j = -Real.sqrt 6 * g * Umat A i j)
    (v w : E) (lv lw : ℝ)
    (hv : qact A v = lv • v) (hw : qact A w = lw • w) :
    (∑ i : Fin 8, ⟪X i, v⟫ * ⟪X i, w⟫) =
      (8/3 - Real.sqrt 6 * g * (lv * lw - 1/3)) * ⟪v, w⟫ := by
  rw [sum_inner_inner_eq]
  have hSU : (∑ a : Fin 3, ∑ b : Fin 3, v a * Smat X a b * w b) =
      -Real.sqrt 6 * g * (∑ a : Fin 3, ∑ b : Fin 3,
        v a * Umat A a b * w b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [hS a b]
    ring
  have hUmat : (∑ a : Fin 3, ∑ b : Fin 3, v a * Umat A a b * w b) =
      ⟪qact A v, qact A w⟫ - (1/3 : ℝ) * ⟪v, w⟫ := by
    have hdelta : (∑ a : Fin 3, ∑ b : Fin 3,
        v a * ((1/3 : ℝ) * del a b) * w b) = (1/3 : ℝ) * ⟪v, w⟫ := by
      rw [inner_eq_sum_coord' v w, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      simp [del, mul_assoc, mul_left_comm, mul_comm]
    have hsplit : (∑ a : Fin 3, ∑ b : Fin 3, v a * Umat A a b * w b) =
        (∑ a : Fin 3, ∑ b : Fin 3, v a * matSq A a b * w b) -
        (∑ a : Fin 3, ∑ b : Fin 3, v a * ((1/3 : ℝ) * del a b) * w b) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro b _
      unfold Umat
      ring
    rw [hsplit, inner_qact_eq_matSq A hAsym, hdelta]
  rw [hSU, hUmat]
  have hqinner : ⟪qact A v, qact A w⟫ = lv * lw * ⟪v, w⟫ := by
    rw [hv, hw, inner_smul_left, inner_smul_right]
    simp
    ring
  rw [hqinner]
  ring

private lemma trace_cube_sq_of_constant_quad (X : Points 8) (A : Form3)
    (hAsym : ∀ i j, A i j = A j i) (hAtr : ∑ i : Fin 3, A i i = 0)
    (g : ℝ) (hgpos : 0 < g) (hg2 : g^2 = frameError X)
    (hS : ∀ i j : Fin 3, Smat X i j = -Real.sqrt 6 * g * Umat A i j)
    (hconst : ∃ μ : ℝ, (∀ i : Fin 8, ⟪X i, qact A (X i)⟫ = μ) ∧
      quadEnergy X A = 8 * μ^2)
    (hquadEq : quadEnergy X A = g^2 / 8) :
    (matIp A (matSq A))^2 = 1/6 := by
  rcases hconst with ⟨μ, hu, hq⟩
  have hsumu : (∑ i : Fin 8, ⟪X i, qact A (X i)⟫) = 8 * μ := by
    simp [hu]
  have hsumMat : (∑ i : Fin 8, ⟪X i, qact A (X i)⟫) = matIp A (Smat X) :=
    sum_quad_vals_eq_matIp_S' X A hAsym hAtr
  have hAU : matIp A (Umat A) = matIp A (matSq A) := by
    unfold Umat
    rw [matIp_sub_right, matIp_smul_right, matIp_comm A (del), matIp_del A]
    have htr' : matTr A = 0 := by simpa [matTr] using hAtr
    rw [htr']
    ring
  have hAS : matIp A (Smat X) = (-Real.sqrt 6 * g) * matIp A (matSq A) := by
    have hSmat : Smat X = fun i j => (-Real.sqrt 6 * g) * Umat A i j := by
      funext i j
      rw [hS i j]
    rw [hSmat, matIp_smul_right, hAU]
  have h8μ : 8 * μ = (-Real.sqrt 6 * g) * matIp A (matSq A) := by
    calc 8 * μ = matIp A (Smat X) := by rw [← hsumMat, hsumu]
      _ = (-Real.sqrt 6 * g) * matIp A (matSq A) := hAS
  have hμ2 : μ^2 = g^2 / 64 := by
    have : 8 * μ^2 = g^2 / 8 := by
      rw [← hq, hquadEq]
    field_simp at this ⊢
    linarith
  have hsqeq := congrArg (fun x : ℝ => x^2) h8μ
  have hsqrt_sq : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
  have hlhs : (8 * μ)^2 = g^2 := by
    rw [mul_pow, hμ2]
    ring
  have hrhs : ((-Real.sqrt 6 * g) * matIp A (matSq A))^2 =
      6 * g^2 * (matIp A (matSq A))^2 := by
    rw [mul_pow, mul_pow, neg_sq, hsqrt_sq]
  rw [hlhs, hrhs] at hsqeq
  have hg2pos : 0 < g^2 := pow_pos hgpos 2
  have h6g : 0 < 6 * g^2 := by positivity
  have hprod : 6 * g^2 * ((matIp A (matSq A))^2) = 6 * g^2 * (1/6) := by
    rw [← hsqeq]
    ring
  exact mul_left_cancel₀ (ne_of_gt h6g) hprod

private lemma sqrt96_eq_four_sqrt6 : Real.sqrt 96 = 4 * Real.sqrt 6 := by
  calc Real.sqrt 96 = Real.sqrt (16 * 6) := by norm_num
    _ = Real.sqrt 16 * Real.sqrt 6 := by rw [Real.sqrt_mul (by norm_num)]
    _ = 4 * Real.sqrt 6 := by
      congr 1
      rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma gpos_branch (hM417 : M417) (hM418 : M418) (hM326 : M326)
    (X : Points 8) (hX : Configuration X) (g : ℝ)
    (hg : g = Real.sqrt (frameError X)) (hgpos : 0 < g)
    (hgb : g ≤ Real.sqrt 96 * (1/3 - sqMin))
    (hs0 : ‖∑ i : Fin 8, X i‖ ^ 2 = 0) (hr0 : traceFree3Sq X = 0)
    (hmom : moment X 4 = frameW g) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / 4 ∧
      shape X = shape (squarePair (1/3 - g / Real.sqrt 96) θ) := by
  have hU : UnitPoints X := hX.2
  have hSX : (∑ i : Fin 8, X i) = 0 := sum_eq_zero_of_norm_sq_zero _ hs0
  have hthird : thirdZero X := thirdZero_of_traceFree_zero X hU hs0 hr0
  have hg0 : 0 ≤ g := le_of_lt hgpos
  have hg2 : g^2 = frameError X := by
    rw [hg, Real.sq_sqrt (M421Mom.frameError_nonneg X)]
  have hb_bounds := M421Mom.b_bounds
  have hgb_hi : g < 707/1000 := lt_of_le_of_lt hgb hb_bounds.2
  have hgb14 : g ≤ 14/10 := by linarith
  -- lambdaLow positive
  have hlam : 0 < lambdaLow X := by
    unfold lambdaLow
    rw [hs0]
    have hsqrt_le : Real.sqrt (2/3 : ℝ) ≤ 1 := by
      rw [Real.sqrt_le_one]; norm_num
    have hprod_le : Real.sqrt (2/3 : ℝ) * g ≤ g := by
      simpa using mul_le_mul_of_nonneg_right hsqrt_le hg0
    rw [← hg]
    nlinarith [hprod_le, hgb14]
  -- M417 yields affine form A
  obtain ⟨A, hAff, hquad_le⟩ := hM417 X hX hlam
  have hmixed0 : mixedBound X = 0 := by
    unfold mixedBound
    rw [hr0, hSX]
    simp
  have hquad_le' : quadEnergy X A ≤ g^2 / 8 := by
    have h := hquad_le
    rw [hmixed0] at h
    have h' : quadEnergy X A ≤ frameError X / 8 := by simpa using h
    simpa [hg2] using h'
  have hAsym : ∀ i j, A i j = A j i := hAff.1.1
  have hAtr : ∑ i : Fin 3, A i i = 0 := hAff.1.2
  have hn : matIp A A = 1 := by
    have h := hAff.2.1
    unfold matIp
    simpa [sq] using h
  let C := frameContraction X A
  let q := quadEnergy X A
  let a : ℝ := frameA g
  let B : ℝ := 16/15 + (4/7) * C - q
  have hC_lb : -(g / Real.sqrt 6) ≤ C := by
    have h := M421Work.frameContraction_lower_bound X hU A hAsym hAtr hn
    have hg' : Real.sqrt (frameError X) = g := hg.symm
    have h' : -(g / Real.sqrt 6) ≤ frameContraction X A := by
      simpa [hg'] using h
    simpa [C] using h'
  have hB_ge_a : a ≤ B := by
    have hC4 : -4*g/(7*Real.sqrt 6) ≤ (4/7) * C := by
      have htmp := mul_le_mul_of_nonneg_left hC_lb (by norm_num : (0:ℝ) ≤ 4/7)
      have heq : (4/7) * (-(g / Real.sqrt 6)) = -4*g/(7*Real.sqrt 6) := by ring
      linarith
    have hC4' : -4*g/(7*Real.sqrt 6) ≤ (4/7) * frameContraction X A := by
      simpa [C] using hC4
    have hqle := hquad_le'
    have hC4''' : -(4*g/(7*Real.sqrt 6)) ≤ (4/7) * frameContraction X A := by
      convert hC4' using 1
      ring
    have hC4'' : 0 ≤ (4/7) * frameContraction X A + 4*g/(7*Real.sqrt 6) := by
      linarith [hC4''']
    have hqle'' : 0 ≤ g^2/8 - quadEnergy X A := by linarith
    dsimp [a, B, frameA, C, q]
    linarith [hC4'', hqle'']
  have ha_pos : 0 < a := by
    dsimp [a]
    exact M421Mom.frameA_pos_le_14 hg0 hgb14
  have hB_eq_a : B = a := by
    have h418 := (hM418 X hX).2 A hAff
    have h418' : 12/5 + 3*g^2/7 + (35/36) * B^2 ≤ moment X 4 := by
      have h := h418
      rw [← hg2] at h
      simpa [B, C, q, frameContraction] using h
    have hmomW : moment X 4 = 12/5 + 3*g^2/7 + (35/36) * a^2 := by
      rw [hmom]
      unfold frameW
      dsimp [a]
      try ring
    have hBsq : B^2 ≤ a^2 := by linarith [h418', hmomW]
    have hB_ge : a ≤ B := hB_ge_a
    have hBnonneg : 0 ≤ B := le_trans (le_of_lt ha_pos) hB_ge
    have hB2_ge : a^2 ≤ B^2 := by
      have hprod : 0 ≤ (B - a) * (B + a) :=
        mul_nonneg (sub_nonneg.mpr hB_ge) (add_nonneg hBnonneg (le_of_lt ha_pos))
      nlinarith [hprod]
    have hBeq : B^2 = a^2 := le_antisymm hBsq hB2_ge
    have hfac : (B - a) * (B + a) = 0 := by nlinarith
    have hsumpos : B + a ≠ 0 := by linarith [ha_pos, hB_ge]
    have hsub := (mul_eq_zero.mp hfac).resolve_right hsumpos
    linarith
  have hdecomp : B - a = (4/7) * (C + g/Real.sqrt 6) + (g^2/8 - q) := by
    dsimp [B, a, frameA, C, q]
    ring
  have hn1 : 0 ≤ (4/7) * (C + g/Real.sqrt 6) := by
    exact mul_nonneg (by norm_num) (by linarith)
  have hn2 : 0 ≤ g^2/8 - q := by linarith [hquad_le']
  have hsum0 : (4/7) * (C + g/Real.sqrt 6) + (g^2/8 - q) = 0 := by
    linarith [hdecomp, hB_eq_a]
  have hC_eq : C = -g / Real.sqrt 6 := by
    have h1 : (4/7) * (C + g/Real.sqrt 6) = 0 := by linarith [hsum0, hn2]
    have h2 : C + g/Real.sqrt 6 = 0 := by
      have := mul_eq_zero.mp h1
      rcases this with h | h
      · norm_num at h
      · exact h
    have h2' : C = -(g/Real.sqrt 6) := by linarith
    rw [h2']; ring
  have hq_eq : q = g^2/8 := by
    have h2 : g^2/8 - q = 0 := by linarith [hsum0, hn1]
    linarith
  have hS : ∀ i j : Fin 3, Smat X i j = -Real.sqrt 6 * g * Umat A i j :=
    smat_eq_of_contraction_eq X hU A hAsym hAtr hn g hg2 hC_eq
  obtain ⟨μ, hu, hqconst⟩ := affine_constant_of_thirdZero X hSX hthird A hAff
  have hcubesq : (matIp A (matSq A))^2 = 1/6 :=
    trace_cube_sq_of_constant_quad X A hAsym hAtr g hgpos hg2 hS ⟨μ, hu, hqconst⟩ hq_eq
  obtain ⟨e, α, he_norm, hα2, hAe, hAw⟩ :=
    M421Aux.spectral_double A hAsym hAtr hn hcubesq
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0] at hα2; norm_num at hα2
  -- frame via orthogonal map e -> stdBasis 2
  obtain ⟨Q, hQe⟩ := M421Geom.orth_map_unit_to_z e he_norm
  let Y : Points 8 := fun i => Q (X i)
  let hh : ℝ := 1/3 - g / Real.sqrt 96
  have hsqrt96_pos : 0 < Real.sqrt 96 := by positivity
  have hsqMin_pos : 0 < sqMin := by unfold sqMin; positivity
  have hh_ge_sqMin : sqMin ≤ hh := by
    dsimp [hh]
    have hgb' : g ≤ Real.sqrt 96 * (1/3 - sqMin) := hgb
    have hdiv := div_le_div_of_nonneg_right hgb' (le_of_lt hsqrt96_pos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hsqrt96_pos)] at hdiv
    linarith
  have hh0 : 0 < hh := lt_of_lt_of_le hsqMin_pos hh_ge_sqMin
  have hh1 : hh < 1 := by
    dsimp [hh]
    have hnonneg : 0 ≤ g / Real.sqrt 96 := div_nonneg hg0 (le_of_lt hsqrt96_pos)
    linarith
  -- orthogonal basis vectors
  let v : Fin 3 → E := fun a => Q.symm (M421Geom.stdBasis a)
  have hstd_inner : ∀ a b : Fin 3,
      ⟪M421Geom.stdBasis a, M421Geom.stdBasis b⟫ = if a = b then (1:ℝ) else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [real_inner_self_eq_norm_sq, M421Geom.norm_stdBasis]
      simp
    · simp [hab]
      rw [M421Mom.inner_eq_sum_fin3]
      fin_cases a <;> fin_cases b <;> simp_all [M421Geom.stdBasis]
  have hv_inner : ∀ a b : Fin 3, ⟪v a, v b⟫ = if a = b then (1:ℝ) else 0 := by
    intro a b
    dsimp [v]
    rw [Q.symm.inner_map_map]
    exact hstd_inner a b
  have horth_std : ∀ a : Fin 3, a ≠ 2 → ⟪e, v a⟫ = 0 := by
    intro a ha
    dsimp [v]
    rw [← Q.inner_map_map e (Q.symm (M421Geom.stdBasis a)), hQe,
      Q.apply_symm_apply]
    rw [M421Mom.inner_eq_sum_fin3]
    fin_cases a <;> simp_all [M421Geom.stdBasis]
  have hact : ∀ a : Fin 3,
      qact A (v a) = (if a = 2 then (-2*α) else α) • v a := by
    intro a
    by_cases ha2 : a = 2
    · subst ha2
      have hv2 : v 2 = e := by
        dsimp [v]
        rw [← hQe, Q.symm_apply_apply]
      rw [hv2]
      simp [hAe]
    · have hw := hAw (v a) (horth_std a ha2)
      simpa [ha2] using hw
  have hYcoord : ∀ (i : Fin 8) (a : Fin 3), Y i a = ⟪X i, v a⟫ := by
    intro i a
    dsimp [Y, v]
    rw [← M421Geom.inner_stdBasis (Q (X i)) a]
    simpa using (Q.symm.inner_map_map (Q (X i)) (M421Geom.stdBasis a)).symm
  -- coordinate squared sums
  have hcoord_sum : ∀ a b : Fin 3,
      (∑ i : Fin 8, Y i a * Y i b) =
        (8/3 - Real.sqrt 6 * g *
          ((if a = 2 then (-2*α) else α) * (if b = 2 then (-2*α) else α) - 1/3)) *
          (if a = b then (1:ℝ) else 0) := by
    intro a b
    have hsum := sum_inner_inner_of_eigen X A hU hAsym hAtr g hS (v a) (v b)
      (if a = 2 then (-2*α) else α) (if b = 2 then (-2*α) else α)
      (hact a) (hact b)
    have hprod : (∑ i : Fin 8, Y i a * Y i b) =
        ∑ i : Fin 8, ⟪X i, v a⟫ * ⟪X i, v b⟫ := by
      apply Finset.sum_congr rfl; intro i _
      rw [hYcoord i a, hYcoord i b]
    rw [hprod, hsum, hv_inner a b]
  have hoff : ∀ a b : Fin 3, a ≠ b → ∑ i : Fin 8, Y i a * Y i b = 0 := by
    intro a b hab
    rw [hcoord_sum a b]
    simp [hab]
  have hdiag : (∑ i : Fin 8, Y i 0 ^ 2) = ∑ i : Fin 8, Y i 1 ^ 2 := by
    have h0 := hcoord_sum 0 0
    have h1 := hcoord_sum 1 1
    have h0' : (∑ i : Fin 8, Y i 0 * Y i 0) =
        8/3 - Real.sqrt 6 * g * (α^2 - 1/3) := by
      simpa [sq] using h0
    have h1' : (∑ i : Fin 8, Y i 1 * Y i 1) =
        8/3 - Real.sqrt 6 * g * (α^2 - 1/3) := by
      simpa [sq] using h1
    calc (∑ i : Fin 8, Y i 0 ^ 2) = ∑ i : Fin 8, Y i 0 * Y i 0 := by
          apply Finset.sum_congr rfl; intro i _; ring
      _ = 8/3 - Real.sqrt 6 * g * (α^2 - 1/3) := h0'
      _ = ∑ i : Fin 8, Y i 1 * Y i 1 := h1'.symm
      _ = ∑ i : Fin 8, Y i 1 ^ 2 := by
          apply Finset.sum_congr rfl; intro i _; ring
  -- height of Y
  have hx2_const : ∀ i j : Fin 8, ⟪X i, e⟫^2 = ⟪X j, e⟫^2 := by
    intro i j
    have hui := hu i
    have huj := hu j
    -- express u k = alpha - 3 alpha x_k^2
    have hu_formula : ∀ k : Fin 8, ⟪X k, qact A (X k)⟫ =
        α - 3 * α * ⟪X k, e⟫^2 := by
      intro k
      let x : ℝ := ⟪X k, e⟫
      let w : E := X k - x • e
      have horth : ⟪e, w⟫ = 0 := by
        dsimp [w, x]
        rw [inner_sub_right, real_inner_smul_right, real_inner_comm]
        have hee : ⟪e,e⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, he_norm]; norm_num
        rw [hee]; ring
      have hAw' := hAw w horth
      have hdecomp : X k = x • e + w := by dsimp [w]; abel
      have hqact : qact A (X k) = x • ((-2*α) • e) + α • w := by
        rw [hdecomp]
        have hlin : qact A (x • e + w) = x • qact A e + qact A w := by
          change qactLin A (x • e + w) = x • qactLin A e + qactLin A w
          rw [map_add, map_smul]
        rw [hlin, hAe, hAw']
      have hnormX : ‖X k‖ = 1 := hU k
      have hw_norm : ⟪w,w⟫ = 1 - x^2 := by
        have hwe : ⟪e,w⟫=0 := horth
        have hwk : ⟪X k,w⟫ = ⟪w,w⟫ := by
          have : X k = x • e + w := hdecomp
          conv_lhs => rw [this]
          rw [inner_add_left, real_inner_smul_left, hwe]
          ring
        have hX2 : ⟪X k,X k⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, hnormX]; norm_num
        have hsub : ⟪X k,w⟫ = ⟪X k,X k⟫ - x * ⟪X k,e⟫ := by
          dsimp [w]
          rw [inner_sub_right, real_inner_smul_right]
        have hxe : ⟪X k,e⟫ = x := rfl
        rw [hX2, hxe] at hsub
        linarith [hsub, hwk]
      rw [hqact]
      -- inner compute
      have hlin2 : ⟪X k, x • ((-2*α) • e) + α • w⟫ =
          x * (-2*α) * ⟪X k,e⟫ + α * ⟪X k,w⟫ := by
        simp only [inner_add_right, real_inner_smul_right]
        ring
      rw [hlin2]
      have hwk2 : ⟪X k,w⟫ = ⟪w,w⟫ := by
        have : X k = x • e + w := hdecomp
        conv_lhs => rw [this]
        rw [inner_add_left, real_inner_smul_left, horth]
        ring
      rw [hwk2]
      dsimp [x] at *
      rw [hw_norm]
      ring
    have h1 := hu_formula i
    have h2 := hu_formula j
    rw [hui] at h1
    rw [huj] at h2
    have heq : α * (⟪X i, e⟫^2) = α * (⟪X j, e⟫^2) := by
      have h3 : 3 * (α * (⟪X i, e⟫^2)) = 3 * (α * (⟪X j, e⟫^2)) := by linarith [h1, h2]
      exact mul_left_cancel₀ (by norm_num) h3
    exact mul_left_cancel₀ hα_ne heq
  have hx_sum : (∑ i : Fin 8, ⟪X i, e⟫^2) = 8 * hh := by
    have hbilin := sum_inner_inner_of_eigen X A hU hAsym hAtr g hS e e
      (-2*α) (-2*α) hAe hAe
    have hsum : (∑ i : Fin 8, ⟪X i, e⟫ * ⟪X i, e⟫) =
        (8/3 - Real.sqrt 6 * g * ((-2*α)*(-2*α) - 1/3)) * ⟪e,e⟫ := hbilin
    have hee : ⟪e,e⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, he_norm]; norm_num
    rw [hee] at hsum
    rw [mul_one] at hsum
    have hsq : (∑ i : Fin 8, ⟪X i, e⟫^2) =
        8/3 - Real.sqrt 6 * g * ((-2*α)*(-2*α) - 1/3) := by
      rw [← hsum]
      apply Finset.sum_congr rfl; intro i _; ring
    have hα43 : (-2*α)*(-2*α) - 1/3 = 1/3 := by
      rw [show (-2*α)*(-2*α) = 4*α^2 by ring, hα2]
      norm_num
    rw [hsq, hα43]
    dsimp [hh]
    rw [sqrt96_eq_four_sqrt6]
    have hsqrt6_sq : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
    have hsqrt6_ne : Real.sqrt 6 ≠ 0 := by positivity
    field_simp [hsqrt6_ne]
    ring_nf
    rw [hsqrt6_sq]
    ring
  have hz : ∀ i : Fin 8, Y i 2 ^ 2 = hh := by
    intro i
    have hcoord : Y i 2 = ⟪X i, e⟫ := by
      rw [hYcoord i 2]
      dsimp [v]
      rw [← hQe, Q.symm_apply_apply]
    rw [hcoord]
    have hall : ∀ j : Fin 8, ⟪X j, e⟫^2 = ⟪X i, e⟫^2 := fun j => hx2_const j i
    have hsum' : (∑ j : Fin 8, ⟪X j, e⟫^2) = 8 * ⟪X i, e⟫^2 := by
      calc (∑ j : Fin 8, ⟪X j, e⟫^2) = ∑ _j : Fin 8, ⟪X i, e⟫^2 := by
            apply Finset.sum_congr rfl; intro j _; exact hall j
        _ = 8 * ⟪X i, e⟫^2 := by simp
    have : 8 * ⟪X i, e⟫^2 = 8 * hh := by rw [← hsum', hx_sum]
    linarith
  have hcentY : Centered Y := by
    have hsumY : (∑ i : Fin 8, Y i) = Q (∑ i : Fin 8, X i) := by
      dsimp [Y]
      exact (map_sum Q (fun i => X i) Finset.univ).symm
    rw [Centered, hsumY, hSX]
    simp
  have hthirdY : thirdZero Y := M421Geom.thirdZero_of_orth Q hthird
  exact M421Geom.shape_squarePair_of_orth_conditions hM326 X Q hh hX
    hh0 hh1 hcentY hthirdY hz hoff hdiag

private lemma design3_of_frameError_zero (X : Points 8)
    (hSX : (∑ i : Fin 8, X i) = 0) (hthird : thirdZero X)
    (hfe : frameError X = 0) : Design3 X := by
  have hM2 : ∀ a b : Fin 3,
      (∑ i : Fin 8, X i a * X i b) = if a = b then (8:ℝ)/3 else 0 := by
    intro a b
    have hnn1 : ∀ a : Fin 3, 0 ≤ ∑ b : Fin 3,
        ((∑ i : Fin 8, X i a * X i b) - (if a = b then (8:ℝ)/3 else 0))^2 :=
      fun a => Finset.sum_nonneg fun b _ => sq_nonneg _
    unfold frameError at hfe
    have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hnn1 a)).mp hfe
    have ha := houter a (Finset.mem_univ a)
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => sq_nonneg ((∑ i : Fin 8, X i a * X i b) -
        (if a = b then (8:ℝ)/3 else 0)))).mp ha
    have hb := hinner b (Finset.mem_univ b)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hb)
  exact ⟨⟨hSX, hM2⟩, hthird⟩

private lemma gzero_branch (hM326 : M326) (hM333 : M333)
    (X : Points 8) (hX : Configuration X) (g : ℝ)
    (hg : g = Real.sqrt (frameError X)) (hgzero : g = 0)
    (hs0 : ‖∑ i : Fin 8, X i‖ ^ 2 = 0) (hr0 : traceFree3Sq X = 0) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / 4 ∧
      shape X = shape (squarePair (1/3) θ) := by
  have hU : UnitPoints X := hX.2
  have hSX : (∑ i : Fin 8, X i) = 0 := sum_eq_zero_of_norm_sq_zero _ hs0
  have hthird : thirdZero X := thirdZero_of_traceFree_zero X hU hs0 hr0
  have hfe : frameError X = 0 := by
    have hsqrt0 : Real.sqrt (frameError X) = 0 := by rw [← hg, hgzero]
    exact (Real.sqrt_eq_zero (M421Mom.frameError_nonneg X)).mp hsqrt0
  have hd3 : Design3 X := design3_of_frameError_zero X hSX hthird hfe
  have hsq := (hM333 X hX).mp hd3
  rcases hsq with ⟨Q0, φ, hφ0, hφ1, hrange⟩
  let Y : Points 8 := fun i => Q0 (X i)
  have hcfgY : Configuration Y := by
    refine ⟨fun i j hij => hX.1 ?_, fun i => ?_⟩
    · apply Q0.injective
      exact hij
    · dsimp [Y]; rw [Q0.norm_map, hX.2 i]
  have hd3Y : Design3 Y := M421Geom.design3_of_orth Q0 hd3
  have hZ : ∀ i : Fin 8, Y i 2 ^ 2 = 1/3 := by
    intro i
    have hmem : Y i ∈ Set.range Y := ⟨i, rfl⟩
    rw [show Set.range Y = {p | ∃ j : Fin 4, ∃ h : ℝ, Sign h ∧
        let a := j.val * (Real.pi/2) + (if h = 1 then 0 else φ)
        p = xyz (Real.sqrt (2/3) * Real.cos a) (Real.sqrt (2/3) * Real.sin a)
                (h / Real.sqrt 3)} from hrange] at hmem
    rcases hmem with ⟨j, s, hs, hp⟩
    rw [hp]
    have hs2 : s^2 = 1 := by
      rcases hs with rfl | rfl <;> norm_num
    have hcoord : (xyz (Real.sqrt (2/3) * Real.cos (j.val * (Real.pi/2) +
        (if s = 1 then 0 else φ))) (Real.sqrt (2/3) * Real.sin (j.val * (Real.pi/2) +
        (if s = 1 then 0 else φ))) (s / Real.sqrt 3)) 2 = s / Real.sqrt 3 := by
      simp [xyz]
    rw [hcoord, div_pow, hs2]
    norm_num
  have hdiagY : (∑ i : Fin 8, Y i 0 ^ 2) = ∑ i : Fin 8, Y i 1 ^ 2 := by
    have h0 := hd3Y.1.2 0 0
    have h1 := hd3Y.1.2 1 1
    simp only [↓reduceIte] at h0 h1
    have h0' : (∑ i : Fin 8, Y i 0 ^ 2) = 8/3 := by simpa [sq] using h0
    have h1' : (∑ i : Fin 8, Y i 1 ^ 2) = 8/3 := by simpa [sq] using h1
    rw [h0', h1']
  have hoffY : ∀ a b : Fin 3, a ≠ b → ∑ i : Fin 8, Y i a * Y i b = 0 := by
    intro a b hab
    simpa [hab] using hd3Y.1.2 a b
  rcases hM326 Y (1/3) hcfgY (by norm_num) (by norm_num) hd3Y.1.1 hd3Y.2
    hZ hoffY hdiagY with ⟨θ, hθ0, hθ1, hshape⟩
  refine ⟨θ, hθ0, hθ1, ?_⟩
  calc shape X = shape Y := M421Geom.shape_eq_of_orth Q0
    _ = shape (squarePair (1/3) θ) := hshape
end M421Eq

private lemma sharedH_eq_of_s0 (X : Points 8)
    (hs : ‖∑ i : Fin 8, X i‖ ^ 2 = 0)
    (hgb : Real.sqrt (frameError X) ≤ Real.sqrt 96 * (1/3 - sqMin)) :
    sharedH X sqMin = 1/3 - Real.sqrt (frameError X) / Real.sqrt 96 := by
  have hg0 : 0 ≤ Real.sqrt (frameError X) := Real.sqrt_nonneg _
  have hmin : min (Real.sqrt 96 * (1/3 - sqMin))
      (Real.sqrt (frameError X + ‖∑ i : Fin 8, X i‖ ^ 2)) = Real.sqrt (frameError X) := by
    rw [hs, add_zero]
    exact min_eq_right hgb
  have hd : Real.sqrt 96 * (1/3 - sharedH X sqMin) = Real.sqrt (frameError X) := by
    rw [d_eq_min X]; exact hmin
  have h96 : Real.sqrt 96 ≠ 0 := by positivity
  have h := congrArg (fun t => t / Real.sqrt 96) hd
  field_simp [h96] at h ⊢
  linarith

private lemma structure_of_eq_g0 (hM326 : M326) (hM333 : M333) (X : Points 8)
    (hX : Configuration X)
    (hs : ‖∑ i : Fin 8, X i‖ ^ 2 = 0) (hr : traceFree3Sq X = 0)
    (hgb : Real.sqrt (frameError X) ≤ Real.sqrt 96 * (1/3 - sqMin))
    (hg0 : Real.sqrt (frameError X) = 0) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi/4 ∧
      shape X = shape (squarePair (sharedH X sqMin) θ) := by
  have hfe : frameError X = 0 := by
    have hsq := Real.sq_sqrt (frameError_nonneg X)
    rw [hg0] at hsq
    norm_num at hsq
    exact hsq.symm
  have hcent : Centered X := centered_of_norm_sq_zero X hs
  have hD2 : IsDesign2 X := design2_of_frameError_zero X hcent hfe
  have hT3 : thirdZero X := thirdZero_of_s0_r0 X hs hr
  have hD3 : Design3 X := ⟨hD2, hT3⟩
  have hSq : Squares X := (hM333 X hX).mp hD3
  rcases shape_of_squares X hX hSq with ⟨θ, hθ0, hθ1, hshape⟩
  have hshared : sharedH X sqMin = 1/3 := by
    have h := sharedH_eq_of_s0 X hs hgb
    rw [hg0] at h
    norm_num at h ⊢
    exact h
  refine ⟨θ, hθ0, hθ1, ?_⟩
  rw [hshared]
  exact hshape

private lemma structure_of_eq (hM417 : M417) (hM418 : M418) (hM326 : M326) (hM333 : M333)
    (hM122 : M122) (X : Points 8) (hX : Configuration X)
    (hs : ‖∑ i : Fin 8, X i‖ ^ 2 = 0) (hr : traceFree3Sq X = 0)
    (hgb : Real.sqrt (frameError X) ≤ Real.sqrt 96 * (1/3 - sqMin))
    (hM4 : moment X 4 = frameW (Real.sqrt (frameError X))) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi/4 ∧
      shape X = shape (squarePair (sharedH X sqMin) θ) := by
  by_cases hg0 : Real.sqrt (frameError X) = 0
  · exact structure_of_eq_g0 hM326 hM333 X hX hs hr hgb hg0
  · have hgpos : 0 < Real.sqrt (frameError X) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hg0)
    have hgp := M421Eq.gpos_branch hM417 hM418 hM326 X hX (Real.sqrt (frameError X))
      rfl hgpos hgb hs hr hM4
    rcases hgp with ⟨θ, hθ0, hθ1, hshape⟩
    refine ⟨θ, hθ0, hθ1, ?_⟩
    rw [sharedH_eq_of_s0 X hs hgb]
    exact hshape

theorem verifiedM421 (hM416 : M416) (hM417 : M417) (hM418 : M418) (hM420 : M420)
    (hM326 : M326) (hM333 : M333) (hM122 : M122) : M421 := by
  intro X hX
  dsimp only
  have hdiff := shiftSum_diff_eq X hM122 hM416 hX
  have hmain := main_nonneg_eq hM420 X hX
  dsimp only at hmain
  rw [Real.sq_sqrt (frameError_nonneg X)] at hmain
  constructor
  · -- first inequality
    have h1 : 0 ≤ moment X 4 - frameW (Real.sqrt 96 * (1/3 - sharedH X sqMin)) +
        ‖∑ i : Fin 8, X i‖ ^ 2 / 5 + 2 * traceFree3Sq X +
        3 * max 0 (frameError X + ‖∑ i : Fin 8, X i‖ ^ 2 -
          (Real.sqrt 96 * (1/3 - sqMin)) ^ 2) := hmain.1
    linarith
  · intro heq
    have hE0 : moment X 4 - frameW (Real.sqrt 96 * (1/3 - sharedH X sqMin)) +
        ‖∑ i : Fin 8, X i‖ ^ 2 / 5 + 2 * traceFree3Sq X +
        3 * max 0 (frameError X + ‖∑ i : Fin 8, X i‖ ^ 2 -
          (Real.sqrt 96 * (1/3 - sqMin)) ^ 2) = 0 := by
      linarith [hdiff, heq]
    have hres := hmain.2 hE0
    exact structure_of_eq hM417 hM418 hM326 hM333 hM122 X hX hres.1 hres.2.1 hres.2.2.1 hres.2.2.2
end Sphere.Proofs
