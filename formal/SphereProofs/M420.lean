import SphereTasks.Part1B
import SphereTasks.Part4

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks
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

private lemma K_bound : 2/5 * Real.sqrt (2/3 : ℝ) < 327/1000 := by
  have h : Real.sqrt (2/3 : ℝ) < 8175/10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  nlinarith

private lemma mixed_cauchy1 (A B r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (A * Real.sqrt r + B * Real.sqrt s)^2 ≤ (A^2 + B^2) * (r + s) := by
  have hr' : (Real.sqrt r)^2 = r := Real.sq_sqrt hr
  have hs' : (Real.sqrt s)^2 = s := Real.sq_sqrt hs
  nlinarith [sq_nonneg (A * Real.sqrt s - B * Real.sqrt r)]

private lemma mixed_cauchy2 (A B r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (A * Real.sqrt r + B * Real.sqrt s)^2 ≤ (A^2/2 + 5*B^2) * (2*r + s/5) := by
  have hr' : (Real.sqrt r)^2 = r := Real.sq_sqrt hr
  have hs' : (Real.sqrt s)^2 = s := Real.sq_sqrt hs
  nlinarith [sq_nonneg (A * Real.sqrt s - 10 * B * Real.sqrt r)]

private lemma mixedBound_sq_le1 (X : Points 8) (hU : UnitPoints X) (g : ℝ)
    (hg : g = Real.sqrt (frameError X)) (hg0 : 0 ≤ g) (hg14 : g ≤ 14/10) :
    (mixedBound X)^2 ≤ (3/5 + (502/1000)^2) *
      (‖∑ i : Fin 8, X i‖^2 + traceFree3Sq X) := by
  let s : ℝ := ‖∑ i : Fin 8, X i‖^2
  let r : ℝ := traceFree3Sq X
  have hs0 : 0 ≤ s := by dsimp [s]; exact sq_nonneg _
  have hr0 : 0 ≤ r := by dsimp [r]; exact traceFree3Sq_nonneg X hU
  have hsqrt_s : Real.sqrt s = ‖∑ i : Fin 8, X i‖ := by
    dsimp [s]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  let K : ℝ := 2/5 * Real.sqrt (2/3)
  let B : ℝ := K + g/8
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg hK_nonneg (div_nonneg hg0 (by norm_num))
  have hK_lt : K < 327/1000 := K_bound
  have hB_le : B ≤ 502/1000 := by
    have hg8 : g/8 ≤ (14/10)/8 := by linarith
    dsimp [B]
    linarith
  have hB_sq : B^2 ≤ (502/1000)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hB_le)
      (add_nonneg (by norm_num : (0:ℝ) ≤ 502/1000) hB_nonneg)
    nlinarith [h]
  have hA2 : (Real.sqrt (3/5 : ℝ))^2 = 3/5 := by
    rw [Real.sq_sqrt (by norm_num)]
  have hcs := mixed_cauchy1 (Real.sqrt (3/5 : ℝ)) B r s hr0 hs0
  have hmb : mixedBound X = Real.sqrt (3/5 : ℝ) * Real.sqrt r + B * Real.sqrt s := by
    unfold mixedBound
    dsimp [r, s, B, K]
    rw [← hg, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc (mixedBound X)^2 = (Real.sqrt (3/5 : ℝ) * Real.sqrt r + B * Real.sqrt s)^2 := by
        rw [hmb]
    _ ≤ ((Real.sqrt (3/5 : ℝ))^2 + B^2) * (r + s) := hcs
    _ ≤ (3/5 + (502/1000)^2) * (s + r) := by
        have hcoef : (Real.sqrt (3/5 : ℝ))^2 + B^2 ≤ 3/5 + (502/1000)^2 := by
          nlinarith [hA2, hB_sq]
        have hsr : r + s = s + r := by ring
        rw [hsr]
        exact mul_le_mul_of_nonneg_right hcoef (add_nonneg hs0 hr0)
    _ = (3/5 + (502/1000)^2) * (‖∑ i : Fin 8, X i‖^2 + traceFree3Sq X) := by
        dsimp [s, r]

private lemma mixedBound_sq_le2 (X : Points 8) (hU : UnitPoints X) (g b : ℝ)
    (hg : g = Real.sqrt (frameError X)) (hg0 : 0 ≤ g) (hgb : g ≤ b)
    (hb_hi : b < 707/1000) :
    (mixedBound X)^2 ≤ (3/10 + 5*(4154/10000)^2) *
      (2*traceFree3Sq X + ‖∑ i : Fin 8, X i‖^2/5) := by
  let s : ℝ := ‖∑ i : Fin 8, X i‖^2
  let r : ℝ := traceFree3Sq X
  have hs0 : 0 ≤ s := by dsimp [s]; exact sq_nonneg _
  have hr0 : 0 ≤ r := by dsimp [r]; exact traceFree3Sq_nonneg X hU
  have hsqrt_s : Real.sqrt s = ‖∑ i : Fin 8, X i‖ := by
    dsimp [s]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  let K : ℝ := 2/5 * Real.sqrt (2/3)
  let B : ℝ := K + g/8
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg hK_nonneg (div_nonneg hg0 (by norm_num))
  have hK_lt : K < 327/1000 := K_bound
  have hg_lt : g < 707/1000 := lt_of_le_of_lt hgb hb_hi
  have hB_le : B ≤ 4154/10000 := by
    have hg8 : g/8 ≤ (707/1000)/8 := by linarith
    dsimp [B]
    nlinarith [hK_lt]
  have hB_sq : B^2 ≤ (4154/10000)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hB_le)
      (add_nonneg (by norm_num : (0:ℝ) ≤ 4154/10000) hB_nonneg)
    nlinarith [h]
  have hA2 : (Real.sqrt (3/5 : ℝ))^2 = 3/5 := by
    rw [Real.sq_sqrt (by norm_num)]
  have hcs := mixed_cauchy2 (Real.sqrt (3/5 : ℝ)) B r s hr0 hs0
  have hmb : mixedBound X = Real.sqrt (3/5 : ℝ) * Real.sqrt r + B * Real.sqrt s := by
    unfold mixedBound
    dsimp [r, s, B, K]
    rw [← hg, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc (mixedBound X)^2 = (Real.sqrt (3/5 : ℝ) * Real.sqrt r + B * Real.sqrt s)^2 := by
        rw [hmb]
    _ ≤ ((Real.sqrt (3/5 : ℝ))^2/2 + 5*B^2) * (2*r + s/5) := hcs
    _ ≤ (3/10 + 5*(4154/10000)^2) * (2*r + s/5) := by
        have hcoef : (Real.sqrt (3/5 : ℝ))^2/2 + 5*B^2 ≤
            3/10 + 5*(4154/10000)^2 := by
          nlinarith [hA2, hB_sq]
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = (3/10 + 5*(4154/10000)^2) *
          (2*traceFree3Sq X + ‖∑ i : Fin 8, X i‖^2/5) := by
        dsimp [s, r]


private lemma lambdaLow_lower (X : Points 8) (hU : UnitPoints X) (g : ℝ)
    (hg : g = Real.sqrt (frameError X))
    (hL : ‖∑ i : Fin 8, X i‖^2 + traceFree3Sq X < 4/3) :
    (5/2 : ℝ) - (817/1000)*g ≤ lambdaLow X := by
  have hr0 : 0 ≤ traceFree3Sq X := traceFree3Sq_nonneg X hU
  have hs_le : ‖∑ i : Fin 8, X i‖^2 ≤ 4/3 := by linarith
  have hg0 : 0 ≤ g := by rw [hg]; exact Real.sqrt_nonneg _
  have hsqrt_lt := sqrt_two_thirds_lt
  have hsg : Real.sqrt (2/3 : ℝ) * g ≤ (817/1000) * g :=
    mul_le_mul_of_nonneg_right (le_of_lt hsqrt_lt) hg0
  unfold lambdaLow
  rw [← hg]
  nlinarith [hs_le, hsg]

private lemma lambdaLow_pos (X : Points 8) (hU : UnitPoints X) (g : ℝ)
    (hg : g = Real.sqrt (frameError X)) (hg14 : g ≤ 14/10)
    (hL : ‖∑ i : Fin 8, X i‖^2 + traceFree3Sq X < 4/3) :
    0 < lambdaLow X := by
  have hlb := lambdaLow_lower X hU g hg hL
  have hD : 0 < (5/2 : ℝ) - (817/1000)*g := by nlinarith
  linarith

private lemma coeff_bound (X : Points 8) (g : ℝ) (hg0 : 0 ≤ g) (hg14 : g ≤ 14/10)
    (hlam : (5/2 : ℝ) - (817/1000)*g ≤ lambdaLow X) :
    35*frameA g/(18*lambdaLow X) ≤ 855/1000 := by
  have hDpos : 0 < (5/2 : ℝ) - (817/1000)*g := by nlinarith
  have hlampos : 0 < lambdaLow X := lt_of_lt_of_le hDpos hlam
  have hA_le : frameA g ≤ 16/15 - (233/1000)*g - g^2/8 := by
    have hcgt := c_bounds.2.1
    have hcg : (233/1000)*g ≤ (4/(7*Real.sqrt 6))*g :=
      mul_le_mul_of_nonneg_right (le_of_lt hcgt) hg0
    unfold frameA
    have heq : 4 * g / (7 * Real.sqrt 6) = (4/(7*Real.sqrt 6))*g := by ring
    rw [heq]
    linarith
  have hQpos : 0 < (855/1000)*18*((5/2 : ℝ) - (817/1000)*g)
      - 35*(16/15 - (233/1000)*g - g^2/8) := by
    nlinarith [sq_nonneg (g - 441863/875000)]
  have hmain : 35*frameA g ≤ (855/1000)*18*lambdaLow X := by
    have h1 : 35*frameA g ≤ 35*(16/15 - (233/1000)*g - g^2/8) := by nlinarith [hA_le]
    have h2 : (855/1000)*18*((5/2 : ℝ) - (817/1000)*g) ≤
        (855/1000)*18*lambdaLow X := by
      exact mul_le_mul_of_nonneg_left hlam (by norm_num)
    linarith
  rw [div_le_iff₀ (by positivity : 0 < 18*lambdaLow X)]
  nlinarith [hmain]


private lemma frameW_diff_bound {g b : ℝ}
    (hb_lo : (706/1000 : ℝ) < b) (hb_hi : b < 707/1000)
    (hbg : b < g) (hg14 : g ≤ 14/10) :
    frameW b - frameW g ≤ (1/10) * (g^2 - b^2) := by
  have hbpos : 0 < b := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hδpos : 0 < g^2 - b^2 := by
    have hprod := mul_pos (sub_pos.mpr hbg) (by linarith : 0 < g + b)
    nlinarith [hprod]
  have hbnds := frameA_b_pos_and_lt_084 hb_lo hb_hi
  have hgframe := frameA_pos_le_14 hg0 hg14
  have hag_le : frameA g ≤ frameA b := by
    obtain ⟨hcpos, _, _⟩ := c_bounds
    have heq : frameA b - frameA g =
        (g - b)*(4/(7*Real.sqrt 6)) + (g^2 - b^2)/8 := by
      unfold frameA
      ring
    have h1 : 0 ≤ (g - b)*(4/(7*Real.sqrt 6)) :=
      mul_nonneg (le_of_lt (sub_pos.mpr hbg)) (le_of_lt hcpos)
    have h2 : 0 ≤ (g^2 - b^2)/8 := by linarith
    linarith [heq, h1, h2]
  have hdiffA := frameA_diff_bound hb_lo hbg
  have hsum_le : frameA b + frameA g ≤ 2*(84/100) := by
    linarith [hag_le, hbnds.2]
  have hsum_nonneg : 0 ≤ frameA b + frameA g :=
    add_nonneg (le_of_lt hbnds.1) (le_of_lt hgframe)
  have hδ_nonneg : 0 ≤ g^2 - b^2 := le_of_lt hδpos
  have hmul1 : (frameA b - frameA g)*(frameA b + frameA g) ≤
      ((293/1000)*(g^2-b^2))*(frameA b + frameA g) :=
    mul_le_mul_of_nonneg_right hdiffA hsum_nonneg
  have hmul2 : ((293/1000)*(g^2-b^2))*(frameA b + frameA g) ≤
      ((293/1000)*(g^2-b^2))*(2*(84/100)) := by
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hfactor : (frameA b)^2 - (frameA g)^2 =
      (frameA b - frameA g)*(frameA b + frameA g) := by ring
  have hbs : (35/36)*((frameA b)^2 - (frameA g)^2) ≤
      (35/36)*(((293/1000)*(g^2-b^2))*(2*(84/100))) := by
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left (le_trans hmul1 hmul2) (by norm_num)
  have hWdiff : frameW b - frameW g =
      -3*(g^2-b^2)/7 + (35/36)*((frameA b)^2 - (frameA g)^2) := by
    unfold frameW
    ring
  have hcoef2 : -3/7 + (35/36)*(293/1000)*(2*(84/100)) ≤ (1/10 : ℝ) := by
    norm_num
  have hprodcoef : (-3/7 + (35/36)*(293/1000)*(2*(84/100)))*(g^2-b^2) ≤
      (1/10)*(g^2-b^2) :=
    mul_le_mul_of_nonneg_right hcoef2 hδ_nonneg
  linarith [hWdiff, hbs, hprodcoef]

private lemma bound_Wb_large (hM418 : M418) (X : Points 8) (hX : Configuration X)
    (g b : ℝ) (hg : g = Real.sqrt (frameError X))
    (hb_lo : (706/1000 : ℝ) < b) (hb_hi : b < 707/1000) (hg_gt : 14/10 < g) :
    frameW b - moment X 4 ≤ (1/10) * (g^2 - b^2) := by
  have hmom := (hM418 X hX).1
  have hg_sq : g^2 = frameError X := by
    rw [hg, Real.sq_sqrt (frameError_nonneg X)]
  have hmom' : 12/5 + 3*g^2/7 ≤ moment X 4 := by
    rw [hg_sq]
    exact hmom
  have hbnds := frameA_b_pos_and_lt_084 hb_lo hb_hi
  have hδge : (29/20 : ℝ) ≤ g^2 - b^2 := by
    have hg2 : (14/10 : ℝ)^2 ≤ g^2 := by
      have hprod := mul_pos (sub_pos.mpr hg_gt) (by linarith : 0 < g + 14/10)
      nlinarith [hprod]
    have hb2 : b^2 ≤ (707/1000 : ℝ)^2 := by
      have hb0 : 0 < b := by linarith
      have hprod := mul_nonneg (le_of_lt (sub_pos.mpr hb_hi)) (by linarith : 0 ≤ 707/1000 + b)
      nlinarith [hprod]
    norm_num at hg2 hb2 ⊢
    linarith
  have ha2 : (frameA b)^2 ≤ (84/100)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr (le_of_lt hbnds.2))
      (add_nonneg (by norm_num : (0:ℝ) ≤ 84/100) (le_of_lt hbnds.1))
    nlinarith [h]
  have hbound : frameW b - moment X 4 ≤
      35/36*(frameA b)^2 - 3*(g^2-b^2)/7 := by
    unfold frameW
    nlinarith [hmom']
  have ha2le : 35/36*(frameA b)^2 ≤ 35/36*(84/100)^2 :=
    mul_le_mul_of_nonneg_left ha2 (by norm_num)
  have hnum : (35/36)*(84/100 : ℝ)^2 ≤ (37/70)*(29/20) := by norm_num
  have hnum2 : (37/70)*(29/20) ≤ (37/70)*(g^2-b^2) :=
    mul_le_mul_of_nonneg_left hδge (by norm_num)
  have hfinalcoef : (37/70)*(g^2-b^2) - 3*(g^2-b^2)/7 = (1/10)*(g^2-b^2) := by
    ring
  linarith [hbound, ha2le, hnum, hnum2, hfinalcoef]

private lemma bound_Wg_le09 (hM418 : M418) (hM419 : M419)
    (X : Points 8) (hX : Configuration X) (g : ℝ)
    (hg : g = Real.sqrt (frameError X)) (hg0 : 0 ≤ g) (hg14 : g ≤ 14/10) :
    frameW g - moment X 4 ≤
      (9/10)*(‖∑ i : Fin 8, X i‖^2 + traceFree3Sq X) := by
  have hU : UnitPoints X := hX.2
  have hsr_nonneg : 0 ≤ ‖∑ i : Fin 8, X i‖^2 + traceFree3Sq X := by
    have hs := sq_nonneg (‖∑ i : Fin 8, X i‖)
    have hr := traceFree3Sq_nonneg X hU
    linarith
  by_cases hL : ‖∑ i : Fin 8, X i‖^2 + traceFree3Sq X < 4/3
  · have hlam_pos := lambdaLow_pos X hU g hg hg14 hL
    have hframeA_pos := frameA_pos_le_14 hg0 hg14
    have hlam_lb := lambdaLow_lower X hU g hg hL
    have hcoef := coeff_bound X g hg0 hg14 hlam_lb
    have hcoef_nonneg : 0 ≤ 35*frameA g/(18*lambdaLow X) :=
      div_nonneg (mul_nonneg (by norm_num) (le_of_lt hframeA_pos))
        (mul_nonneg (by norm_num) (le_of_lt hlam_pos))
    have hmix_nonneg : 0 ≤ (mixedBound X)^2 := sq_nonneg _
    have h419 := hM419 X hX hlam_pos
    dsimp only at h419
    rw [← hg] at h419
    have h419' := h419 hframeA_pos
    have hstep1 : frameW g - moment X 4 ≤
        (855/1000)*(mixedBound X)^2 := by
      calc frameW g - moment X 4 ≤
            (35*frameA g/(18*lambdaLow X))*(mixedBound X)^2 := h419'
        _ ≤ (855/1000)*(mixedBound X)^2 :=
            mul_le_mul_of_nonneg_right hcoef hmix_nonneg
    have hmixb := mixedBound_sq_le1 X hU g hg hg0 hg14
    have hnum : (855/1000)*(3/5+(502/1000)^2) ≤ (9/10 : ℝ) := by norm_num
    calc frameW g - moment X 4 ≤ (855/1000)*(mixedBound X)^2 := hstep1
      _ ≤ (855/1000)*((3/5+(502/1000)^2)*
            (‖∑ i : Fin 8, X i‖^2 + traceFree3Sq X)) :=
          mul_le_mul_of_nonneg_left hmixb (by norm_num)
      _ = ((855/1000)*(3/5+(502/1000)^2))*
            (‖∑ i : Fin 8, X i‖^2 + traceFree3Sq X) := by ring
      _ ≤ (9/10)*(‖∑ i : Fin 8, X i‖^2 + traceFree3Sq X) :=
          mul_le_mul_of_nonneg_right hnum hsr_nonneg
  · have hLge : (4/3 : ℝ) ≤ ‖∑ i : Fin 8, X i‖^2 + traceFree3Sq X :=
      le_of_not_gt hL
    have hmom := (hM418 X hX).1
    have hg_sq : g^2 = frameError X := by
      rw [hg, Real.sq_sqrt (frameError_nonneg X)]
    have hmom' : 12/5 + 3*g^2/7 ≤ moment X 4 := by
      rw [hg_sq]
      exact hmom
    have hframeA_pos := frameA_pos_le_14 hg0 hg14
    have hframeA_le := frameA_le_16_15 hg0
    have ha2 : (frameA g)^2 ≤ (16/15)^2 := by
      have h := mul_nonneg (sub_nonneg.mpr hframeA_le)
        (add_nonneg (le_of_lt hframeA_pos) (by norm_num : (0:ℝ) ≤ 16/15))
      nlinarith [h]
    have hbound : frameW g - moment X 4 ≤ 35/36*(frameA g)^2 := by
      unfold frameW
      nlinarith [hmom']
    have hbound2 : frameW g - moment X 4 ≤ 35/36*(16/15)^2 := by
      have hmul := mul_le_mul_of_nonneg_left ha2 (by norm_num : (0:ℝ) ≤ 35/36)
      linarith [hbound, hmul]
    have hconst : (35/36)*(16/15 : ℝ)^2 ≤ (9/10)*(4/3) := by norm_num
    calc frameW g - moment X 4 ≤ 35/36*(16/15)^2 := hbound2
      _ ≤ (9/10)*(4/3) := hconst
      _ ≤ (9/10)*(‖∑ i : Fin 8, X i‖^2 + traceFree3Sq X) :=
          mul_le_mul_of_nonneg_left hLge (by norm_num)

private lemma bound_Wg_le0996 (hM419 : M419)
    (X : Points 8) (hX : Configuration X) (g b : ℝ)
    (hg : g = Real.sqrt (frameError X)) (hg0 : 0 ≤ g) (hgb : g ≤ b)
    (hb_hi : b < 707/1000)
    (hL : ‖∑ i : Fin 8, X i‖^2 + traceFree3Sq X < 4/3) :
    frameW g - moment X 4 ≤
      (996/1000)*(2*traceFree3Sq X + ‖∑ i : Fin 8, X i‖^2/5) := by
  have hU : UnitPoints X := hX.2
  have hg14 : g ≤ 14/10 := by linarith
  have hlam_pos := lambdaLow_pos X hU g hg hg14 hL
  have hframeA_pos := frameA_pos_le_14 hg0 hg14
  have hlam_lb := lambdaLow_lower X hU g hg hL
  have hcoef := coeff_bound X g hg0 hg14 hlam_lb
  have hcoef_nonneg : 0 ≤ 35*frameA g/(18*lambdaLow X) :=
    div_nonneg (mul_nonneg (by norm_num) (le_of_lt hframeA_pos))
      (mul_nonneg (by norm_num) (le_of_lt hlam_pos))
  have hmix_nonneg : 0 ≤ (mixedBound X)^2 := sq_nonneg _
  have h419 := hM419 X hX hlam_pos
  dsimp only at h419
  rw [← hg] at h419
  have h419' := h419 hframeA_pos
  have hstep1 : frameW g - moment X 4 ≤
      (855/1000)*(mixedBound X)^2 := by
    calc frameW g - moment X 4 ≤
          (35*frameA g/(18*lambdaLow X))*(mixedBound X)^2 := h419'
      _ ≤ (855/1000)*(mixedBound X)^2 :=
          mul_le_mul_of_nonneg_right hcoef hmix_nonneg
  have hmixb := mixedBound_sq_le2 X hU g b hg hg0 hgb hb_hi
  have hnonneg : 0 ≤ 2*traceFree3Sq X + ‖∑ i : Fin 8, X i‖^2/5 := by
    have hr := traceFree3Sq_nonneg X hU
    have hs := sq_nonneg (‖∑ i : Fin 8, X i‖)
    nlinarith
  have hnum : (855/1000)*(3/10 + 5*(4154/10000)^2) ≤ (996/1000 : ℝ) := by
    norm_num
  calc frameW g - moment X 4 ≤ (855/1000)*(mixedBound X)^2 := hstep1
    _ ≤ (855/1000)*((3/10 + 5*(4154/10000)^2)*
          (2*traceFree3Sq X + ‖∑ i : Fin 8, X i‖^2/5)) :=
        mul_le_mul_of_nonneg_left hmixb (by norm_num)
    _ = ((855/1000)*(3/10 + 5*(4154/10000)^2))*
          (2*traceFree3Sq X + ‖∑ i : Fin 8, X i‖^2/5) := by ring
    _ ≤ (996/1000)*(2*traceFree3Sq X + ‖∑ i : Fin 8, X i‖^2/5) :=
        mul_le_mul_of_nonneg_right hnum hnonneg

theorem verifiedM420 (hM418 : M418) (hM419 : M419) : M420 := by
  intro X hX
  dsimp only
  let g : ℝ := Real.sqrt (frameError X)
  let b : ℝ := Real.sqrt 96 * (1/3 - sqMin)
  let s : ℝ := ‖∑ i : Fin 8, X i‖^2
  let r : ℝ := traceFree3Sq X
  change frameW (min g b) - moment X 4 ≤
      0.9*(s+r)+0.1*max 0 (g^2-b^2) ∧
    (g ≤ b → s+r < 4/3 →
      frameW g - moment X 4 ≤ 0.996*(2*r+s/5))
  have hU : UnitPoints X := hX.2
  have hg0 : 0 ≤ g := by dsimp [g]; exact Real.sqrt_nonneg _
  have hb : (706/1000 : ℝ) < b ∧ b < 707/1000 := by
    dsimp [b]
    exact b_bounds
  have hb0 : 0 ≤ b := by linarith [hb.1]
  have hs0 : 0 ≤ s := by dsimp [s]; exact sq_nonneg _
  have hr0 : 0 ≤ r := by dsimp [r]; exact traceFree3Sq_nonneg X hU
  constructor
  · by_cases hg14 : g ≤ 14/10
    · have hWg09 := bound_Wg_le09 hM418 hM419 X hX g rfl hg0 hg14
      have hWg09' : frameW g - moment X 4 ≤ (9/10)*(s+r) := by
        simpa [s, r] using hWg09
      by_cases hgb : g ≤ b
      · have hg2le : g^2 ≤ b^2 := by
          have hprod := mul_nonneg (sub_nonneg.mpr hgb) (by linarith : 0 ≤ g + b)
          nlinarith [hprod]
        have hmin : min g b = g := min_eq_left hgb
        have hmax : max 0 (g^2-b^2) = 0 := max_eq_left (by linarith)
        rw [hmin, hmax]
        nlinarith [hWg09']
      · have hbg : b < g := lt_of_not_ge hgb
        have hg2ge : b^2 ≤ g^2 := by
          have hprod := mul_pos (sub_pos.mpr hbg) (by linarith : 0 < g + b)
          nlinarith [hprod]
        have hmin : min g b = b := min_eq_right (le_of_lt hbg)
        have hmax : max 0 (g^2-b^2) = g^2-b^2 := max_eq_right (by linarith)
        rw [hmin, hmax]
        have hdiff := frameW_diff_bound hb.1 hb.2 hbg hg14
        nlinarith [hWg09', hdiff]
    · have hg_gt : 14/10 < g := lt_of_not_ge hg14
      have hgb_gt : b < g := by linarith [hb.2]
      have hmin : min g b = b := min_eq_right (le_of_lt hgb_gt)
      have hmax : max 0 (g^2-b^2) = g^2-b^2 := by
        have hprod := mul_pos (sub_pos.mpr hgb_gt) (by linarith : 0 < g + b)
        have hpos : 0 ≤ g^2 - b^2 := by nlinarith [hprod]
        exact max_eq_right hpos
      rw [hmin, hmax]
      have hlarge := bound_Wb_large hM418 X hX g b rfl hb.1 hb.2 hg_gt
      have hLnonneg : 0 ≤ 9/10*(s+r) := by nlinarith [hs0, hr0]
      linarith [hlarge, hLnonneg]
  · intro hgb hL
    have hb_hi := hb.2
    have hW996 := bound_Wg_le0996 hM419 X hX g b rfl hg0 hgb hb_hi hL
    have hW996' : frameW g - moment X 4 ≤ (996/1000)*(2*r+s/5) := by
      simpa [s, r] using hW996
    nlinarith [hW996']

end Sphere.Proofs
