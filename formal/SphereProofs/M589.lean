import SphereTasks.Part5B

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M589Work

private lemma height :
    0 < codeQ ∧ codeQ < 1 ∧ (1 - codeQ) * (Real.sqrt 2 / 2) = 2 * codeQ := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hd : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  unfold codeQ
  refine ⟨one_div_pos.mpr hd, (div_lt_iff₀ hd).mpr (by linarith), ?_⟩
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

-- The two labellings list the very same points: the even indices form the top ring.
private def rings : Equiv.Perm (Fin 8) where
  toFun := ![0, 4, 1, 5, 2, 6, 3, 7]
  invFun := ![0, 2, 4, 6, 1, 3, 5, 7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private lemma reorder (i : Fin 8) : optEight i = antiprism codeQ (rings i) := by
  fin_cases i <;> norm_num [optEight, antiprism, rings] <;> congr 1 <;> ring

-- The two heights have the same horizontal radius.
private lemma polar_dot {z w : ℝ} (a b : ℝ) (hz : z ^ 2 = codeQ) (hw : w ^ 2 = codeQ) :
    ⟪polar z a, polar w b⟫ = z * w + (1 - codeQ) * Real.cos (b - a) := by
  have hcoord (x y : E) : ⟪x, y⟫ = ∑ k : Fin 3, x k * y k := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcoord, Fin.sum_univ_three]
  unfold polar
  rw [hz, hw, Real.cos_sub]
  let r := Real.sqrt (1 - codeQ)
  change r * Real.cos a * (r * Real.cos b) + r * Real.sin a * (r * Real.sin b) + z * w = _
  have hr : r ^ 2 = 1 - codeQ := Real.sq_sqrt (sub_nonneg.mpr height.2.1.le)
  rw [← hr]
  ring

private lemma step (d : Fin 8) : (-1 : ℝ) ^ d.val * codeQ +
    (1 - codeQ) * Real.cos (d.val * (Real.pi / 4)) = eightStepValue d := by
  have h2 : Real.cos (2 * (Real.pi / 4)) = 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have h3 : Real.cos (3 * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  have h4 : Real.cos (4 * (Real.pi / 4)) = -1 := by
    rw [show 4 * (Real.pi / 4) = Real.pi by ring, Real.cos_pi]
  have h5 : Real.cos (5 * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    rw [show 5 * (Real.pi / 4) = Real.pi / 4 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_four]
  have h6 : Real.cos (6 * (Real.pi / 4)) = 0 := by
    rw [show 6 * (Real.pi / 4) = 2 * (Real.pi / 4) + Real.pi by ring,
      Real.cos_add_pi, h2, neg_zero]
  have h7 : Real.cos (7 * (Real.pi / 4)) = Real.sqrt 2 / 2 := by
    rw [show 7 * (Real.pi / 4) = 3 * (Real.pi / 4) + Real.pi by ring,
      Real.cos_add_pi, h3, neg_neg]
  fin_cases d <;>
    norm_num [eightStepValue, Real.cos_pi_div_four, h2, h3, h4, h5, h6, h7] <;>
    linarith only [height.2.2]

private lemma forward (i j : Fin 8) (hij : i ≤ j) :
    ⟪optEight i, optEight j⟫ = eightStepValue (j - i) := by
  have hs (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hz (k : ℕ) : ((-1 : ℝ) ^ k * Real.sqrt codeQ) ^ 2 = codeQ := by
    rw [mul_pow, hs, Real.sq_sqrt height.1.le, one_mul]
  have hdiff : (j - i).val + i.val = j.val := by
    rw [Fin.sub_val_of_le hij, Nat.sub_add_cancel (show i.val ≤ j.val from hij)]
  have ha : (j.val : ℝ) * (Real.pi / 4) - i.val * (Real.pi / 4) =
      (j - i).val * (Real.pi / 4) := by
    have h : ((j - i).val : ℝ) + i.val = j.val := by exact_mod_cast hdiff
    rw [← h]; ring
  have hp : (-1 : ℝ) ^ j.val = (-1 : ℝ) ^ (j - i).val * (-1 : ℝ) ^ i.val := by
    rw [← pow_add, hdiff]
  unfold optEight
  rw [polar_dot _ _ (hz _) (hz _), ha, ← step, hp]
  congr 1
  calc
    _ = (-1 : ℝ) ^ (j - i).val * ((-1 : ℝ) ^ i.val) ^ 2 * (Real.sqrt codeQ) ^ 2 := by ring
    _ = _ := by rw [hs, Real.sq_sqrt height.1.le, mul_one]

private lemma table (i j : Fin 8) : ⟪optEight i, optEight j⟫ = eightStepValue (j-i) := by
  rcases le_total i j with hij | hji
  · exact forward i j hij
  · have hs (d : Fin 8) : eightStepValue (-d) = eightStepValue d := by
      fin_cases d <;> rfl
    rw [real_inner_comm, forward j i hji, ← neg_sub j i, hs]

end M589Work
open M589Work

theorem verifiedM589 : M589 := by
  have hunit (i : Fin 8) : ‖optEight i‖ = 1 := by
    have h := table i i
    rw [real_inner_self_eq_norm_sq, sub_self] at h
    change ‖optEight i‖ ^ 2 = 1 at h
    nlinarith [norm_nonneg (optEight i)]
  have hbound (i j : Fin 8) (hne : i ≠ j) : ⟪optEight i, optEight j⟫ ≤ codeQ := by
    rw [table]
    have hb (d : Fin 8) (hd : d ≠ 0) : eightStepValue d ≤ codeQ := by
      have h3 : -3 * codeQ ≤ codeQ := by linarith [height.1]
      have h4 : 2 * codeQ - 1 ≤ codeQ := by linarith [height.2.1]
      fin_cases d
      · exact (hd rfl).elim
      · exact le_rfl
      · exact le_rfl
      · exact h3
      · exact h4
      · exact h3
      · exact le_rfl
      · exact le_rfl
    exact hb _ (sub_ne_zero.mpr hne.symm)
  refine ⟨⟨?_, hunit⟩, ⟨fun i j hij => hbound i j hij.ne, ?_⟩, ⟨rings, reorder⟩, table⟩
  · intro i j he
    by_contra hne
    have h := hbound i j hne
    rw [he, real_inner_self_eq_norm_sq, hunit, one_pow] at h
    exact height.2.1.not_ge h
  · exact ⟨0, 1, by decide, (table 0 1).symm⟩

end Sphere.Proofs
