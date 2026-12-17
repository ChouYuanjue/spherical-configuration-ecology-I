import SphereTasks.Part4
import SphereTasks.Part1B

/-!
Elementary finite tensor sums adapted from formal/SphereProofs/M121.lean,
by qq290637843, upstream PR #453 (CC BY-NC 4.0). No proof module is imported.
-/
namespace Sphere.Proofs.M440Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private def splitHead (k : ℕ) : (Fin (k + 1) → Fin 3) ≃ Fin 3 × (Fin k → Fin 3) where
  toFun f := (f 0, fun j => f j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext (Fin.cases rfl (fun _ => rfl))
  right_inv _ := Prod.ext rfl (funext (fun _ => rfl))

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma sum_prod_mul_eq_inner_pow (x y : E) :
    ∀ k : ℕ, ∑ a : Fin k → Fin 3, ∏ j : Fin k, (x (a j) * y (a j)) = ⟪x, y⟫ ^ k
  | 0 => by simp
  | k + 1 => by
      have hsplit :
          ∑ a : Fin (k + 1) → Fin 3, ∏ j : Fin (k + 1), (x (a j) * y (a j)) =
          ∑ p : Fin 3 × (Fin k → Fin 3),
            (x p.1 * y p.1) * ∏ j : Fin k, (x (p.2 j) * y (p.2 j)) := by
        refine Fintype.sum_equiv (splitHead k) _ _ fun f => ?_
        simpa [splitHead] using Fin.prod_univ_succ (fun j : Fin (k + 1) => x (f j) * y (f j))
      rw [hsplit, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_prod_mul_eq_inner_pow x y k, ← inner_eq_sum_fin3 x y, pow_succ']

lemma sum_all_pairs_eq {n : ℕ} (g : Fin n → Fin n → ℝ) (hsym : ∀ i j, g i j = g j i) :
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


private def wordOne : (Fin 1 → Fin 3) ≃ Fin 3 where
  toFun f := f 0
  invFun a _ := a
  left_inv f := funext fun i => by fin_cases i; rfl
  right_inv _ := rfl

private def wordTwo : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := funext fun i => by fin_cases i <;> rfl
  right_inv _ := Prod.ext rfl rfl

private def wordThree : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 where
  toFun f := (f 0, f 1, f 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv f := funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl

private lemma moment_tensor {n : ℕ} (X : Points n) (k : ℕ)
    (hX : UnitPoints X) : tensorSq X k = (n : ℝ) + 2 * moment X k := by
  classical
  have hcalc : tensorSq X k = ∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ ^ k := by
    unfold tensorSq
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (Finset.sum_congr rfl fun a _ => (Finset.prod_mul_distrib).symm).trans ?_
    exact sum_prod_mul_eq_inner_pow (X i) (X j) k
  rw [hcalc, sum_all_pairs_eq _ (fun i j => by rw [real_inner_comm])]
  have hn (i : Fin n) : ‖X i‖ = 1 := hX i
  simp [hn, moment, Energy, dot]

private lemma tensor_one (X : Points 8) :
    tensorSq X 1 = ∑ a : Fin 3, (∑ i : Fin 8, X i a) ^ 2 := by
  unfold tensorSq
  refine Fintype.sum_equiv wordOne _ _ fun f => ?_
  simp [wordOne]

private lemma tensor_two (X : Points 8) :
    tensorSq X 2 = ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2 := by
  unfold tensorSq
  calc
    _ = ∑ p : Fin 3 × Fin 3, (∑ i : Fin 8, X i p.1 * X i p.2)^2 := by
      refine Fintype.sum_equiv wordTwo _ _ fun f => ?_
      change (∑ i, ∏ j, X i (f j))^2 = (∑ i, X i (f 0) * X i (f 1))^2
      simp [Fin.prod_univ_two]
    _ = _ := Fintype.sum_prod_type _

private lemma tensor_three (X : Points 8) :
    tensorSq X 3 = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      (∑ i : Fin 8, X i a * X i b * X i c) ^ 2 := by
  unfold tensorSq
  calc
    _ = ∑ p : Fin 3 × (Fin 3 × Fin 3),
        (∑ i : Fin 8, X i p.1 * X i p.2.1 * X i p.2.2) ^ 2 := by
      refine Fintype.sum_equiv wordThree _ _ fun f => ?_
      change (∑ i, ∏ j, X i (f j))^2 =
        (∑ i, X i (f 0) * X i (f 1) * X i (f 2))^2
      simp [Fin.prod_univ_succ, mul_assoc]
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]

private lemma tensor_two_lower (X : Points 8) (hX : UnitPoints X) :
    64 / 3 ≤ tensorSq X 2 := by
  let A (a b : Fin 3) := ∑ i, X i a * X i b
  have htrace : ∑ a, A a a = 8 := by
    dsimp [A]
    rw [Finset.sum_comm]
    have hi (i : Fin 8) : ∑ a : Fin 3, X i a * X i a = 1 := by
      rw [← inner_eq_sum_fin3, real_inner_self_eq_norm_sq, hX i]
      norm_num
    simp [hi]
  have hd (a : Fin 3) :
      (A a a)^2 ≤ ∑ b : Fin 3, (A a b)^2 :=
    Finset.single_le_sum (f := fun b : Fin 3 => (A a b)^2)
      (fun b _ => sq_nonneg (A a b)) (Finset.mem_univ a)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun a _ => hd a)
  rw [tensor_two]
  change 64 / 3 ≤ ∑ a : Fin 3, ∑ b : Fin 3, (A a b)^2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at htrace h ⊢
  let a : Fin 3 := Fin.succ (0 : Fin 2)
  let b : Fin 3 := Fin.succ (Fin.succ (0 : Fin 1))
  exact (show 64 / 3 ≤ A 0 0 ^ 2 + (A a a ^ 2 + A b b ^ 2) by
    have ht : A 0 0 + (A a a + A b b) = 8 := htrace
    nlinarith only [ht, sq_nonneg (A 0 0-8/3), sq_nonneg (A a a-8/3), sq_nonneg (A b b-8/3)]).trans h

lemma lower_moments (X Y : Points 8) (hX : Configuration X)
    (hY : Configuration Y) (hy : Design3 Y) :
    moment Y 1 ≤ moment X 1 ∧ moment Y 2 ≤ moment X 2 ∧ moment Y 3 ≤ moment X 3 := by
  have y1 : tensorSq Y 1 = 0 := by
    rw [tensor_one]
    have hy1 (a : Fin 3) : ∑ i, Y i a = 0 := by
      simpa using congrArg (fun x : E => x a) hy.1.1
    simp [hy1]
  have y2 : tensorSq Y 2 = 64 / 3 := by
    rw [tensor_two]
    simp only [hy.1.2, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num
  have y3 : tensorSq Y 3 = 0 := by
    rw [tensor_three]
    simp [hy.2]
  have hy1 := moment_tensor Y 1 hY.2
  have hy2 := moment_tensor Y 2 hY.2
  have hy3 := moment_tensor Y 3 hY.2
  have hx1 := moment_tensor X 1 hX.2
  have hx2 := moment_tensor X 2 hX.2
  have hx3 := moment_tensor X 3 hX.2
  have hmin := tensor_two_lower X hX.2
  have hnon (d : ℕ) : 0 ≤ tensorSq X d := by unfold tensorSq; positivity
  norm_num at hy1 hy2 hy3 hx1 hx2 hx3
  exact ⟨by linarith [hnon 1], by linarith, by linarith [hnon 3]⟩

lemma unit_inner_bounds {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    -1 ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at h
  exact abs_le.mp h

lemma normalized_energy {n : ℕ} (X : Points n) (k : ℕ) :
    Energy (dot fun t => ((3 / 4 : ℝ) * (1+t)) ^ k) X =
      (3 / 4 : ℝ) ^ k * shiftSum X k := by
  simp only [Energy, dot, shiftSum, mul_pow, Finset.mul_sum]

lemma cubic_energy {n : ℕ} (X : Points n) (c d e f : ℝ) :
    Energy (dot fun t => c + d*t + e*t^2 + f*t^3) X =
      Energy (dot fun _ => c) (0 : Points n) +
        d * moment X 1 + e * moment X 2 + f * moment X 3 := by
  simp only [Energy, dot, moment, pow_one, Finset.sum_add_distrib, Finset.mul_sum]

lemma shift_one (X : Points 8) :
    shiftSum X 1 = Energy (dot fun _ => 1) (0 : Points 8) + moment X 1 := by
  simpa [shiftSum] using cubic_energy X 1 1 0 0

lemma shift_two (X : Points 8) :
    shiftSum X 2 = Energy (dot fun _ => 1) (0 : Points 8) + 2 * moment X 1 + moment X 2 := by
  have e (t : ℝ) : (1+t)^2 = 1 + 2*t + t^2 := by ring
  simp only [shiftSum, moment, Energy, dot, e, Finset.sum_add_distrib,
    Finset.mul_sum, pow_one]

lemma shift_three (X : Points 8) :
    shiftSum X 3 = Energy (dot fun _ => 1) (0 : Points 8) +
      3*moment X 1 + 3*moment X 2 + moment X 3 := by
  have e (t : ℝ) : (1+t)^3 = 1 + 3*t + 3*t^2 + t^3 := by ring
  simp only [shiftSum, moment, Energy, dot, e, Finset.sum_add_distrib,
    Finset.mul_sum, pow_one]

end Sphere.Proofs.M440Work
