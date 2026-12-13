import SphereTasks.Part1B

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M121Work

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

end M121Work
open M121Work

theorem verifiedM121 : M121 := by
  intro n k X hX
  have htensor : tensorSq X k = ∑ i : Fin n, ∑ l : Fin n, ⟪X i, X l⟫ ^ k := by
    unfold tensorSq
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hprod :
        ∑ a : Fin k → Fin 3, (∏ j : Fin k, X i (a j)) * (∏ j : Fin k, X l (a j)) =
        ∑ a : Fin k → Fin 3, ∏ j : Fin k, (X i (a j) * X l (a j)) :=
      Finset.sum_congr rfl fun a _ => (Finset.prod_mul_distrib).symm
    rw [hprod, sum_prod_mul_eq_inner_pow (X i) (X l) k]
  have hsplit := sum_all_pairs_eq (fun i j : Fin n => ⟪X i, X j⟫ ^ k)
    (fun i j => by rw [real_inner_comm])
  have hdiag : ∑ i : Fin n, ⟪X i, X i⟫ ^ k = (n : ℝ) := by
    have h1 (i : Fin n) : ⟪X i, X i⟫ ^ k = 1 := by
      rw [real_inner_self_eq_norm_sq, hX i]
      norm_num
    calc
      ∑ i : Fin n, ⟪X i, X i⟫ ^ k = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ => h1 i
      _ = (n : ℝ) := by simp
  have hmom : moment X k = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), ⟪X i, X j⟫ ^ k :=
    rfl
  linarith [htensor, hsplit, hdiag, hmom]

end Sphere.Proofs
