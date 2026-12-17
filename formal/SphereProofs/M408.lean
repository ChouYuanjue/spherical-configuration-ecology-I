import SphereTasks.Part1B
import SphereTasks.Part4

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M408Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma sum_coord_sq_fin3 (x : E) (hx : ‖x‖ = 1) :
    ∑ b : Fin 3, x b * x b = 1 := by
  rw [← inner_eq_sum_fin3, real_inner_self_eq_norm_sq, hx]
  norm_num

private lemma sum_fin3_sq (x : E) (hx : ‖x‖ = 1) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have h := sum_coord_sq_fin3 x hx
  rw [Fin.sum_univ_three] at h
  nlinarith [h]

private def fin3Equiv : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 where
  toFun f := (f 0, f 1, f 2)
  invFun p := fun i => if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
  left_inv f := by
    funext i
    fin_cases i <;> simp
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    simp

private lemma tensorSq_three_eq (n : ℕ) (X : Points n) :
    tensorSq X 3 =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (∑ i : Fin n, X i a * X i b * X i c) ^ 2 := by
  unfold tensorSq
  refine (Fintype.sum_equiv fin3Equiv
    (fun f : Fin 3 → Fin 3 => (∑ i : Fin n, ∏ j : Fin 3, X i (f j)) ^ 2)
    (fun p : Fin 3 × Fin 3 × Fin 3 =>
      (∑ i : Fin n, X i p.1 * X i p.2.1 * X i p.2.2) ^ 2) ?_).trans ?_
  · intro f
    simp [fin3Equiv, Fin.prod_univ_three]
  · simp only [Fintype.sum_prod_type]

private def Scoord {n : ℕ} (X : Points n) (a : Fin 3) : ℝ := ∑ i, X i a
private def Tcoord {n : ℕ} (X : Points n) (a b c : Fin 3) : ℝ :=
  ∑ i, X i a * X i b * X i c
private def Hcoord {n : ℕ} (X : Points n) (a b c : Fin 3) : ℝ :=
  Tcoord X a b c -
    (Scoord X a * (if b = c then (1 : ℝ) else 0) +
     Scoord X b * (if a = c then (1 : ℝ) else 0) +
     Scoord X c * (if a = b then (1 : ℝ) else 0)) / 5

private lemma norm_sum_eq (n : ℕ) (X : Points n) :
    ‖∑ i, X i‖ ^ 2 = ∑ a : Fin 3, (Scoord X a) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Scoord, sq]

private lemma T_trace {n : ℕ} {X : Points n} (hX : UnitPoints X) (a : Fin 3) :
    ∑ b : Fin 3, Tcoord X a b b = Scoord X a := by
  unfold Tcoord Scoord
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (∑ b : Fin 3, X i a * X i b * X i b) =
      X i a * (∑ b : Fin 3, X i b * X i b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [h1, sum_coord_sq_fin3 (X i) (hX i), mul_one]

private lemma T_symm12 {n : ℕ} (X : Points n) (a b c : Fin 3) :
    Tcoord X a b c = Tcoord X b a c := by
  unfold Tcoord
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma T_symm13 {n : ℕ} (X : Points n) (a b c : Fin 3) :
    Tcoord X a b c = Tcoord X c b a := by
  unfold Tcoord
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma T_symm23 {n : ℕ} (X : Points n) (a b c : Fin 3) :
    Tcoord X a b c = Tcoord X a c b := by
  unfold Tcoord
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma H_trace {n : ℕ} {X : Points n} (hX : UnitPoints X) (a : Fin 3) :
    ∑ b : Fin 3, Hcoord X a b b = 0 := by
  have hT := T_trace hX a
  rw [Fin.sum_univ_three] at hT
  rw [Fin.sum_univ_three]
  unfold Hcoord
  fin_cases a <;> simp at hT ⊢ <;> linarith


private lemma H_symm12 {n : ℕ} (X : Points n) (a b c : Fin 3) :
    Hcoord X a b c = Hcoord X b a c := by
  unfold Hcoord
  rw [T_symm12 X a b c]
  by_cases hbc : b = c <;> by_cases hac : a = c <;> by_cases hab : a = b <;>
    simp [hbc, hac, hab, eq_comm] <;> ring

private lemma H_symm23 {n : ℕ} (X : Points n) (a b c : Fin 3) :
    Hcoord X a b c = Hcoord X a c b := by
  unfold Hcoord
  rw [T_symm23 X a b c]
  by_cases hbc : b = c <;> by_cases hac : a = c <;> by_cases hab : a = b <;>
    simp [hbc, hac, hab, eq_comm] <;> ring

private lemma H_symm13 {n : ℕ} (X : Points n) (a b c : Fin 3) :
    Hcoord X a b c = Hcoord X c b a := by
  calc Hcoord X a b c = Hcoord X b a c := H_symm12 X a b c
    _ = Hcoord X b c a := H_symm23 X b a c
    _ = Hcoord X c b a := H_symm12 X b c a


private def Pcoord {n : ℕ} (X : Points n) (a b c : Fin 3) : ℝ :=
  (Scoord X a * (if b = c then (1 : ℝ) else 0) +
   Scoord X b * (if a = c then (1 : ℝ) else 0) +
   Scoord X c * (if a = b then (1 : ℝ) else 0)) / 5

private lemma P_norm_sq {n : ℕ} (X : Points n) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Pcoord X a b c) ^ 2 =
      (3 / 5 : ℝ) * ∑ a : Fin 3, (Scoord X a) ^ 2 := by
  simp only [Pcoord, Fin.sum_univ_three]
  simp
  ring


private lemma T_P_inner {n : ℕ} {X : Points n} (hX : UnitPoints X) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Tcoord X a b c * Pcoord X a b c =
      (3 / 5 : ℝ) * ∑ a : Fin 3, (Scoord X a) ^ 2 := by
  have h1 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Tcoord X a b c * (Scoord X a * (if b = c then (1 : ℝ) else 0))) =
      ∑ a : Fin 3, (Scoord X a) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∀ b : Fin 3,
        (∑ c : Fin 3, Tcoord X a b c * (Scoord X a * (if b = c then (1 : ℝ) else 0))) =
          Tcoord X a b b * Scoord X a := by
      intro b
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb
        have hbc : b ≠ c := fun h => hcb h.symm
        simp [hbc]
      · intro hb; simp at hb
    simp_rw [hinner]
    rw [← Finset.sum_mul, T_trace hX a]
    ring
  have h2 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Tcoord X a b c * (Scoord X b * (if a = c then (1 : ℝ) else 0))) =
      ∑ a : Fin 3, (Scoord X a) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hinner : ∀ a : Fin 3,
        (∑ c : Fin 3, Tcoord X a b c * (Scoord X b * (if a = c then (1 : ℝ) else 0))) =
          Tcoord X a b a * Scoord X b := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca
        have hac : a ≠ c := fun h => hca h.symm
        simp [hac]
      · intro ha; simp at ha
    simp_rw [hinner]
    have hsym : ∑ a : Fin 3, Tcoord X a b a = ∑ a : Fin 3, Tcoord X b a a := by
      refine Finset.sum_congr rfl fun a _ => T_symm12 X a b a
    rw [← Finset.sum_mul, hsym, T_trace hX b]
    ring
  have h3 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Tcoord X a b c * (Scoord X c * (if a = b then (1 : ℝ) else 0))) =
      ∑ a : Fin 3, (Scoord X a) ^ 2 := by
    have hexp : ∀ a b : Fin 3,
        (∑ c : Fin 3, Tcoord X a b c * (Scoord X c * (if a = b then (1 : ℝ) else 0))) =
          (if a = b then (1 : ℝ) else 0) * (∑ c : Fin 3, Tcoord X a b c * Scoord X c) := by
      intro a b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hexp]
    have hdiag : (∑ a : Fin 3, ∑ b : Fin 3,
        (if a = b then (1 : ℝ) else 0) * (∑ c : Fin 3, Tcoord X a b c * Scoord X c)) =
        ∑ a : Fin 3, ∑ c : Fin 3, Tcoord X a a c * Scoord X c := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have hab : a ≠ b := fun h => hba h.symm
        simp [hab]
      · intro ha; simp at ha
    rw [hdiag, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsym : ∑ a : Fin 3, Tcoord X a a c = ∑ a : Fin 3, Tcoord X c a a := by
      refine Finset.sum_congr rfl fun a _ => T_symm13 X a a c
    rw [← Finset.sum_mul, hsym, T_trace hX c]
    ring
  have hexpand : ∀ a b c : Fin 3, Tcoord X a b c * Pcoord X a b c =
      (Tcoord X a b c * (Scoord X a * (if b = c then (1 : ℝ) else 0)) +
       Tcoord X a b c * (Scoord X b * (if a = c then (1 : ℝ) else 0)) +
       Tcoord X a b c * (Scoord X c * (if a = b then (1 : ℝ) else 0))) / 5 := by
    intro a b c
    unfold Pcoord
    ring
  simp_rw [hexpand]
  simp_rw [add_div]
  simp only [Finset.sum_add_distrib]
  simp_rw [← Finset.sum_div]
  rw [h1, h2, h3]
  ring

private lemma tensorSq_three_decomp {n : ℕ} {X : Points n} (hX : UnitPoints X) :
    tensorSq X 3 =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Hcoord X a b c) ^ 2) +
        (3 / 5 : ℝ) * ‖∑ i, X i‖ ^ 2 := by
  rw [tensorSq_three_eq, norm_sum_eq]
  change (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Tcoord X a b c) ^ 2) =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Hcoord X a b c) ^ 2) +
        (3 / 5 : ℝ) * ∑ a : Fin 3, (Scoord X a) ^ 2
  have hH : ∀ a b c : Fin 3, Hcoord X a b c = Tcoord X a b c - Pcoord X a b c := by
    intro a b c; rfl
  simp_rw [hH]
  have hsq : ∀ a b c : Fin 3, (Tcoord X a b c - Pcoord X a b c) ^ 2 =
      (Tcoord X a b c) ^ 2 - 2 * (Tcoord X a b c * Pcoord X a b c) + (Pcoord X a b c) ^ 2 := by
    intro a b c; ring
  simp_rw [hsq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [P_norm_sq, T_P_inner hX]
  ring


private lemma cauchy22 (f g : Fin 3 → Fin 3 → ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, f a b * g a b) ^ 2 ≤
      (∑ a : Fin 3, ∑ b : Fin 3, (f a b) ^ 2) *
        (∑ a : Fin 3, ∑ b : Fin 3, (g a b) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin 3 × Fin 3 => f p.1 p.2)
    (fun p : Fin 3 × Fin 3 => g p.1 p.2)
  simpa only [Fintype.sum_prod_type] using h

private lemma cauchy33 (f g : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f a b c * g a b c) ^ 2 ≤
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (f a b c) ^ 2) *
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (g a b c) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin 3 × Fin 3 × Fin 3 => f p.1 p.2.1 p.2.2)
    (fun p : Fin 3 × Fin 3 × Fin 3 => g p.1 p.2.1 p.2.2)
  simpa only [Fintype.sum_prod_type] using h

private def p2 (e : E) (a b : Fin 3) : ℝ :=
  e a * e b - (if a = b then (1 / 3 : ℝ) else 0)

private lemma p2_norm_sq {e : E} (he : ‖e‖ = 1) :
    ∑ a : Fin 3, ∑ b : Fin 3, (p2 e a b) ^ 2 = 2 / 3 := by
  have h : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := sum_fin3_sq e he
  have hpoly : (∑ a : Fin 3, ∑ b : Fin 3, (p2 e a b) ^ 2) =
      (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2) ^ 2 -
        (2 / 3 : ℝ) * (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2) + 1 / 3 := by
    unfold p2
    simp only [Fin.sum_univ_three]
    norm_num
    ring
  rw [hpoly, h]
  norm_num


private def p3 (e : E) (a b c : Fin 3) : ℝ :=
  e a * e b * e c -
    (e a * (if b = c then (1 : ℝ) else 0) +
     e b * (if a = c then (1 : ℝ) else 0) +
     e c * (if a = b then (1 : ℝ) else 0)) / 5

private lemma p3_norm_sq {e : E} (he : ‖e‖ = 1) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (p3 e a b c) ^ 2 = 2 / 5 := by
  let X1 : Points 1 := fun _ => e
  have hX1 : UnitPoints X1 := fun _ => he
  have hdec := tensorSq_three_decomp (n := 1) (X := X1) hX1
  have hH : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Hcoord X1 a b c) ^ 2) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (p3 e a b c) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    simp [Hcoord, Tcoord, Scoord, p3, X1]
  have hS : ‖∑ i : Fin 1, X1 i‖ ^ 2 = 1 := by
    have hsum : (∑ i : Fin 1, X1 i) = e := by simp [X1]
    rw [hsum, he]
    norm_num
  have htensor : tensorSq X1 3 = 1 := by
    rw [tensorSq_three_eq]
    have hterm : ∀ a b c : Fin 3,
        (∑ i : Fin 1, X1 i a * X1 i b * X1 i c) ^ 2 =
          (e a) ^ 2 * (e b) ^ 2 * (e c) ^ 2 := by
      intro a b c
      simp [X1]
      ring
    simp_rw [hterm]
    have htot : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (e a) ^ 2 * (e b) ^ 2 * (e c) ^ 2) =
        (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2) ^ 3 := by
      simp only [Fin.sum_univ_three]
      ring
    rw [htot, sum_fin3_sq e he]
    norm_num
  calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (p3 e a b c) ^ 2
      = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Hcoord X1 a b c) ^ 2 := hH.symm
    _ = tensorSq X1 3 - (3 / 5 : ℝ) * ‖∑ i : Fin 1, X1 i‖ ^ 2 := by linarith [hdec]
    _ = 1 - (3 / 5 : ℝ) * 1 := by rw [htensor, hS]
    _ = 2 / 5 := by norm_num


private def Acoord {n : ℕ} (X : Points n) (a b : Fin 3) : ℝ :=
  (∑ i : Fin n, X i a * X i b) - (if a = b then (n : ℝ) / 3 else 0)

private lemma frameError_eq_A {n : ℕ} (X : Points n) :
    frameError X = ∑ a : Fin 3, ∑ b : Fin 3, (Acoord X a b) ^ 2 := rfl

private lemma A_trace {n : ℕ} {X : Points n} (hX : UnitPoints X) :
    ∑ a : Fin 3, Acoord X a a = 0 := by
  unfold Acoord
  rw [Finset.sum_sub_distrib]
  have hsum : (∑ a : Fin 3, ∑ i : Fin n, X i a * X i a) = (n : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ i : Fin n, ∑ a : Fin 3, X i a * X i a = ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ => sum_coord_sq_fin3 (X i) (hX i)
      _ = (n : ℝ) := by simp
  rw [hsum]
  simp
  ring

private lemma A_contraction_bound {n : ℕ} {X : Points n} (hX : UnitPoints X)
    {e : E} (he : ‖e‖ = 1) :
    (∑ a : Fin 3, ∑ b : Fin 3, Acoord X a b * e a * e b) ^ 2 ≤
      (2 / 3 : ℝ) * frameError X := by
  have hzero : (∑ a : Fin 3, ∑ b : Fin 3,
      Acoord X a b * (if a = b then (1 / 3 : ℝ) else 0)) = 0 := by
    calc ∑ a : Fin 3, ∑ b : Fin 3,
          Acoord X a b * (if a = b then (1 / 3 : ℝ) else 0)
        = ∑ a : Fin 3, Acoord X a a * (1 / 3 : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba
            have hab : a ≠ b := fun h => hba h.symm
            simp [hab]
          · intro ha; simp at ha
      _ = (1 / 3 : ℝ) * ∑ a : Fin 3, Acoord X a a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [A_trace hX]; ring
  have heq : (∑ a : Fin 3, ∑ b : Fin 3, Acoord X a b * p2 e a b) =
      ∑ a : Fin 3, ∑ b : Fin 3, Acoord X a b * e a * e b := by
    have hterm : ∀ a b : Fin 3, Acoord X a b * p2 e a b =
        Acoord X a b * e a * e b -
          Acoord X a b * (if a = b then (1 / 3 : ℝ) else 0) := by
      intro a b; unfold p2; ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib]
    rw [hzero, sub_zero]
  have hcs := cauchy22 (fun a b : Fin 3 => Acoord X a b) (fun a b : Fin 3 => p2 e a b)
  rw [heq, p2_norm_sq he, ← frameError_eq_A] at hcs
  simpa [mul_comm] using hcs


private lemma H_p3_eq {n : ℕ} {X : Points n} (hX : UnitPoints X) (e : E) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Hcoord X a b c * p3 e a b c) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Hcoord X a b c * e a * e b * e c := by
  have hz1 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Hcoord X a b c * (e a * (if b = c then (1 : ℝ) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have hinner : ∀ b : Fin 3,
        (∑ c : Fin 3, Hcoord X a b c * (e a * (if b = c then (1 : ℝ) else 0))) =
          Hcoord X a b b * e a := by
      intro b
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb
        have hbc : b ≠ c := fun h => hcb h.symm
        simp [hbc]
      · intro hb; simp at hb
    simp_rw [hinner]
    rw [← Finset.sum_mul, H_trace hX a, zero_mul]
  have hz2 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Hcoord X a b c * (e b * (if a = c then (1 : ℝ) else 0))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hinner : ∀ a : Fin 3,
        (∑ c : Fin 3, Hcoord X a b c * (e b * (if a = c then (1 : ℝ) else 0))) =
          Hcoord X a b a * e b := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca
        have hac : a ≠ c := fun h => hca h.symm
        simp [hac]
      · intro ha; simp at ha
    simp_rw [hinner]
    have hsym : (∑ a : Fin 3, Hcoord X a b a * e b) =
        (∑ a : Fin 3, Hcoord X b a a) * e b := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [H_symm12 X a b a]
    rw [hsym, H_trace hX b, zero_mul]
  have hz3 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Hcoord X a b c * (e c * (if a = b then (1 : ℝ) else 0))) = 0 := by
    have hexp : ∀ a b : Fin 3,
        (∑ c : Fin 3, Hcoord X a b c * (e c * (if a = b then (1 : ℝ) else 0))) =
          (if a = b then (1 : ℝ) else 0) * (∑ c : Fin 3, Hcoord X a b c * e c) := by
      intro a b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hexp]
    have hdiag : (∑ a : Fin 3, ∑ b : Fin 3,
        (if a = b then (1 : ℝ) else 0) * (∑ c : Fin 3, Hcoord X a b c * e c)) =
        ∑ a : Fin 3, ∑ c : Fin 3, Hcoord X a a c * e c := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have hab : a ≠ b := fun h => hba h.symm
        simp [hab]
      · intro ha; simp at ha
    rw [hdiag, Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hsym : (∑ a : Fin 3, Hcoord X a a c * e c) =
        (∑ a : Fin 3, Hcoord X c a a) * e c := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [H_symm13 X a a c]
    rw [hsym, H_trace hX c, zero_mul]
  have hterm : ∀ a b c : Fin 3, Hcoord X a b c * p3 e a b c =
      Hcoord X a b c * e a * e b * e c -
        (Hcoord X a b c * (e a * (if b = c then (1 : ℝ) else 0)) +
         Hcoord X a b c * (e b * (if a = c then (1 : ℝ) else 0)) +
         Hcoord X a b c * (e c * (if a = b then (1 : ℝ) else 0))) / 5 := by
    intro a b c
    unfold p3
    ring
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib]
  have hz : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      (Hcoord X a b c * (e a * (if b = c then (1 : ℝ) else 0)) +
       Hcoord X a b c * (e b * (if a = c then (1 : ℝ) else 0)) +
       Hcoord X a b c * (e c * (if a = b then (1 : ℝ) else 0))) / 5) = 0 := by
    simp_rw [add_div]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.sum_div]
    rw [hz1, hz2, hz3]
    ring
  rw [hz, sub_zero]

private lemma H_contraction_bound {n : ℕ} {X : Points n} (hX : UnitPoints X)
    {e : E} (he : ‖e‖ = 1) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Hcoord X a b c * e a * e b * e c) ^ 2 ≤
      (2 / 5 : ℝ) *
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Hcoord X a b c) ^ 2) := by
  have heq := H_p3_eq (n := n) (X := X) hX e
  have hcs := cauchy33 (fun a b c : Fin 3 => Hcoord X a b c)
    (fun a b c : Fin 3 => p3 e a b c)
  rw [heq, p3_norm_sq he] at hcs
  simpa [mul_comm] using hcs


private lemma sum_sq_expand {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ a, f a) ^ 2 = ∑ a, ∑ b, f a * f b := by
  rw [sq, Finset.sum_mul_sum]

private lemma sum_cube_expand {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ a, f a) ^ 3 = ∑ a, ∑ b, ∑ c, f a * f b * f c := by
  calc (∑ a, f a) ^ 3 = (∑ a, f a) ^ 2 * (∑ c, f c) := by ring
    _ = (∑ a, ∑ b, f a * f b) * (∑ c, f c) := by rw [sum_sq_expand]
    _ = ∑ a, ∑ b, (f a * f b) * (∑ c, f c) := by
          simp_rw [Finset.sum_mul]
    _ = ∑ a, ∑ b, ∑ c, f a * f b * f c := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]

private lemma sum_inner_eq_S {n : ℕ} (X : Points n) (e : E) :
    (∑ i : Fin n, ⟪X i, e⟫) = ∑ a : Fin 3, Scoord X a * e a := by
  simp_rw [inner_eq_sum_fin3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Scoord, Finset.sum_mul]

private lemma sum_inner_sq_eq_A {n : ℕ} (X : Points n) (e : E) :
    (∑ i : Fin n, (⟪X i, e⟫) ^ 2) =
      ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin n, X i a * X i b) * e a * e b := by
  have hsq : ∀ i : Fin n, (⟪X i, e⟫) ^ 2 =
      ∑ a : Fin 3, ∑ b : Fin 3, (X i a * X i b) * e a * e b := by
    intro i
    rw [inner_eq_sum_fin3, sum_sq_expand]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hsq]
  calc ∑ i : Fin n, ∑ a : Fin 3, ∑ b : Fin 3, (X i a * X i b) * e a * e b
      = ∑ a : Fin 3, ∑ i : Fin n, ∑ b : Fin 3, (X i a * X i b) * e a * e b :=
        Finset.sum_comm
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin n, (X i a * X i b) * e a * e b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin n, X i a * X i b) * e a * e b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]

private lemma sum_inner_cube_eq_T {n : ℕ} (X : Points n) (e : E) :
    (∑ i : Fin n, (⟪X i, e⟫) ^ 3) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Tcoord X a b c * e a * e b * e c := by
  have hcube : ∀ i : Fin n, (⟪X i, e⟫) ^ 3 =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (X i a * X i b * X i c) * e a * e b * e c := by
    intro i
    rw [inner_eq_sum_fin3, sum_cube_expand]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  simp_rw [hcube]
  calc ∑ i : Fin n, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (X i a * X i b * X i c) * e a * e b * e c
      = ∑ a : Fin 3, ∑ i : Fin n, ∑ b : Fin 3, ∑ c : Fin 3,
          (X i a * X i b * X i c) * e a * e b * e c := Finset.sum_comm
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin n, ∑ c : Fin 3,
          (X i a * X i b * X i c) * e a * e b * e c := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ i : Fin n,
          (X i a * X i b * X i c) * e a * e b * e c := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Tcoord X a b c * e a * e b * e c := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => ?_
        rw [Tcoord, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]

private lemma S_contraction_bound {n : ℕ} (X : Points n) {e : E} (he : ‖e‖ = 1) :
    (∑ a : Fin 3, Scoord X a * e a) ^ 2 ≤ ‖∑ i, X i‖ ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a : Fin 3 => Scoord X a) (fun a : Fin 3 => e a)
  have he2 : ∑ a : Fin 3, e a ^ 2 = 1 := by
    simpa [sq] using sum_coord_sq_fin3 e he
  rw [he2, mul_one] at h
  rw [norm_sum_eq]
  exact h


private lemma sum_e_sq {e : E} (he : ‖e‖ = 1) :
    ∑ a : Fin 3, e a ^ 2 = 1 := by
  simpa [sq] using sum_coord_sq_fin3 e he

private lemma P_contraction {n : ℕ} (X : Points n) {e : E} (he : ‖e‖ = 1) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Pcoord X a b c * e a * e b * e c) =
      (3 / 5 : ℝ) * ∑ a : Fin 3, Scoord X a * e a := by
  have he2 := sum_e_sq he
  have h1 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Scoord X a * (if b = c then (1 : ℝ) else 0) * e a * e b * e c) =
      ∑ a : Fin 3, Scoord X a * e a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∀ b : Fin 3,
        (∑ c : Fin 3, Scoord X a * (if b = c then (1 : ℝ) else 0) * e a * e b * e c) =
          Scoord X a * e a * e b * e b := by
      intro b
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb
        have hbc : b ≠ c := fun h => hcb h.symm
        simp [hbc]
      · intro hb; simp at hb
    simp_rw [hinner]
    have hfac : (∑ b : Fin 3, Scoord X a * e a * e b * e b) =
        Scoord X a * e a * (∑ b : Fin 3, e b ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfac, he2, mul_one]
  have h2 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Scoord X b * (if a = c then (1 : ℝ) else 0) * e a * e b * e c) =
      ∑ a : Fin 3, Scoord X a * e a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hinner : ∀ a : Fin 3,
        (∑ c : Fin 3, Scoord X b * (if a = c then (1 : ℝ) else 0) * e a * e b * e c) =
          Scoord X b * e b * e a * e a := by
      intro a
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl, mul_one]
        ring
      · intro c _ hca
        have hac : a ≠ c := fun h => hca h.symm
        simp [hac]
      · intro ha; simp at ha
    simp_rw [hinner]
    have hfac : (∑ a : Fin 3, Scoord X b * e b * e a * e a) =
        Scoord X b * e b * (∑ a : Fin 3, e a ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hfac, he2, mul_one]
  have h3 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Scoord X c * (if a = b then (1 : ℝ) else 0) * e a * e b * e c) =
      ∑ a : Fin 3, Scoord X a * e a := by
    have hexp : ∀ a b : Fin 3,
        (∑ c : Fin 3, Scoord X c * (if a = b then (1 : ℝ) else 0) * e a * e b * e c) =
          (if a = b then (1 : ℝ) else 0) * (∑ c : Fin 3, Scoord X c * e c * e a * e b) := by
      intro a b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hexp]
    have hdiag : (∑ a : Fin 3, ∑ b : Fin 3,
        (if a = b then (1 : ℝ) else 0) * (∑ c : Fin 3, Scoord X c * e c * e a * e b)) =
        ∑ a : Fin 3, ∑ c : Fin 3, Scoord X c * e c * e a * e a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have hab : a ≠ b := fun h => hba h.symm
        simp [hab]
      · intro ha; simp at ha
    rw [hdiag, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hfac : (∑ a : Fin 3, Scoord X c * e c * e a * e a) =
        Scoord X c * e c * (∑ a : Fin 3, e a ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hfac, he2, mul_one]
  have hsum : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Pcoord X a b c * e a * e b * e c) =
      (1 / 5 : ℝ) * ((∑ a, ∑ b, ∑ c,
          Scoord X a * (if b = c then (1 : ℝ) else 0) * e a * e b * e c) +
        (∑ a, ∑ b, ∑ c,
          Scoord X b * (if a = c then (1 : ℝ) else 0) * e a * e b * e c) +
        (∑ a, ∑ b, ∑ c,
          Scoord X c * (if a = b then (1 : ℝ) else 0) * e a * e b * e c)) := by
    have hterm : ∀ a b c : Fin 3, Pcoord X a b c * e a * e b * e c =
        (Scoord X a * (if b = c then (1 : ℝ) else 0) * e a * e b * e c +
         Scoord X b * (if a = c then (1 : ℝ) else 0) * e a * e b * e c +
         Scoord X c * (if a = b then (1 : ℝ) else 0) * e a * e b * e c) / 5 := by
      intro a b c
      unfold Pcoord
      ring
    simp_rw [hterm]
    simp_rw [add_div]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.sum_div]
    ring
  rw [hsum, h1, h2, h3]
  ring

private lemma sum_inner_sq_eq_A0 {n : ℕ} (X : Points n) {e : E} (he : ‖e‖ = 1) :
    (∑ i : Fin n, (⟪X i, e⟫) ^ 2) =
      (∑ a : Fin 3, ∑ b : Fin 3, Acoord X a b * e a * e b) + (n : ℝ) / 3 := by
  rw [sum_inner_sq_eq_A]
  have hsplit : ∀ a b : Fin 3, (∑ i : Fin n, X i a * X i b) * e a * e b =
      Acoord X a b * e a * e b + (if a = b then (n : ℝ) / 3 else 0) * e a * e b := by
    intro a b; unfold Acoord; ring
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib]
  congr 1
  have hdiag : (∑ a : Fin 3, ∑ b : Fin 3,
      (if a = b then (n : ℝ) / 3 else 0) * e a * e b) =
      (n : ℝ) / 3 * (∑ a : Fin 3, e a ^ 2) := by
    calc ∑ a : Fin 3, ∑ b : Fin 3,
          (if a = b then (n : ℝ) / 3 else 0) * e a * e b
        = ∑ a : Fin 3, (n : ℝ) / 3 * e a * e a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba
            have hab : a ≠ b := fun h => hba h.symm
            simp [hab]
          · intro ha; simp at ha
      _ = (n : ℝ) / 3 * (∑ a : Fin 3, e a ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
  rw [hdiag, sum_e_sq he]
  ring

private lemma sum_inner_cube_eq_H {n : ℕ} (X : Points n) {e : E} (he : ‖e‖ = 1) :
    (∑ i : Fin n, (⟪X i, e⟫) ^ 3) =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Hcoord X a b c * e a * e b * e c) +
        (3 / 5 : ℝ) * ∑ a : Fin 3, Scoord X a * e a := by
  rw [sum_inner_cube_eq_T]
  have hT : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Tcoord X a b c * e a * e b * e c) =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        Hcoord X a b c * e a * e b * e c) +
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        Pcoord X a b c * e a * e b * e c) := by
    have hterm : ∀ a b c : Fin 3, Tcoord X a b c * e a * e b * e c =
        Hcoord X a b c * e a * e b * e c + Pcoord X a b c * e a * e b * e c := by
      intro a b c; unfold Hcoord Pcoord; ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib]
  rw [hT, P_contraction X he]


private lemma shiftSum_three_expand {n : ℕ} (X : Points n) :
    shiftSum X 3 = moment X 0 + 3 * moment X 1 + 3 * moment X 2 + moment X 3 := by
  unfold shiftSum moment Energy dot
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [pow_zero, pow_one]
  ring

private lemma tensorSq_zero_eq (n : ℕ) (X : Points n) :
    tensorSq X 0 = (n : ℝ) ^ 2 := by
  unfold tensorSq
  simp

private lemma moment_zero_eq {n : ℕ} (X : Points n) (hM121 : M121) (hX : UnitPoints X) :
    moment X 0 = (n : ℝ) * (n - 1) / 2 := by
  have hm := hM121 n 0 X hX
  have ht := tensorSq_zero_eq n X
  rw [ht] at hm
  linarith

private lemma shiftSum_base {n : ℕ} (X : Points n) (hM121 : M121) (hM122 : M122)
    (hX : UnitPoints X) :
    shiftSum X 3 =
      (n : ℝ) * (n - 1 : ℝ) / 2 - 7 * (n : ℝ) / 2 + (n : ℝ) ^ 2 / 2 +
        (9 / 5 : ℝ) * ‖∑ i, X i‖ ^ 2 + (3 / 2 : ℝ) * frameError X +
        (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Hcoord X a b c) ^ 2) := by
  rw [shiftSum_three_expand, moment_zero_eq X hM121 hX]
  have h1 := (hM122 n X hX).1
  have h2 := (hM122 n X hX).2
  have h3 := hM121 n 3 X hX
  have hdec := tensorSq_three_decomp (n := n) (X := X) hX
  -- express moment 1,2,3
  have hm1 : moment X 1 = (‖∑ i, X i‖ ^ 2 - (n : ℝ)) / 2 := by linarith
  have hm2 : moment X 2 = (n : ℝ) ^ 2 / 6 - (n : ℝ) / 2 + frameError X / 2 := by linarith
  have hm3 : moment X 3 = ((∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Hcoord X a b c) ^ 2) +
      (3 / 5 : ℝ) * ‖∑ i, X i‖ ^ 2 - (n : ℝ)) / 2 := by
    linarith
  rw [hm1, hm2, hm3]
  ring


private lemma weighted_cauchy {x y z p q r A B C : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : x ^ 2 ≤ p * A) (hy : y ^ 2 ≤ q * B) (hz : z ^ 2 ≤ r * C) :
    (x + y + z) ^ 2 ≤ (p + q + r) * (A + B + C) := by
  let f : Fin 3 → ℝ := ![Real.sqrt p, Real.sqrt q, Real.sqrt r]
  let g : Fin 3 → ℝ := ![Real.sqrt A, Real.sqrt B, Real.sqrt C]
  have hfx : |x| ≤ f 0 * g 0 := by
    have hb : 0 ≤ Real.sqrt p * Real.sqrt A :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hx' : x ^ 2 ≤ (Real.sqrt p * Real.sqrt A) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hA]
      exact hx
    simpa [f, g] using abs_le_of_sq_le_sq hx' hb
  have hfy : |y| ≤ f 1 * g 1 := by
    have hb : 0 ≤ Real.sqrt q * Real.sqrt B :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hy' : y ^ 2 ≤ (Real.sqrt q * Real.sqrt B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hB]
      exact hy
    simpa [f, g] using abs_le_of_sq_le_sq hy' hb
  have hfz : |z| ≤ f 2 * g 2 := by
    have hb : 0 ≤ Real.sqrt r * Real.sqrt C :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hz' : z ^ 2 ≤ (Real.sqrt r * Real.sqrt C) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr, Real.sq_sqrt hC]
      exact hz
    simpa [f, g] using abs_le_of_sq_le_sq hz' hb
  have hsum_abs : |x + y + z| ≤ ∑ i : Fin 3, f i * g i := by
    have h1 : |x + y + z| ≤ |x| + |y| + |z| := by
      calc |x + y + z| = |(x + y) + z| := rfl
        _ ≤ |x + y| + |z| := abs_add_le _ _
        _ ≤ |x| + |y| + |z| := by linarith [abs_add_le x y]
    have hsum : (∑ i : Fin 3, f i * g i) = f 0 * g 0 + f 1 * g 1 + f 2 * g 2 := by
      simp [Fin.sum_univ_three]
    linarith
  calc (x + y + z) ^ 2 = |x + y + z| ^ 2 := by rw [sq_abs]
    _ ≤ (∑ i : Fin 3, f i * g i) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
    _ ≤ (∑ i : Fin 3, (f i) ^ 2) * (∑ i : Fin 3, (g i) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    _ = (p + q + r) * (A + B + C) := by
        congr 1
        · simp [f, Fin.sum_univ_three, Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt hr]
        · simp [g, Fin.sum_univ_three, Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sq_sqrt hC]

private lemma contraction_bound_combined {n : ℕ} {X : Points n} (hX : UnitPoints X)
    {e : E} (he : ‖e‖ = 1) (α γ : ℝ) :
    ((∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Hcoord X a b c * e a * e b * e c)
      - α * (∑ a : Fin 3, ∑ b : Fin 3, Acoord X a b * e a * e b)
      + γ * (∑ a : Fin 3, Scoord X a * e a)) ^ 2 ≤
      (4 / 5 + 4 * α ^ 2 / 9 + 5 * γ ^ 2 / 9) *
        ((1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Hcoord X a b c) ^ 2) +
          (3 / 2 : ℝ) * frameError X + (9 / 5 : ℝ) * ‖∑ i, X i‖ ^ 2) := by
  let L1 : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Hcoord X a b c * e a * e b * e c
  let L2 : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, Acoord X a b * e a * e b
  let L3 : ℝ := ∑ a : Fin 3, Scoord X a * e a
  let H2 : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Hcoord X a b c) ^ 2
  let A2 : ℝ := frameError X
  let S2 : ℝ := ‖∑ i, X i‖ ^ 2
  have hH2 : 0 ≤ H2 := by
    dsimp [H2]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => sq_nonneg _
  have hA2 : 0 ≤ A2 := by
    dsimp [A2]
    unfold frameError
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hS2 : 0 ≤ S2 := by dsimp [S2]; positivity
  have hx : L1 ^ 2 ≤ (4 / 5 : ℝ) * ((1 / 2 : ℝ) * H2) := by
    have h := H_contraction_bound (n := n) (X := X) hX he
    calc L1 ^ 2 ≤ (2 / 5 : ℝ) * H2 := h
      _ = (4 / 5 : ℝ) * ((1 / 2 : ℝ) * H2) := by ring
  have hy : (-α * L2) ^ 2 ≤ (4 * α ^ 2 / 9 : ℝ) * ((3 / 2 : ℝ) * A2) := by
    have h := A_contraction_bound (n := n) (X := X) hX he
    calc (-α * L2) ^ 2 = α ^ 2 * L2 ^ 2 := by ring
      _ ≤ α ^ 2 * ((2 / 3 : ℝ) * A2) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg α)
      _ = (4 * α ^ 2 / 9 : ℝ) * ((3 / 2 : ℝ) * A2) := by ring
  have hz : (γ * L3) ^ 2 ≤ (5 * γ ^ 2 / 9 : ℝ) * ((9 / 5 : ℝ) * S2) := by
    have h := S_contraction_bound (n := n) X he
    calc (γ * L3) ^ 2 = γ ^ 2 * L3 ^ 2 := by ring
      _ ≤ γ ^ 2 * S2 := mul_le_mul_of_nonneg_left h (sq_nonneg γ)
      _ = (5 * γ ^ 2 / 9 : ℝ) * ((9 / 5 : ℝ) * S2) := by ring
  have hp : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hq : (0 : ℝ) ≤ 4 * α ^ 2 / 9 := by positivity
  have hr : (0 : ℝ) ≤ 5 * γ ^ 2 / 9 := by positivity
  have hA : (0 : ℝ) ≤ (1 / 2 : ℝ) * H2 := by positivity
  have hB : (0 : ℝ) ≤ (3 / 2 : ℝ) * A2 := by positivity
  have hC : (0 : ℝ) ≤ (9 / 5 : ℝ) * S2 := by positivity
  have hw := weighted_cauchy (x := L1) (y := -α * L2) (z := γ * L3)
    (p := 4 / 5) (q := 4 * α ^ 2 / 9) (r := 5 * γ ^ 2 / 9)
    (A := (1 / 2 : ℝ) * H2) (B := (3 / 2 : ℝ) * A2) (C := (9 / 5 : ℝ) * S2)
    hp hq hr hA hB hC hx hy hz
  have hrewrite : L1 + (-α * L2) + γ * L3 = L1 - α * L2 + γ * L3 := by ring
  rw [hrewrite] at hw
  simpa [L1, L2, L3, H2, A2, S2] using hw


private lemma inner_mem_Icc {x e : E} (hx : ‖x‖ = 1) (he : ‖e‖ = 1) :
    -1 ≤ ⟪x, e⟫ ∧ ⟪x, e⟫ ≤ 1 := by
  have h1 := real_inner_le_norm x e
  have h2 := real_inner_le_norm (-x) e
  rw [hx, he, mul_one] at h1
  rw [inner_neg_left, norm_neg, hx, he, mul_one] at h2
  exact ⟨by linarith, h1⟩

private lemma cubic_mono {u h c : ℝ} (huc : h ≤ u) (hhc : c ≤ h) (hc1 : -1 ≤ c) :
    (1 + h) * (h - c) ^ 2 ≤ (1 + u) * (u - c) ^ 2 := by
  have hfac : (1 + u) * (u - c) ^ 2 - (1 + h) * (h - c) ^ 2 =
      (u - h) * ((u - c) ^ 2 + (u - c) * (h - c) + (u - c) * (c + 1) +
        (h - c) ^ 2 + (h - c) * (c + 1)) := by ring
  have hA : 0 ≤ u - c := by linarith
  have hB : 0 ≤ h - c := by linarith
  have hD : 0 ≤ c + 1 := by linarith
  have hQ : 0 ≤ (u - c) ^ 2 + (u - c) * (h - c) + (u - c) * (c + 1) +
      (h - c) ^ 2 + (h - c) * (c + 1) := by
    nlinarith [sq_nonneg (u - c), sq_nonneg (h - c), mul_nonneg hA hB,
      mul_nonneg hA hD, mul_nonneg hB hD]
  have hH : 0 ≤ (u - h) * ((u - c) ^ 2 + (u - c) * (h - c) + (u - c) * (c + 1) +
      (h - c) ^ 2 + (h - c) * (c + 1)) := mul_nonneg (by linarith) hQ
  linarith [hfac, hH]

private lemma cap_sum_lower {n : ℕ} {X : Points n} (hX : UnitPoints X)
    {e : E} (he : ‖e‖ = 1) {I : Finset (Fin n)} {r : ℕ} (hIcard : I.card = r)
    {h c0 : ℝ} (hI : ∀ i ∈ I, h ≤ ⟪X i, e⟫)
    (hc1 : -1 ≤ c0) (hch : c0 ≤ h) (hh1 : h ≤ 1) :
    (r : ℝ) * (1 + h) * (h - c0) ^ 2 ≤
      ∑ i : Fin n, (1 + ⟪X i, e⟫) * (⟪X i, e⟫ - c0) ^ 2 := by
  have hf_nonneg : ∀ i : Fin n, 0 ≤ (1 + ⟪X i, e⟫) * (⟪X i, e⟫ - c0) ^ 2 := by
    intro i
    have hmem := inner_mem_Icc (hX i) he
    exact mul_nonneg (by linarith [hmem.1]) (sq_nonneg _)
  have hIbound : (r : ℝ) * (1 + h) * (h - c0) ^ 2 ≤
      ∑ i ∈ I, (1 + ⟪X i, e⟫) * (⟪X i, e⟫ - c0) ^ 2 := by
    calc (r : ℝ) * (1 + h) * (h - c0) ^ 2
        = ∑ i ∈ I, (1 + h) * (h - c0) ^ 2 := by
          rw [Finset.sum_const, hIcard, nsmul_eq_mul]
          ring
      _ ≤ ∑ i ∈ I, (1 + ⟪X i, e⟫) * (⟪X i, e⟫ - c0) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact cubic_mono (hI i hi) hch hc1
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
    (fun i _ _ => hf_nonneg i)
  linarith

private lemma poly_sum_eq {n : ℕ} (X : Points n) {e : E} (he : ‖e‖ = 1) (c0 : ℝ) :
    (∑ i : Fin n, (1 + ⟪X i, e⟫) * (⟪X i, e⟫ - c0) ^ 2) =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Hcoord X a b c * e a * e b * e c)
      - (2 * c0 - 1) * (∑ a : Fin 3, ∑ b : Fin 3, Acoord X a b * e a * e b)
      + (3 / 5 - (2 * c0 - c0 ^ 2)) * (∑ a : Fin 3, Scoord X a * e a)
      + (n : ℝ) * c0 ^ 2 - (2 * c0 - 1) * (n : ℝ) / 3 := by
  have hpoly : ∀ i : Fin n, (1 + ⟪X i, e⟫) * (⟪X i, e⟫ - c0) ^ 2 =
      (⟪X i, e⟫) ^ 3 - (2 * c0 - 1) * (⟪X i, e⟫) ^ 2 -
        (2 * c0 - c0 ^ 2) * ⟪X i, e⟫ + c0 ^ 2 := by
    intro i; ring
  simp_rw [hpoly]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_inner_cube_eq_H X he, sum_inner_sq_eq_A0 X he, sum_inner_eq_S X e]
  ring

end M408Work
open M408Work

theorem verifiedM408 (hM121 : M121) (hM122 : M122) : M408 := by
  intro n X r h c hX hcap hc1 hch hh1
  rcases hcap with ⟨e, I, he, hIcard, hI⟩
  dsimp only
  let α : ℝ := 2 * c - 1
  let β : ℝ := 2 * c - c ^ 2
  let γ : ℝ := 3 / 5 - β
  let L1 : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Hcoord X a b c * e a * e b * e c
  let L2 : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, Acoord X a b * e a * e b
  let L3 : ℝ := ∑ a : Fin 3, Scoord X a * e a
  let H2 : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Hcoord X a b c) ^ 2
  let A2 : ℝ := frameError X
  let S2 : ℝ := ‖∑ i, X i‖ ^ 2
  let C : ℝ := (r : ℝ) * (1 + h) * (h - c) ^ 2 + (n : ℝ) * α / 3 - (n : ℝ) * c ^ 2
  let K : ℝ := 4 / 5 + 4 * α ^ 2 / 9 + 5 * (3 / 5 - β) ^ 2 / 9
  let Δ : ℝ := (1 / 2 : ℝ) * H2 + (3 / 2 : ℝ) * A2 + (9 / 5 : ℝ) * S2
  have hL_lower : C ≤ L1 - α * L2 + γ * L3 := by
    have hp := poly_sum_eq (n := n) (X := X) (e := e) he c
    have hcapb := cap_sum_lower (X := X) hX he hIcard hI hc1 hch hh1
    dsimp only [C, L1, L2, L3, α, β, γ]
    linarith [hp, hcapb]
  have hΔ_nonneg : 0 ≤ Δ := by
    dsimp only [Δ, H2, A2, S2]
    have hH2 : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Hcoord X a b c) ^ 2 := by
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => sq_nonneg _
    have hA2 : 0 ≤ frameError X := by
      unfold frameError
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hS2 : 0 ≤ ‖∑ i, X i‖ ^ 2 := by positivity
    nlinarith
  have hK_pos : 0 < K := by
    dsimp only [K, α, β]
    nlinarith [sq_nonneg (2 * c - 1), sq_nonneg (3 / 5 - (2 * c - c ^ 2))]
  have hbound := contraction_bound_combined (n := n) (X := X) hX he α γ
  have hbound' : (L1 - α * L2 + γ * L3) ^ 2 ≤ K * Δ := by
    dsimp only [L1, L2, L3, H2, A2, S2, K, Δ, γ] at hbound ⊢
    exact hbound
  have hdeep : (max C 0) ^ 2 / K ≤ Δ := by
    rcases le_total C 0 with hC0 | hCpos
    · rw [max_eq_right hC0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      exact hΔ_nonneg
    · have hC2 : C ^ 2 ≤ K * Δ := by
        calc C ^ 2 ≤ (L1 - α * L2 + γ * L3) ^ 2 :=
              pow_le_pow_left₀ hCpos hL_lower 2
          _ ≤ K * Δ := hbound'
      rw [max_eq_left hCpos, div_le_iff₀ hK_pos]
      calc C ^ 2 ≤ K * Δ := hC2
        _ = Δ * K := by ring
  have hshift := shiftSum_base (n := n) X hM121 hM122 hX
  change (n : ℝ) * (n - 1 : ℝ) / 2 - 7 * (n : ℝ) / 2 + (n : ℝ) ^ 2 / 2 +
      (max ((r : ℝ) * (1 + h) * (h - c) ^ 2 + (n : ℝ) * (2 * c - 1) / 3 - (n : ℝ) * c ^ 2) 0) ^ 2 /
        (4 / 5 + 4 * (2 * c - 1) ^ 2 / 9 + 5 * (3 / 5 - (2 * c - c ^ 2)) ^ 2 / 9) ≤
      shiftSum X 3
  rw [hshift]
  dsimp only [C, K, α, β, Δ, H2, A2, S2] at hdeep hΔ_nonneg
  have hdeep' : (max ((r : ℝ) * (1 + h) * (h - c) ^ 2 + (n : ℝ) * (2 * c - 1) / 3 - (n : ℝ) * c ^ 2) 0) ^ 2 /
        (4 / 5 + 4 * (2 * c - 1) ^ 2 / 9 + 5 * (3 / 5 - (2 * c - c ^ 2)) ^ 2 / 9) ≤
      (9 / 5 : ℝ) * ‖∑ i, X i‖ ^ 2 + (3 / 2 : ℝ) * frameError X +
        (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Hcoord X a b c) ^ 2) := by
    linarith
  linarith [hdeep']

end Sphere.Proofs
