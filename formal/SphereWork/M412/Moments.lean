import SphereTasks.Part1B
import SphereTasks.Part4
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks
open MeasureTheory

namespace Sphere.Proofs.M412Aux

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


/-- The traceless part of the frame matrix. -/
def F0coord (X : Points 8) (a b : Fin 3) : ℝ :=
  (∑ i, X i a * X i b) - if a = b then (8 : ℝ) / 3 else 0

lemma frameError_eq (X : Points 8) :
    frameError X = ∑ a : Fin 3, ∑ b : Fin 3, (F0coord X a b) ^ 2 := by
  rfl

lemma moment_one_formula (hM122 : M122) (X : Points 8) (hX : UnitPoints X) :
    2 * moment X 1 = ‖∑ i, X i‖ ^ 2 - 8 := by
  have h := (hM122 8 X hX).1
  norm_num at h ⊢
  exact h

lemma moment_two_formula (hM122 : M122) (X : Points 8) (hX : UnitPoints X) :
    moment X 2 = (20 / 3 : ℝ) + frameError X / 2 := by
  have h := (hM122 8 X hX).2
  norm_num at h ⊢
  exact h

lemma moment_three_formula (hM121 : M121) (X : Points 8) (hX : UnitPoints X) :
    2 * moment X 3 = tensorSq X 3 - 8 := by
  have h := hM121 8 3 X hX
  norm_num at h ⊢
  exact h

/-- Squared norm of the traceless third moment. -/
def Hsq (X : Points 8) : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (Hcoord X a b c) ^ 2

lemma Hsquared_eq (hM121 : M121) (X : Points 8) (hX : UnitPoints X) :
    2 * moment X 3 = Hsq X + (3 / 5 : ℝ) * ‖∑ i, X i‖ ^ 2 - 8 := by
  rw [moment_three_formula hM121 X hX]
  unfold Hsq
  have h := tensorSq_three_decomp (X := X) hX
  linarith

/-- The energy of a cubic polynomial in the inner product. -/
def polyEnergy (ca cb cd ce : ℝ) (X : Points 8) : ℝ :=
  Energy (dot (fun t : ℝ => ca + cb * t + cd * t ^ 2 + ce * t ^ 3)) X

lemma polyEnergy_eq (ca cb cd ce : ℝ) (X : Points 8) :
    polyEnergy ca cb cd ce X =
      ca * 28 + cb * moment X 1 + cd * moment X 2 + ce * moment X 3 := by
  have hsplit : ∀ i : Fin 8,
      (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
        (ca + cb * ⟪X i, X j⟫ + cd * ⟪X i, X j⟫ ^ 2 + ce * ⟪X i, X j⟫ ^ 3)) =
      ca * ((Finset.univ.filter (fun j : Fin 8 => i < j)).card : ℝ) +
      cb * (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), ⟪X i, X j⟫) +
      cd * (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), ⟪X i, X j⟫ ^ 2) +
      ce * (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), ⟪X i, X j⟫ ^ 3) := by
    intro i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcardNat : (∑ i : Fin 8,
      (Finset.univ.filter (fun j : Fin 8 => i < j)).card) = 28 := by decide
  have hcard : (∑ i : Fin 8,
      ((Finset.univ.filter (fun j : Fin 8 => i < j)).card : ℝ)) = 28 := by
    exact_mod_cast hcardNat
  simp only [polyEnergy, Energy, dot, moment, pow_one]
  rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcard]

lemma F0coord_symm (X : Points 8) (a b : Fin 3) :
    F0coord X a b = F0coord X b a := by
  unfold F0coord
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · by_cases h : a = b <;> simp [h, eq_comm]

lemma F0coord_trace (hX : UnitPoints X) :
    (∑ a : Fin 3, F0coord X a a) = 0 := by
  have hsum : (∑ a : Fin 3, ∑ i : Fin 8, X i a * X i a) = 8 := by
    rw [Finset.sum_comm]
    have h : ∀ i : Fin 8, (∑ a : Fin 3, X i a * X i a) = 1 :=
      fun i => sum_coord_sq_fin3 (X i) (hX i)
    simp [h]
  unfold F0coord
  simp only [Finset.sum_sub_distrib]
  rw [hsum]
  simp only [Fin.sum_univ_three]
  norm_num

def A2 (j l h o : ℝ) (a b : Fin 3) : ℝ :=
  j * h * (if a = 0 then (1 : ℝ) else 0) * (if b = 0 then 1 else 0) +
  l * o * (if a = 1 then (1 : ℝ) else 0) * (if b = 1 then 1 else 0) -
  (if a = b then (j * h + l * o) / 3 else 0)

lemma A2_sum_sq (j l h o : ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, (A2 j l h o a b) ^ 2) =
      (2 / 3 : ℝ) * (j ^ 2 * h ^ 2 + l ^ 2 * o ^ 2 - j * l * h * o) := by
  simp only [A2, Fin.sum_univ_three]
  norm_num
  ring

lemma A2_inner (hX : UnitPoints X) (j l h o : ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, A2 j l h o a b * F0coord X a b) =
      j * h * F0coord X 0 0 + l * o * F0coord X 1 1 := by
  have htr : F0coord X 0 0 + F0coord X 1 1 + F0coord X 2 2 = 0 := by
    have := F0coord_trace hX
    simpa [Fin.sum_univ_three] using this
  have h22 : F0coord X 2 2 = -(F0coord X 0 0 + F0coord X 1 1) := by linarith
  simp only [A2, Fin.sum_univ_three]
  rw [F0coord_symm X 0 1, F0coord_symm X 0 2, F0coord_symm X 1 2, h22]
  norm_num
  ring

def A3 (k m h o : ℝ) (a b c : Fin 3) : ℝ :=
  let al := k * h * Real.sqrt h
  let be := m * Real.sqrt h * o
  if a = 0 ∧ b = 0 ∧ c = 0 then (2 * al - be) / 5
  else if (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨
      (a = 1 ∧ b = 1 ∧ c = 0) then (4 * be - 3 * al) / 15
  else if (a = 0 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 2) ∨
      (a = 2 ∧ b = 2 ∧ c = 0) then -(3 * al + be) / 15
  else 0

lemma A3_sum_sq (k m h o : ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (A3 k m h o a b c) ^ 2) =
      (6 * (k * h * Real.sqrt h) ^ 2 + 4 * (m * Real.sqrt h * o) ^ 2 -
        6 * (k * h * Real.sqrt h) * (m * Real.sqrt h * o)) / 15 := by
  simp only [A3, Fin.sum_univ_three]
  norm_num
  ring


lemma A3_inner_H (hX : UnitPoints X) (k m h o : ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, A3 k m h o a b c * Hcoord X a b c) =
      (k * h * Real.sqrt h) * Hcoord X 0 0 0 +
        (m * Real.sqrt h * o) * Hcoord X 0 1 1 := by
  have htr : Hcoord X 0 0 0 + Hcoord X 0 1 1 + Hcoord X 0 2 2 = 0 := by
    have := H_trace hX 0
    simpa [Fin.sum_univ_three] using this
  have h22 : Hcoord X 0 2 2 = -(Hcoord X 0 0 0 + Hcoord X 0 1 1) := by linarith
  simp only [A3, Fin.sum_univ_three]
  rw [H_symm12 X 1 0 1, H_symm13 X 1 1 0, H_symm12 X 2 0 2, H_symm13 X 2 2 0, h22]
  norm_num
  ring

/-- The bivariate even polynomial `Q` from the manuscript. -/
def Qfun (f g j k l m z w : ℝ) : ℝ :=
  f + g * z + j * z ^ 2 + k * z ^ 3 + (l + m * z) * w ^ 2

lemma sum_erase_erase (a b : Fin 8) (hab : a ≠ b) (F : Fin 8 → ℝ) :
    (∑ i ∈ (Finset.univ.erase a).erase b, F i) =
      (∑ i : Fin 8, F i) - F a - F b := by
  have hb : b ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h1 := Finset.sum_erase_add (Finset.univ.erase a) F hb
  have h2 := Finset.sum_erase_add (Finset.univ : Finset (Fin 8)) F (Finset.mem_univ a)
  linarith

lemma sum_Qfun_univ (hX : UnitPoints X) (sh so h o : ℝ)
    (hsh : sh ^ 2 = h) (hso : so ^ 2 = o)
    (f g j k l m : ℝ) :
    (∑ i : Fin 8, Qfun f g j k l m (sh * X i 0) (so * X i 1)) =
      8 * f + g * sh * Scoord X 0 +
      j * h * (F0coord X 0 0 + 8 / 3) +
      k * (sh * h) * Tcoord X 0 0 0 +
      l * o * (F0coord X 1 1 + 8 / 3) +
      m * (sh * o) * Tcoord X 0 1 1 := by
  have hlin : (∑ i : Fin 8, Qfun f g j k l m (sh * X i 0) (so * X i 1)) =
      8 * f + g * (∑ i : Fin 8, sh * X i 0) +
      j * (∑ i : Fin 8, (sh * X i 0) ^ 2) +
      k * (∑ i : Fin 8, (sh * X i 0) ^ 3) +
      l * (∑ i : Fin 8, (so * X i 1) ^ 2) +
      m * (∑ i : Fin 8, (sh * X i 0) * (so * X i 1) ^ 2) := by
    unfold Qfun
    simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul, add_mul, mul_add, Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  rw [hlin]
  -- rewrite sums of monomials in terms of S, F0, T
  have hS : (∑ i : Fin 8, sh * X i 0) = sh * Scoord X 0 := by
    simp [Scoord, Finset.mul_sum]
  have hZ2 : (∑ i : Fin 8, (sh * X i 0) ^ 2) = h * (F0coord X 0 0 + 8 / 3) := by
    have hsq : ∀ i : Fin 8, (sh * X i 0) ^ 2 = h * (X i 0 * X i 0) := by
      intro i; rw [mul_pow, hsh]; ring
    simp only [hsq, ← Finset.mul_sum]
    unfold F0coord
    norm_num
  have hZ3 : (∑ i : Fin 8, (sh * X i 0) ^ 3) = (sh * h) * Tcoord X 0 0 0 := by
    unfold Tcoord
    rw [Finset.mul_sum]
    have : ∀ i : Fin 8, (sh * X i 0) ^ 3 = (sh * h) * (X i 0 * X i 0 * X i 0) := by
      intro i
      calc (sh * X i 0) ^ 3 = sh ^ 3 * (X i 0) ^ 3 := by ring
        _ = (sh * sh ^ 2) * (X i 0 * X i 0 * X i 0) := by ring
        _ = (sh * h) * (X i 0 * X i 0 * X i 0) := by rw [hsh]
    simp only [this, Finset.mul_sum]
  have hW2 : (∑ i : Fin 8, (so * X i 1) ^ 2) = o * (F0coord X 1 1 + 8 / 3) := by
    have hsq : ∀ i : Fin 8, (so * X i 1) ^ 2 = o * (X i 1 * X i 1) := by
      intro i; rw [mul_pow, hso]; ring
    simp only [hsq, ← Finset.mul_sum]
    unfold F0coord
    norm_num
  have hZW2 : (∑ i : Fin 8, (sh * X i 0) * (so * X i 1) ^ 2) =
      (sh * o) * Tcoord X 0 1 1 := by
    unfold Tcoord
    rw [Finset.mul_sum]
    have : ∀ i : Fin 8, (sh * X i 0) * (so * X i 1) ^ 2 =
        (sh * o) * (X i 0 * X i 1 * X i 1) := by
      intro i
      calc (sh * X i 0) * (so * X i 1) ^ 2
          = sh * so ^ 2 * (X i 0 * X i 1 * X i 1) := by ring
        _ = (sh * o) * (X i 0 * X i 1 * X i 1) := by rw [hso]
    simp only [this, Finset.mul_sum]
  rw [hS, hZ2, hZ3, hW2, hZW2]
  ring

lemma sum_Qfun_R6 (hX : UnitPoints X) (a b : Fin 8) (hab : a ≠ b) (sh so h o : ℝ)
    (hsh : sh ^ 2 = h) (hso : so ^ 2 = o)
    (hXa0 : X a 0 = sh) (hXa1 : X a 1 = so)
    (hXb0 : X b 0 = sh) (hXb1 : X b 1 = -so)
    (f g j k l m : ℝ) :
    (∑ i ∈ (Finset.univ.erase a).erase b,
      Qfun f g j k l m (sh * X i 0) (so * X i 1)) =
      8 * f + (8 / 3) * (j * h + l * o) - 2 * Qfun f g j k l m h o +
      (sh * (g + (3 * k * h + m * o) / 5)) * Scoord X 0 +
      j * h * F0coord X 0 0 + l * o * F0coord X 1 1 +
      (k * h * sh) * Hcoord X 0 0 0 + (m * sh * o) * Hcoord X 0 1 1 := by
  have hglob := sum_Qfun_univ (X := X) hX sh so h o hsh hso f g j k l m
  have hZa : sh * X a 0 = h := by rw [hXa0, ← hsh]; ring
  have hWa : so * X a 1 = o := by rw [hXa1, ← hso]; ring
  have hZb : sh * X b 0 = h := by rw [hXb0, ← hsh]; ring
  have hWb : so * X b 1 = -o := by
    rw [hXb1]
    have h1 : so * -so = -(so ^ 2) := by ring
    rw [h1, hso]
  have hQa : Qfun f g j k l m (sh * X a 0) (so * X a 1) = Qfun f g j k l m h o := by
    rw [hZa, hWa]
  have hQb : Qfun f g j k l m (sh * X b 0) (so * X b 1) = Qfun f g j k l m h o := by
    rw [hZb, hWb]
    unfold Qfun
    ring
  have hsplit := sum_erase_erase a b hab
    (fun i => Qfun f g j k l m (sh * X i 0) (so * X i 1))
  rw [hsplit, hglob, hQa, hQb]
  have hT0 : Tcoord X 0 0 0 = Hcoord X 0 0 0 + (3 / 5) * Scoord X 0 := by
    unfold Hcoord Tcoord Scoord
    simp
    ring
  have hT1 : Tcoord X 0 1 1 = Hcoord X 0 1 1 + (1 / 5) * Scoord X 0 := by
    unfold Hcoord Tcoord Scoord
    simp
    ring
  rw [hT0, hT1]
  ring


def c1f (g k h m o : ℝ) : ℝ := h * (g + (3 * k * h + m * o) / 5) ^ 2
def c2f (j l h o : ℝ) : ℝ := (2 / 3 : ℝ) * (j ^ 2 * h ^ 2 + l ^ 2 * o ^ 2 - j * l * h * o)
def c3f (k m h o : ℝ) : ℝ :=
  (6 * k ^ 2 * h ^ 3 + 4 * m ^ 2 * h * o ^ 2 - 6 * k * m * h ^ 2 * o) / 15

lemma bound_S {X : Points 8} (hX : UnitPoints X) (A r : ℝ) (hr : 0 < r) :
    -(A ^ 2) / (4 * r) ≤ r * ‖∑ i, X i‖ ^ 2 + A * Scoord X 0 := by
  have hnorm := norm_sum_eq 8 X
  rw [hnorm]
  simp only [Fin.sum_univ_three]
  have hsq : r * Scoord X 0 ^ 2 + A * Scoord X 0 + A ^ 2 / (4 * r) =
      r * (Scoord X 0 + A / (2 * r)) ^ 2 := by
    field_simp [hr.ne']
    ring
  have hnonneg : 0 ≤ r * (Scoord X 0 + A / (2 * r)) ^ 2 := by positivity
  have hkey : -(A ^ 2) / (4 * r) ≤ r * Scoord X 0 ^ 2 + A * Scoord X 0 := by
    have hg : -(A ^ 2) / (4 * r) = -(A ^ 2 / (4 * r)) := by ring
    rw [hg]
    linarith [hsq, hnonneg]
  have h1 : 0 ≤ r * Scoord X 1 ^ 2 := mul_nonneg hr.le (sq_nonneg _)
  have h2 : 0 ≤ r * Scoord X 2 ^ 2 := mul_nonneg hr.le (sq_nonneg _)
  nlinarith [hkey, h1, h2]

lemma bound_F0 (hX : UnitPoints X) (j l h o r : ℝ) (hr : 0 < r) :
    -(c2f j l h o) / (4 * r) ≤
      r * frameError X + j * h * F0coord X 0 0 + l * o * F0coord X 1 1 := by
  have hnonneg : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
      (F0coord X a b + A2 j l h o a b / (2 * r)) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have h1 : ∀ a b : Fin 3, (F0coord X a b + A2 j l h o a b / (2 * r)) ^ 2 =
      (F0coord X a b) ^ 2 + (1 / r) * (A2 j l h o a b * F0coord X a b) +
        (1 / (4 * r ^ 2)) * (A2 j l h o a b) ^ 2 := by
    intro a b
    field_simp [hr.ne']
    ring
  have hexp : (∑ a : Fin 3, ∑ b : Fin 3,
      (F0coord X a b + A2 j l h o a b / (2 * r)) ^ 2) =
      frameError X + (1 / r) * (∑ a : Fin 3, ∑ b : Fin 3, A2 j l h o a b * F0coord X a b) +
        (1 / (4 * r ^ 2)) * (∑ a : Fin 3, ∑ b : Fin 3, (A2 j l h o a b) ^ 2) := by
    rw [frameError_eq]
    simp_rw [h1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, A2_inner hX, A2_sum_sq] at hnonneg
  change 0 ≤ frameError X + (1 / r) * (j * h * F0coord X 0 0 + l * o * F0coord X 1 1) +
    1 / (4 * r ^ 2) * c2f j l h o at hnonneg
  have hmul := mul_nonneg hr.le hnonneg
  have heq : r * (frameError X + 1 / r * (j * h * F0coord X 0 0 + l * o * F0coord X 1 1) +
      1 / (4 * r ^ 2) * c2f j l h o) =
      r * frameError X + j * h * F0coord X 0 0 + l * o * F0coord X 1 1 +
      c2f j l h o / (4 * r) := by
    unfold c2f
    field_simp [hr.ne']
    ring
  rw [heq] at hmul
  have hgoal : -(c2f j l h o) / (4 * r) = -(c2f j l h o / (4 * r)) := by ring
  rw [hgoal]
  linarith

lemma sqrt_mul_sqrt {h : ℝ} (hh : 0 ≤ h) :
    Real.sqrt h * Real.sqrt h = h := by
  rw [← sq, Real.sq_sqrt hh]

lemma c3f_eq (k m h o : ℝ) (hh : 0 ≤ h) :
    (6 * (k * h * Real.sqrt h) ^ 2 + 4 * (m * Real.sqrt h * o) ^ 2 -
        6 * (k * h * Real.sqrt h) * (m * Real.sqrt h * o)) / 15 =
      c3f k m h o := by
  have hs := sqrt_mul_sqrt hh
  unfold c3f
  calc (6 * (k * h * Real.sqrt h) ^ 2 + 4 * (m * Real.sqrt h * o) ^ 2 -
        6 * (k * h * Real.sqrt h) * (m * Real.sqrt h * o)) / 15
      = (6 * k ^ 2 * h ^ 2 * (Real.sqrt h * Real.sqrt h) +
          4 * m ^ 2 * o ^ 2 * (Real.sqrt h * Real.sqrt h) -
          6 * k * m * h * o * (Real.sqrt h * Real.sqrt h)) / 15 := by ring
    _ = (6 * k ^ 2 * h ^ 3 + 4 * m ^ 2 * h * o ^ 2 - 6 * k * m * h ^ 2 * o) / 15 := by
      rw [hs]; ring

lemma bound_H (hX : UnitPoints X) (k m h o r : ℝ) (hr : 0 < r) (hh : 0 ≤ h) :
    -(c3f k m h o) / (4 * r) ≤
      r * Hsq X + (k * h * Real.sqrt h) * Hcoord X 0 0 0 +
        (m * Real.sqrt h * o) * Hcoord X 0 1 1 := by
  have hnonneg : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      (Hcoord X a b c + A3 k m h o a b c / (2 * r)) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => sq_nonneg _
  have h1 : ∀ a b c : Fin 3,
      (Hcoord X a b c + A3 k m h o a b c / (2 * r)) ^ 2 =
      (Hcoord X a b c) ^ 2 + (1 / r) * (A3 k m h o a b c * Hcoord X a b c) +
        (1 / (4 * r ^ 2)) * (A3 k m h o a b c) ^ 2 := by
    intro a b c
    field_simp [hr.ne']
    ring
  have hexp : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      (Hcoord X a b c + A3 k m h o a b c / (2 * r)) ^ 2) =
      Hsq X + (1 / r) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        A3 k m h o a b c * Hcoord X a b c) +
        (1 / (4 * r ^ 2)) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (A3 k m h o a b c) ^ 2) := by
    unfold Hsq
    simp_rw [h1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, A3_inner_H hX, A3_sum_sq, c3f_eq k m h o hh] at hnonneg
  have hmul := mul_nonneg hr.le hnonneg
  have heq : r * (Hsq X + 1 / r * ((k * h * Real.sqrt h) * Hcoord X 0 0 0 +
        (m * Real.sqrt h * o) * Hcoord X 0 1 1) + 1 / (4 * r ^ 2) * c3f k m h o) =
      r * Hsq X + (k * h * Real.sqrt h) * Hcoord X 0 0 0 +
        (m * Real.sqrt h * o) * Hcoord X 0 1 1 + c3f k m h o / (4 * r) := by
    field_simp [hr.ne']
    ring
  rw [heq] at hmul
  have hgoal : -(c3f k m h o) / (4 * r) = -(c3f k m h o / (4 * r)) := by ring
  rw [hgoal]
  linarith

lemma polyEnergy_decomp (hM121 : M121) (hM122 : M122) (hX : UnitPoints X)
    (ca cb cd ce : ℝ) :
    polyEnergy ca cb cd ce X =
      (28 * ca - 4 * cb + (20 / 3) * cd - 4 * ce) +
      (cb / 2 + 3 * ce / 10) * ‖∑ i, X i‖ ^ 2 +
      (cd / 2) * frameError X + (ce / 2) * Hsq X := by
  have h1 : moment X 1 = (‖∑ i, X i‖ ^ 2 - 8) / 2 := by
    linarith [moment_one_formula hM122 X hX]
  have h2 := moment_two_formula hM122 X hX
  have h3 : moment X 3 = (Hsq X + (3 / 5 : ℝ) * ‖∑ i, X i‖ ^ 2 - 8) / 2 := by
    linarith [Hsquared_eq hM121 X hX]
  rw [polyEnergy_eq, h1, h2, h3]
  ring


lemma moment_bound (hM121 : M121) (hM122 : M122) {X : Points 8} (hX : UnitPoints X)
    (a b : Fin 8) (hab : a ≠ b) (h o r sh so : ℝ)
    (hsh : sh = Real.sqrt h) (hso : so = Real.sqrt o)
    (hh : 0 ≤ h) (ho : 0 ≤ o)
    (hXa0 : X a 0 = sh) (hXa1 : X a 1 = so)
    (hXb0 : X b 0 = sh) (hXb1 : X b 1 = -so)
    (ca cb cd ce f g j k l m : ℝ)
    (hr1 : 0 < cb / 2 + 3 * ce / 10) (hr2 : 0 < cd / 2) (hr3 : 0 < ce / 2) :
    (28 * ca - 4 * cb + (20 / 3) * cd - 4 * ce) +
      (8 * f + (8 / 3) * (j * h + l * o) - 2 * Qfun f g j k l m h o) -
      c1f g k h m o / (4 * (cb / 2 + 3 * ce / 10)) -
      c2f j l h o / (4 * (cd / 2)) -
      c3f k m h o / (4 * (ce / 2)) ≤
      polyEnergy ca cb cd ce X +
        (∑ i ∈ (Finset.univ.erase a).erase b,
          Qfun f g j k l m (sh * X i 0) (so * X i 1)) := by
  have hsh2 : sh ^ 2 = h := by rw [hsh, Real.sq_sqrt hh]
  have hso2 : so ^ 2 = o := by rw [hso, Real.sq_sqrt ho]
  rw [polyEnergy_decomp hM121 hM122 hX]
  rw [sum_Qfun_R6 hX a b hab sh so h o hsh2 hso2 hXa0 hXa1 hXb0 hXb1]
  set r1 : ℝ := cb / 2 + 3 * ce / 10
  set r2 : ℝ := cd / 2
  set r3 : ℝ := ce / 2
  have hA1 : (sh * (g + (3 * k * h + m * o) / 5)) ^ 2 = c1f g k h m o := by
    unfold c1f
    rw [mul_pow, hsh2]
  have hS := bound_S hX (sh * (g + (3 * k * h + m * o) / 5)) r1 hr1
  have hF := bound_F0 hX j l h o r2 hr2
  have hH := bound_H hX k m h o r3 hr3 hh
  rw [← hsh] at hH
  rw [hA1] at hS
  have hcomb := add_le_add (add_le_add hS hF) hH
  let C0Q0 : ℝ := 28 * ca - 4 * cb + (20 / 3) * cd - 4 * ce +
    (8 * f + (8 / 3) * (j * h + l * o) - 2 * Qfun f g j k l m h o)
  let X1 : ℝ := r1 * ‖∑ i, X i‖ ^ 2 + sh * (g + (3 * k * h + m * o) / 5) * Scoord X 0
  let X2 : ℝ := r2 * frameError X + j * h * F0coord X 0 0 + l * o * F0coord X 1 1
  let X3 : ℝ := r3 * Hsq X + k * h * sh * Hcoord X 0 0 0 + m * sh * o * Hcoord X 0 1 1
  have hcomb' : (-c1f g k h m o / (4 * r1) + -c2f j l h o / (4 * r2)) +
      -c3f k m h o / (4 * r3) ≤ (X1 + X2) + X3 := by
    simpa only [X1, X2, X3, add_assoc] using hcomb
  have hfinal := add_le_add_left hcomb' C0Q0
  convert hfinal using 1 <;> simp only [X1, X2, X3, C0Q0] <;> ring

end Sphere.Proofs.M412Aux
