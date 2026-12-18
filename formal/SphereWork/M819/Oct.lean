import SphereWork.M819.Basic

noncomputable section
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M819Work
open Sphere Sphere.Tasks

/-- Horizontal coordinates of the eight antiprism directions, in angle order
`k ↦ kπ/4`; the top layer occupies the even indices and the bottom layer the
odd indices. -/
def oct (t : ℝ) : Fin 8 → Fin 2 → ℝ :=
  ![![1, 0], ![t, t], ![0, 1], ![-t, t], ![-1, 0], ![-t, -t], ![0, -1], ![t, -t]]

lemma oct_zero (t : ℝ) : oct t 0 = ![1, 0] := by simp [oct]
lemma oct_one (t : ℝ) : oct t 1 = ![t, t] := by simp [oct]
lemma oct_two (t : ℝ) : oct t 2 = ![0, 1] := by simp [oct]
lemma oct_three (t : ℝ) : oct t 3 = ![-t, t] := by simp [oct]
lemma oct_four (t : ℝ) : oct t 4 = ![-1, 0] := by simp [oct]
lemma oct_five (t : ℝ) : oct t 5 = ![-t, -t] := by simp [oct]
lemma oct_six (t : ℝ) : oct t 6 = ![0, -1] := by simp [oct]
lemma oct_seven (t : ℝ) : oct t 7 = ![t, -t] := by simp [oct]

set_option maxHeartbeats 4000000 in
/-- Three distinct directions of the regular octagon are not collinear. -/
lemma oct_det_ne_zero {t : ℝ} (ht2 : t ^ 2 = 1 / 2) (ht0 : 0 < t)
    {i j k : Fin 8} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (oct t j 0 - oct t i 0) * (oct t k 1 - oct t i 1) -
      (oct t j 1 - oct t i 1) * (oct t k 0 - oct t i 0) ≠ 0 := by
  have ht1 : 1 < 2 * t := by nlinarith [ht2, ht0]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | (simp [oct]
       repeat' apply And.intro
       all_goals first
         | exact ne_of_gt ht0
         | nlinarith [ht2, ht0, ht1]
         | norm_num)

set_option maxHeartbeats 4000000 in
/-- If two directions have the same parity and the third the opposite parity,
then the two sums with the third direction are not parallel. -/
lemma oct_det_plus_ne_zero {t : ℝ} (ht2 : t ^ 2 = 1 / 2) (ht0 : 0 < t)
    {i j k : Fin 8} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hpar : i.val % 2 = j.val % 2 ∧ i.val % 2 ≠ k.val % 2) :
    (oct t i 0 + oct t k 0) * (oct t j 1 + oct t k 1) -
      (oct t i 1 + oct t k 1) * (oct t j 0 + oct t k 0) ≠ 0 := by
  have ht1 : 1 < 2 * t := by nlinarith [ht2, ht0]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | exact absurd hpar (by decide)
    | (simp [oct]
       repeat' apply And.intro
       all_goals first
         | exact ne_of_gt ht0
         | nlinarith [ht2, ht0, ht1]
         | norm_num)

/-- `oct t` is injective (for `0 < t < 1`). -/
lemma oct_injective {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : Function.Injective (oct t) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [oct] at h ⊢ <;> nlinarith [ht0, ht1]

end Sphere.Proofs.M819Work
