import SphereTasks.Part5C
import Mathlib.Tactic.FinCases

noncomputable section
open Real
open scoped BigOperators RealInnerProductSpace
namespace Sphere.Work.M593
open Sphere.Tasks

/-- Unit-sphere condition with the conjunction order used upstream. -/
def unitInjective {n : ℕ} (X : Points n) : Prop :=
  (∀ i, ‖X i‖ = 1) ∧ Function.Injective X

/-- The square antiprism with squared height `a`, matching the upstream `X`. -/
def square (a : ℝ) : Points 8 :=
  let r := √(1 - a)
  let h := √a
  let d := r / √2
  ![xyz r 0 h, xyz 0 r h, xyz (-r) 0 h, xyz 0 (-r) h,
    xyz d d (-h), xyz (-d) d (-h), xyz (-d) (-d) (-h), xyz d (-d) (-h)]

/-- The upstream unscaled energy over the 28 unordered pairs; `s = 0` is logarithmic. -/
def externalE (s : ℝ) (Y : Points 8) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8 with i < j,
    if s = 0 then -log ‖Y i - Y j‖ else ‖Y i - Y j‖ ^ (-s)

/-- The exact upstream conclusion at a single nonnegative exponent `s`. -/
def EightInputAt (s : ℝ) : Prop :=
  ∃ a ∈ Set.Ioo (0 : ℝ) 1,
    unitInjective (square a) ∧ ∀ Y : Points 8, unitInjective Y →
      externalE s (square a) ≤ externalE s Y ∧
      (externalE s Y = externalE s (square a) →
        ∃ Q : O, ∃ σ : Equiv.Perm (Fin 8), ∀ i, Y i = Q (square a (σ i)))

/-- The bundled upstream input over all nonnegative exponents, as in `fromCompact`. -/
def EightInput : Prop := ∀ s : ℝ, 0 ≤ s → EightInputAt s

theorem square_eq {a : ℝ} (ha : 0 ≤ a) : square a = antiprism a := by
  have hc : cos (3 * (π / 2)) = 0 := by
    rw [show 3 * (π / 2) = π + π / 2 by ring, cos_add]
    simp
  have hs : sin (3 * (π / 2)) = -1 := by
    rw [show 3 * (π / 2) = π + π / 2 by ring, sin_add]
    simp
  have hd : (√(2 : ℝ))⁻¹ = √2 / 2 := by
    have hpos : 0 < √(2 : ℝ) := by positivity
    apply (inv_eq_iff_eq_inv.mpr ?_)
    rw [inv_div]
    exact (eq_div_iff hpos.ne').mpr (by rw [← sq, sq_sqrt (by norm_num)])
  funext i
  fin_cases i <;> norm_num [square, antiprism, polar, neg_sq, sq_sqrt ha,
    cos_add, sin_add, cos_pi_div_four, sin_pi_div_four, hc, hs,
    show 2 * (π / 2) = π by ring]
  all_goals simp only [div_eq_mul_inv, hd]

/-- Local copy of the public chord-to-inner-product identity, stated with `chord`. -/
theorem chord_energy_eq_local {n : ℕ} (X : Points n) (hx : Configuration X) (f : ℝ → ℝ) :
    Energy (chord (fun d => f (1 - d / 2))) X = Energy (dot f) X := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change f (1 - ‖X i - X j‖ ^ 2 / 2) = f ⟪X i, X j⟫
  rw [norm_sub_sq_real, hx.2 i, hx.2 j]
  congr 1
  ring

/-- The logarithmic edge conversion `-log(1-t) = -2 log d + log 2` with `1-t=d^2/2`. -/
theorem per_edge_zero {d : ℝ} (hd : 0 < d) :
    rieszNormal 0 (1 - d ^ 2 / 2) = 2 * (-log d) + log 2 := by
  unfold rieszNormal
  rw [if_pos rfl]
  rw [show 1 - (1 - d ^ 2 / 2) = d ^ 2 / 2 by ring]
  rw [log_div (by positivity) (by norm_num), log_pow]
  push_cast
  ring

theorem pair_count : (∑ i : Fin 8, ∑ j : Fin 8 with i < j, (1 : ℝ)) = 28 := by
  have hnat : (∑ i : Fin 8, (Finset.univ.filter fun j : Fin 8 => i < j).card) = 28 := by
    simp only [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
    norm_num [Fin.sum_univ_succ]
  have hreal : (∑ i : Fin 8, ∑ j : Fin 8 with i < j, (1 : ℝ)) =
      ((∑ i : Fin 8, (Finset.univ.filter fun j : Fin 8 => i < j).card : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hreal, hnat]
  norm_num

/-- At `p = 0` the local inner-product energy is `2 * externalE 0 + 28 log 2`. -/
theorem energy_zero_eq (Y : Points 8) (hy : Configuration Y) :
    Energy (dot (rieszNormal 0)) Y = 2 * externalE 0 Y + 28 * log 2 := by
  have hlog : (∑ i : Fin 8, ∑ j : Fin 8 with i < j, (log 2 : ℝ)) = 28 * log 2 := by
    calc
      (∑ i : Fin 8, ∑ j : Fin 8 with i < j, (log 2 : ℝ))
          = (∑ i : Fin 8, ∑ j : Fin 8 with i < j, (1 : ℝ)) * log 2 := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
      _ = 28 * log 2 := by rw [pair_count]
  calc
    Energy (dot (rieszNormal 0)) Y
        = ∑ i : Fin 8, ∑ j : Fin 8 with i < j,
            rieszNormal 0 (1 - ‖Y i - Y j‖ ^ 2 / 2) := by
            rw [← chord_energy_eq_local Y hy]
            rfl
    _ = ∑ i : Fin 8, ∑ j : Fin 8 with i < j,
            (2 * (-log ‖Y i - Y j‖) + log 2) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
            exact per_edge_zero (norm_pos_iff.mpr
              (sub_ne_zero.mpr (hy.1.ne (Finset.mem_filter.mp hj).2.ne)))
    _ = 2 * externalE 0 Y + 28 * log 2 := by
            rw [← hlog]
            unfold externalE
            simp only [if_true]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]

theorem energy_zero_le_iff (X Y : Points 8) (hx : Configuration X) (hy : Configuration Y) :
    Energy (dot (rieszNormal 0)) X ≤ Energy (dot (rieszNormal 0)) Y ↔
      externalE 0 X ≤ externalE 0 Y := by
  rw [energy_zero_eq X hx, energy_zero_eq Y hy]
  constructor <;> intro h <;> linarith

theorem energy_zero_eq_iff (X Y : Points 8) (hx : Configuration X) (hy : Configuration Y) :
    Energy (dot (rieszNormal 0)) X = Energy (dot (rieszNormal 0)) Y ↔
      externalE 0 X = externalE 0 Y := by
  rw [energy_zero_eq X hx, energy_zero_eq Y hy]
  constructor <;> intro h <;> linarith

/-- From the `s = 0` upstream instance one gets a global minimizer at logarithmic energy. -/
theorem eight_global_zero (inp : EightInputAt 0) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, UniqueMin (rieszNormal 0) (antiprism a) := by
  obtain ⟨a, ha, hx, hm⟩ := inp
  rw [square_eq ha.1.le] at hx hm
  have hcfg : Configuration (antiprism a) := ⟨hx.2, hx.1⟩
  refine ⟨a, ha, ⟨hcfg, fun Y hy => ?_⟩, fun Y hy => ?_⟩
  · exact (energy_zero_le_iff (antiprism a) Y hcfg hy).mpr (hm Y ⟨hy.2, hy.1⟩).1
  · obtain ⟨hle, hr⟩ := hm Y ⟨hy.1.2, hy.1.1⟩
    have hge : externalE 0 Y ≤ externalE 0 (antiprism a) :=
      (energy_zero_le_iff Y (antiprism a) hy.1 hcfg).mp (hy.2 _ hcfg)
    have heq : externalE 0 Y = externalE 0 (antiprism a) := le_antisymm hge hle
    exact (shape_eq_iff _ _).mpr (hr heq)

/-- The family optimum at `p = 0` is already a global minimizer. -/
theorem eight_best_zero (inp : EightInputAt 0) {h : ℝ} (hh : bestRieszHeight 0 h) :
    UniqueMin (rieszNormal 0) (antiprism h) := by
  obtain ⟨a, ha, hm⟩ := eight_global_zero inp
  have hmin : Minimum (dot (rieszNormal 0)) (antiprism h) :=
    ⟨hh.2.1, fun X hx => (hh.2.2 a ha).trans (hm.1.2 _ hx)⟩
  exact ⟨hmin, fun X hx => (hm.2 X hx).trans (hm.2 _ hmin).symm⟩

/-- Conditional M593 from the single logarithmic upstream instance. -/
theorem M593_of_EightInputAtZero (inp : EightInputAt 0) : M593 := by
  intro h hh X hx
  have hmin := eight_best_zero inp hh
  refine ⟨hmin.1.2 X hx, fun he => hmin.2 X ⟨hx, fun Y hy => ?_⟩⟩
  exact he.ge.trans (hmin.1.2 Y hy)

/-- Conditional M593 from the bundled exact upstream input. -/
theorem M593_of_EightInput (inp : EightInput) : M593 :=
  M593_of_EightInputAtZero (inp 0 le_rfl)

end Sphere.Work.M593
