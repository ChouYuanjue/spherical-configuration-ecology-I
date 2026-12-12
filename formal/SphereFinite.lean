import SphereStatements
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere

/-- For a conclusion depending only on the configuration, the two readings agree. -/
theorem forall_realizable_iff {n : ℕ} (P : Points n → Prop) :
    (∀ X, Realizable X → P X) ↔
    (∀ (V : ℝ → ℝ) (X : Points n), Admissible V → Minimum (chord V) X → P X) := by
  constructor
  · exact fun h V X hv hx => h X ⟨V,hv,hx⟩
  · rintro h X ⟨V,hv,hx⟩
    exact h V X hv hx

theorem chord_energy_eq {n : ℕ} (X : Points n) (hx : Configuration X) (f : ℝ → ℝ) :
    Energy (chord (fun d => f (1 - d/2))) X = Energy (dot f) X := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change f (1 - ‖X i - X j‖^2 / 2) = f ⟪X i,X j⟫
  rw [norm_sub_sq_real, hx.2 i, hx.2 j]
  congr 1
  ring

open scoped Topology in
/-- The public derivative condition is equivalent to the derivative sequence used
    when computing finite mixtures. No differentiability is imposed at zero. -/
theorem admissible_iff_sequence (V : ℝ → ℝ) :
    Admissible V ↔
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ V a ≠ V b) ∧
    ∃ D : ℕ → ℝ → ℝ, D 0 = V ∧ ∀ k : ℕ, ∀ d : ℝ, 0 < d →
      HasDerivAt (D k) (D (k+1) d) d ∧ 0 ≤ (-1 : ℝ)^k * D k d := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro ha
    refine ⟨fun k => iteratedDeriv k V, iteratedDeriv_zero, ?_⟩
    intro k d hd
    refine ⟨?_, (ha k d hd).2⟩
    change HasDerivAt (iteratedDeriv k V) (iteratedDeriv (k+1) V d) d
    rw [iteratedDeriv_succ]
    exact (ha k d hd).1.hasDerivAt
  · rintro ⟨D, h0, h⟩
    have eq : ∀ k : ℕ, ∀ d : ℝ, 0 < d → iteratedDeriv k V d = D k d := by
      intro k
      induction k with
      | zero => intro d _; rw [iteratedDeriv_zero, h0]
      | succ k ih =>
        intro d hd
        have ev : iteratedDeriv k V =ᶠ[𝓝 d] D k :=
          Filter.eventually_of_mem (Ioi_mem_nhds hd) (fun y hy => ih y hy)
        rw [iteratedDeriv_succ, ev.deriv_eq, (h k d hd).1.deriv]
    intro k d hd
    have ev : iteratedDeriv k V =ᶠ[𝓝 d] D k :=
      Filter.eventually_of_mem (Ioi_mem_nhds hd) (fun y hy => eq k y hy)
    refine ⟨((h k d hd).1.congr_of_eventuallyEq ev).differentiableAt, ?_⟩
    rw [eq k d hd]
    exact (h k d hd).2

theorem admissible_mixture {k : ℕ} (hk : 0 < k) (w lam : Fin k → ℝ)
    (hw : ∀ j, 0 < w j ∧ 0 < lam j) :
    Admissible (fun d => ∑ j, w j * Real.exp (lam j * (1 - d/2))) := by
  rw [admissible_iff_sequence]
  let D := fun (m : ℕ) (d : ℝ) =>
    ∑ j, (w j * (-lam j / 2)^m) * Real.exp (lam j * (1 - d/2))
  constructor
  · refine ⟨1, 2, by norm_num, by norm_num, ne_of_gt ?_⟩
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0,hk⟩, Finset.mem_univ _⟩
    · intro j _
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
        (mul_lt_mul_of_pos_left (by norm_num) (hw j).2)) (hw j).1
  · refine ⟨D, by funext x; simp [D], ?_⟩
    intro m d _
    constructor
    · unfold D
      apply HasDerivAt.fun_sum
      intro j _
      have a : HasDerivAt (fun y : ℝ => lam j * (1 - y/2)) (-lam j/2) d := by
        convert HasDerivAt.const_mul (lam j)
          (HasDerivAt.const_sub 1 ((hasDerivAt_id' d).div_const 2)) using 1
        ring
      convert a.exp.const_mul (w j * (-lam j/2)^m) using 1
      ring
    · unfold D
      rw [Finset.mul_sum]
      apply Finset.sum_nonneg
      intro j _
      have he : (-1 : ℝ)^m * ((w j * (-lam j/2)^m) * Real.exp (lam j * (1-d/2))) =
          w j * (lam j/2)^m * Real.exp (lam j * (1-d/2)) := by
        rw [show lam j/2 = (-1) * (-lam j/2) by ring, mul_pow]
        ring
      rw [he]
      exact mul_nonneg (mul_nonneg (hw j).1.le (pow_nonneg (half_pos (hw j).2).le _))
        (Real.exp_pos _).le

theorem finite_sound : FiniteSound := by
  rintro n k X ⟨hk,w,lam,hw,_,hx,hm⟩
  let f := fun t => ∑ j, w j * Real.exp (lam j * t)
  refine ⟨fun d => f (1 - d/2), admissible_mixture hk w lam hw, hx, ?_⟩
  intro Y hy
  rw [chord_energy_eq X hx f, chord_energy_eq Y hy f]
  exact hm Y hy

#print axioms Sphere.admissible_iff_sequence
#print axioms Sphere.finite_sound
end Sphere
