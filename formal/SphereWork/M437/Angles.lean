import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field

noncomputable section
open scoped BigOperators

/- Cyclic angle and complex dot helpers adapted with permission from the collaborating M440 proof (GPT-6.2 Astra / ultra). -/
namespace Sphere.Proofs.M437Angles

/-- Sort directions but not their labels; ties are permitted and their gaps are zero.
The closing gap is adjusted by a full turn. -/
lemma cyclic_gaps {n : ℕ} (θ : Fin (n+1) → ℝ)
    (hlo : ∀ i, -Real.pi ≤ θ i) (hhi : ∀ i, θ i ≤ Real.pi) :
    ∃ σ : Equiv.Perm (Fin (n+1)), ∃ g : Fin (n+1) → ℝ,
      (∀ i, 0 ≤ g i) ∧ (∑ i, g i) = 2 ∧
      ∀ i, Real.cos (Real.pi * g i) =
        Real.cos (θ (σ (finRotate (n+1) i)) - θ (σ i)) := by
  classical
  let σ := Tuple.sort θ
  let w := θ ∘ σ
  let g : Fin (n+1) → ℝ := fun i =>
    (w (finRotate (n+1) i) - w i + if i = Fin.last n then 2 * Real.pi else 0) / Real.pi
  refine ⟨σ, g, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = Fin.last n
    · subst i
      simp only [g, finRotate_last]
      apply div_nonneg _ Real.pi_pos.le
      change 0 ≤ θ (σ 0) - θ (σ (Fin.last n)) + 2*Real.pi
      linarith only [hlo (σ 0), hhi (σ (Fin.last n))]
    · have hw : w i ≤ w (finRotate (n+1) i) :=
        Tuple.monotone_sort θ ((lt_finRotate_iff_ne_last i).mpr hi).le
      simp only [g, ite_eq_right hi,add_zero]
      exact div_nonneg (sub_nonneg.mpr hw) Real.pi_pos.le
  · have hw : ∑ i, w (finRotate (n+1) i) = ∑ i, w i :=
      Fintype.sum_equiv (finRotate (n+1)) (fun i => w (finRotate (n+1) i)) w (fun _ => rfl)
    simp only [g,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [hw,sub_self,zero_add]
    have hsingle : (∑ i : Fin (n+1), if i = Fin.last n then 2*Real.pi else 0) =
        2*Real.pi := by simp
    rw [hsingle,mul_div_cancel_right₀ _ Real.pi_ne_zero]
  · intro i
    let Δ := w (finRotate (n+1) i) - w i
    let δ := if i = Fin.last n then 2*Real.pi else 0
    have ha : Real.pi * g i = Δ + δ := by
      change Real.pi * ((Δ + δ) / Real.pi) = Δ + δ
      rw [mul_comm, div_mul_cancel₀ _ Real.pi_ne_zero]
    change Real.cos (Real.pi * g i) = Real.cos Δ
    rw [ha]
    by_cases hi : i = Fin.last n
    · simp only [δ,ite_eq_left hi,Real.cos_add_two_pi]
    · simp only [δ,ite_eq_right hi,add_zero]

/-- The real dot product of two horizontal complex vectors written in polar form. -/
lemma complex_dot (a b : ℂ) : a.re * b.re + a.im * b.im =
    ‖a‖ * ‖b‖ * Real.cos (b.arg - a.arg) := by
  rw [← Complex.norm_mul_cos_arg a, ← Complex.norm_mul_sin_arg a,
    ← Complex.norm_mul_cos_arg b, ← Complex.norm_mul_sin_arg b, Real.cos_sub]
  ring

end Sphere.Proofs.M437Angles
