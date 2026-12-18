import SphereWork.M818.OddQlinPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Assembly of M818 from the numeric block inequalities

This file reduces the final theorem `M818` to the three strict numerical
inequalities on the frequency-1 and frequency-3 block entries

* `0 < P1 q (Gf f q) (Hf f q)`
* `0 < P1 q (Gf f q) (Hf f q) * R1 q (Gf f q) (Hf f q)
      - (Q1 q (Gf f q) (Hf f q))^2`
* `0 < bX3 q (Gf f q) (Hf f q)`,

the height stationarity relation `bL q (Gf f q) = 0` being derived from
`M446` via `familyMin_height_stationary`. The geometric, Fourier and
positivity glue is in `OddGeometry`, `OddSecondVar` and `OddQlinPos`.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks
open Sphere.Proofs.M818Work.OddGeom

namespace Sphere.Proofs.M818Work.OddGeom

open Sphere.Proofs.M818M1

/-- Derivative values `g(t_l)` of `f` at the four antiprism inner products. -/
def Gf (f : ℝ → ℝ) (q : ℝ) : Fin 5 → ℝ :=
  fun c => deriv f (Sphere.Proofs.M818M1.tval q c)

/-- Second derivative values `g'(t_l)` of `f` at the four antiprism inner
products. -/
def Hf (f : ℝ → ℝ) (q : ℝ) : Fin 5 → ℝ :=
  fun c => iteratedDeriv 2 f (Sphere.Proofs.M818M1.tval q c)

/-- `M818` follows from the three strict numerical block inequalities. -/
theorem M818_of_block_ineq (hM125 : M125) (hM446 : M446) (hM201 : M201) (hM202 : M202)
    (hBlock : ∀ (f : ℝ → ℝ) (q : ℝ), (∃ k, FiniteSpectrum f k) → FamilyMin f q →
      sqMin < q → q < (1 : ℝ) / 3 →
      0 < P1 q (Gf f q) (Hf f q) ∧
      0 < P1 q (Gf f q) (Hf f q) * R1 q (Gf f q) (Hf f q)
          - (Q1 q (Gf f q) (Hf f q)) ^ 2 ∧
      0 < bX3 q (Gf f q) (Hf f q)) : M818 := by
  intro f q hfin hfam v hvtan hodd hnonrot
  obtain ⟨k, hk⟩ := hfin
  have hstat := familyMin_height_stationary hk hfam hM446
  have hqlo : sqMin < q := hstat.1.1
  have hqhi : q < (1 : ℝ) / 3 := hstat.1.2
  have hqpos : 0 < q := lt_trans sqMin_pos hqlo
  have hq1 : q < 1 := by linarith
  have hL : bL q (Gf f q) = 0 := by
    have h := hstat.2
    have ht1 : Sphere.Proofs.M818M1.t1 q = c1 q := rfl
    have ht2 : Sphere.Proofs.M818M1.t2 q = c2 q := rfl
    have ht3 : Sphere.Proofs.M818M1.t3 q = c3 q := by
      simp [Sphere.Proofs.M818M1.t3, c3, Sphere.Proofs.M818M1.rr]; ring
    have ht4 : Sphere.Proofs.M818M1.t4 q = c4 q := by
      simp [Sphere.Proofs.M818M1.t4, c4, Sphere.Proofs.M818M1.rr]; ring
    have hrr : Sphere.Proofs.M818M1.rr = Real.sqrt 2 / 2 := rfl
    simp only [bL, Gf, Sphere.Proofs.M818M1.tval, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ht1, ht2, ht3, ht4, hrr]
    exact h
  obtain ⟨hP1, hD1, hX3⟩ := hBlock f q ⟨k, hk⟩ hfam hqlo hqhi
  have hpos : 0 < Qlin q (Gf f q) (Hf f q) (uCoeff q v) (wCoeff q v) :=
    Qlin_pos_of_blocks_antiprism hqpos hq1 (Gf f q) (Hf f q)
      hvtan hodd hP1 hD1 hX3 hL hnonrot
  have hbridge := secondVar_antiprism_eq_Qlin hqpos.le hq1.le f hvtan
  rw [hbridge]
  exact hpos

end Sphere.Proofs.M818Work.OddGeom
