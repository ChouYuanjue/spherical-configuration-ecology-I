import SphereTasks.Part1A
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace
open MeasureTheory

namespace M103
open Real
noncomputable section

private def point (t a : ℝ) : E := xyz (sin t*cos a) (sin t*sin a) (cos t)
private def pole : E := xyz 0 0 1
private abbrev Params (n : ℕ) := ℝ × (Fin n → ℝ) × (Fin n → ℝ)
private def chart (n : ℕ) (p : Params n) : Points (n+2) :=
  Fin.cons pole (Fin.cons (point p.1 0) (fun i : Fin n => point (p.2.1 i) (p.2.2 i)))

private theorem point_norm (t a : ℝ) : ‖point t a‖ = 1 := by
  have h : ‖point t a‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [point,xyz,Fin.sum_univ_succ]
    nlinarith only [sin_sq_add_cos_sq t,
      congrArg (fun x => sin t ^ 2 * x) (sin_sq_add_cos_sq a)]
  nlinarith [norm_nonneg (point t a)]

private theorem sphere_coords {x : E} (h : ‖x‖ = 1) :
    x = point (arccos (x 2)) (Complex.arg ⟨x 0,x 1⟩) := by
  have h2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h' := EuclideanSpace.norm_sq_eq x
    rw [h] at h'
    simp [Fin.sum_univ_succ] at h'
    linarith
  have hz : cos (arccos (x 2)) = x 2 :=
    cos_arccos (by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)])
      (by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)])
  let z : ℂ := ⟨x 0,x 1⟩
  have hs : sin (arccos (x 2)) = ‖z‖ := by
    rw [sin_arccos,Complex.norm_def,Complex.normSq_apply]
    congr 1
    change 1 - x 2 ^ 2 = x 0 * x 0 + x 1 * x 1
    nlinarith
  unfold point
  rw [hz,hs]
  apply PiLp.ext
  intro i
  fin_cases i
  · exact (Complex.norm_mul_cos_arg z).symm
  · exact (Complex.norm_mul_sin_arg z).symm
  · rfl

private theorem pole_inner (x : E) : ⟪pole,x⟫ = x 2 := by
  simp [pole,xyz,PiLp.inner_apply,Fin.sum_univ_succ]

/-- Two reflections put the first two points on a fixed meridian, even
when the points are collinear. No case split on a stabilizer is needed. -/
private theorem normalize {n : ℕ} (X : Points (n+2)) (h : UnitPoints X) :
    ∃ p : Params n, ∃ Q : O, ∀ i, chart n p i = Q (X i) := by
  have hp : ‖pole‖ = 1 := by
    have h0 : point 0 0 = pole := by simp [point,pole]
    rw [← h0,point_norm]
  let A : O := (ℝ ∙ (X 0-pole))ᗮ.reflection
  have hA : A (X 0) = pole := Submodule.reflection_sub ((h 0).trans hp.symm)
  let b := A (X (Fin.succ (0 : Fin (n+1))))
  let t := arccos (b 2)
  have hb : ‖b‖ = 1 := (A.norm_map _).trans (h _)
  let B : O := (ℝ ∙ (b-point t 0))ᗮ.reflection
  have hB : B b = point t 0 := Submodule.reflection_sub (hb.trans (point_norm _ _).symm)
  have hfix : B pole = pole := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
      pole_inner,pole_inner,sub_eq_zero]
    have hz := congrArg (fun x : E => x 2) (sphere_coords hb)
    simpa [point, xyz, t] using hz
  let Q := A.trans B
  let y := fun i : Fin n => Q (X i.succ.succ)
  refine ⟨(t,fun i => arccos (y i 2),fun i => Complex.arg ⟨y i 0,y i 1⟩),Q,?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    change pole = B (A (X 0))
    rw [hA,hfix]
  | succ j =>
    cases j using Fin.cases with
    | zero => exact hB.symm
    | succ k => exact (sphere_coords (x:=y k) ((Q.norm_map _).trans (h _))).symm

private theorem point_diff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t a : V → ℝ} (ht : Differentiable ℝ t) (ha : Differentiable ℝ a) :
    Differentiable ℝ (fun x => point (t x) (a x)) := by
  apply (differentiable_piLp 2).mpr
  intro i
  fin_cases i <;> simp [point,xyz] <;> fun_prop

private theorem chart_diff (n : ℕ) : Differentiable ℝ (chart n) := by
  apply differentiable_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact differentiable_const _
  | succ j =>
    cases j using Fin.cases with
    | zero => exact point_diff differentiable_fst (differentiable_const _)
    | succ k =>
      change Differentiable ℝ (fun p : Params n => point (p.2.1 k) (p.2.2 k))
      exact point_diff (by fun_prop) (by fun_prop)

private theorem shape_lipschitz {n : ℕ} : LipschitzWith 1 (shape (n:=n)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  simp only [NNReal.coe_one,one_mul]
  refine (shape_dist_le_iff X Y dist_nonneg).mpr
    ⟨LinearIsometryEquiv.refl ℝ E,Equiv.refl _,fun i => ?_⟩
  exact (dist_eq_norm _ _).symm.le.trans (dist_le_pi_dist X Y i)

end
end M103

theorem verifiedM103 : M103 := by
  intro n hn
  obtain _ | _ | n := n
  · omega
  · omega
  let F := M103.chart n
  have cover : Shapes (fun _ : Points (n+2) => True) ⊆ shape '' Set.range F := by
    rintro _ ⟨X,hX,_,rfl⟩
    obtain ⟨p,Q,h⟩ := M103.normalize X hX.2
    refine ⟨F p,⟨p,rfl⟩,(shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,h⟩⟩
  refine (dimH_mono cover).trans ((M103.shape_lipschitz.dimH_image_le _).trans ?_)
  refine (M103.chart_diff n).dimH_range_le.trans ?_
  simp only [M103.Params, Module.finrank_prod, Module.finrank_pi,
    Fintype.card_fin, Module.finrank_self]
  exact Nat.cast_le.mpr (by omega)

end Sphere.Proofs
