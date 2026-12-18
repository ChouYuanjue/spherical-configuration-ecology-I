import SphereWork.M504.Geodesic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Filter Set
open scoped RealInnerProductSpace BigOperators Topology
namespace Sphere.Proofs.M504Work
open Sphere.Tasks
variable {n : ℕ}

/-! First and second variation along the sphere, organized as derivatives of
the matrix-exponential geodesic. The finite edge sum follows M125. -/
private def pathInner (X v : Points n) (i j : Fin n) (t : ℝ) : ℝ :=
  ⟪geoPoint (X i) (v i) t,geoPoint (X j) (v j) t⟫

private def pathInnerD (X v : Points n) (i j : Fin n) (t : ℝ) : ℝ :=
  ⟪geoVel (X i) (v i) t,geoPoint (X j) (v j) t⟫ +
  ⟪geoPoint (X i) (v i) t,geoVel (X j) (v j) t⟫

set_option backward.isDefEq.respectTransparency false in
private lemma pathInner_deriv (X v : Points n) (i j : Fin n) (t : ℝ) :
    HasDerivAt (pathInner X v i j) (pathInnerD X v i j t) t := by
  unfold pathInner pathInnerD
  rw [add_comm]
  exact (geo_deriv (X i) (v i) t).inner ℝ (geo_deriv (X j) (v j) t)

private lemma pathInner_zero (X v : Points n) (i j : Fin n) :
    pathInner X v i j 0 = ⟪X i,X j⟫ := by simp only [pathInner,geo_zero]

private lemma pathInnerD_zero (X v : Points n) (hX : UnitPoints X) (hv : Tangent X v)
    (i j : Fin n) : pathInnerD X v i j 0 = edgeD X v i j := by
  simp only [pathInnerD,geo_vel_zero (hX _) (hv _),geo_zero,edgeD]

set_option backward.isDefEq.respectTransparency false in
private lemma pathInnerD_deriv_zero (X v : Points n) (hX : UnitPoints X) (hv : Tangent X v)
    (i j : Fin n) :
    HasDerivAt (pathInnerD X v i j)
      (2*⟪v i,v j⟫ - ⟪X i,X j⟫ * (‖v i‖^2 + ‖v j‖^2)) 0 := by
  have h1 := (geo_vel_deriv (X i) (v i) 0).inner ℝ (geo_deriv (X j) (v j) 0)
  have h2 := (geo_deriv (X i) (v i) 0).inner ℝ (geo_vel_deriv (X j) (v j) 0)
  have hsum := h1.add h2
  have he : (⟪geoVel (X i) (v i) 0,geoVel (X j) (v j) 0⟫ +
      ⟪geoAcc (X i) (v i) 0,geoPoint (X j) (v j) 0⟫) +
      (⟪geoPoint (X i) (v i) 0,geoAcc (X j) (v j) 0⟫ +
      ⟪geoVel (X i) (v i) 0,geoVel (X j) (v j) 0⟫) =
      2*⟪v i,v j⟫ - ⟪X i,X j⟫ * (‖v i‖^2 + ‖v j‖^2) := by
    simp only [geo_acc_zero (hX _) (hv _),geo_vel_zero (hX _) (hv _),geo_zero,
      real_inner_smul_left,real_inner_smul_right]
    ring
  rw [← he]
  exact hsum

theorem geo_firstVar {f : ℝ → ℝ} {X v : Points n}
    (hf : ContDiff ℝ 2 f) (hX : UnitPoints X) (hv : Tangent X v) :
    HasDerivAt (fun t => Energy (dot f) (geodesic X v t)) (firstVar f X v) 0 := by
  have hSum : HasDerivAt
      (fun t => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), f (pathInner X v i j t))
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f ⟪X i,X j⟫ * edgeD X v i j) 0 := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have he : HasDerivAt f (deriv f ⟪X i,X j⟫) (pathInner X v i j 0) := by
      rw [pathInner_zero]
      exact (hf.differentiable (by norm_num) _).hasDerivAt
    simpa only [Function.comp_def,pathInnerD_zero X v hX hv] using
      he.comp 0 (pathInner_deriv X v i j 0)
  exact hSum

set_option backward.isDefEq.respectTransparency false in
theorem geo_secondVar {f : ℝ → ℝ} {X v : Points n}
    (hf : ContDiff ℝ 2 f) (hX : UnitPoints X) (hv : Tangent X v) :
    HasDerivAt (deriv (fun t => Energy (dot f) (geodesic X v t))) (secondVar f X v) 0 := by
  have hf' : Differentiable ℝ (deriv f) := ContDiff.differentiable_deriv_two hf
  have hdd : deriv (deriv f) = iteratedDeriv 2 f := by
    rw [show (2:ℕ) = 1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one]
  have hD : deriv (fun t => Energy (dot f) (geodesic X v t)) =
      fun t => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f (pathInner X v i j t) * pathInnerD X v i j t := by
    funext t
    apply HasDerivAt.deriv
    change HasDerivAt (fun t => ∑ i : Fin n,
      ∑ j ∈ Finset.univ.filter (fun j => i < j), f (pathInner X v i j t)) _ t
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact ((hf.differentiable (by norm_num) _).hasDerivAt.comp t (pathInner_deriv X v i j t))
  rw [hD]
  unfold secondVar
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have hd : HasDerivAt (deriv f) (iteratedDeriv 2 f ⟪X i,X j⟫) (pathInner X v i j 0) := by
    rw [← hdd, ← pathInner_zero X v i j]
    exact (hf' _).hasDerivAt
  have he := (hd.comp 0 (pathInner_deriv X v i j 0)).mul
    (pathInnerD_deriv_zero X v hX hv i j)
  refine (he.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simp only [Function.comp_apply,pathInner_zero,pathInnerD_zero X v hX hv,
    pow_two,mul_assoc] <;> ring

end Sphere.Proofs.M504Work
