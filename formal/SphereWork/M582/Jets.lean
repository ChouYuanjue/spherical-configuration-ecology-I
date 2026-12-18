import SphereWork.M582.Lagrange

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n d : ℕ} {X y : Points n} {f : ℝ → ℝ} {q : ℝ}

def corr (X y : Points n) (q : ℝ) (v : Points n) (t : ℝ) :=
  ∑ i, ∑ j, contact X q y i j * (Circle.g X v i j t - q)

def corrD (X y : Points n) (q : ℝ) (v : Points n) (t : ℝ) :=
  ∑ i, ∑ j, contact X q y i j * Circle.g' X v i j t

def corrDD (X y : Points n) (q : ℝ) (v : Points n) :=
  ∑ i, ∑ j, contact X q y i j *
    (2*⟪v i,v j⟫ - q*(‖v i‖^2+‖v j‖^2))

private lemma corr_has (X y : Points n) (q : ℝ) (v : Points n) (t : ℝ) :
    HasDerivAt (corr X y q v) (corrD X y q v t) t := by
  unfold corr corrD
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    ((Circle.hasDerivAt_g X v i j t).sub_const q).const_mul _

lemma corr_d (X y : Points n) (q : ℝ) (v : Points n) :
    HasDerivAt (corr X y q v) (work X q y v) 0 := by
  simpa only [corrD,work,Circle.g'_zero] using corr_has X y q v 0

lemma corr_dd (X y : Points n) (q : ℝ) (v : Points n) :
    HasDerivAt (deriv (corr X y q v)) (corrDD X y q v) 0 := by
  have de : deriv (corr X y q v) = corrD X y q v :=
    funext fun t => (corr_has X y q v t).deriv
  rw [de]
  unfold corrD corrDD
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  by_cases h : i < j ∧ ⟪X i,X j⟫ = q
  · have a := (Circle.hasDerivAt_g'_zero X v i j).const_mul (contact X q y i j)
    rwa [h.2] at a
  · simp only [contact,ite_eq_right h,zero_mul]
    exact hasDerivAt_const 0 0

variable (e : Vec d ≃L[ℝ] sectionSpace X)

lemma lag_derivatives (cx : Configuration X) (sx : Centered X) (hf : ContDiff ℝ 3 f)
    {u : Vec d} (su : Centered (e u).val)
    (de : ∀ i j, edgeD X (e u).val i j = edgeD X y i j) (q : ℝ) (v : Vec d) :
    fderiv ℝ (lag e q u f) 0 v = firstVar f X (e v).val + work X q y (e v).val ∧
    hessAt (lag e q u f) 0 v = secondVar f X (e v).val + corrDD X y q (e v).val := by
  have reg := lag_reg e cx hf q u
  let w := (e v).val
  have nw : normalSlice X w := (e v).property
  let B (t) := Energy (dot f) (sphericalPath X w t)
  let A := corr X y q w
  have eq : (fun t : ℝ => lag e q u f (t • v)) = fun t => B t + A t := by
    funext t
    rw [lag_eq e cx sx q su de]
    unfold base
    rw [chart_line]
    rfl
  have c := circle_variation n f X w (hf.of_le (by decide)).contDiffOn cx nw.1
  constructor
  · apply (line_zero reg v).unique
    rw [eq]
    exact c.2.1.fun_add (corr_d X y q w)
  · apply (dd_zero reg v).unique
    rw [eq]
    have sm : ContDiff ℝ 2 (fun P : Points n => Energy (dot f) P) :=
      (base_smooth hf).of_le (by decide)
    have d : Differentiable ℝ B := (sm.comp (sphere_reg X w)).differentiable (by decide)
    have a : Differentiable ℝ A := fun t => (corr_has X y q w t).differentiableAt
    have e' : deriv (fun t => B t + A t) = fun t => deriv B t + deriv A t := by
      funext t
      exact ((d t).hasDerivAt.fun_add (a t).hasDerivAt).deriv
    rw [e']
    exact c.2.2.fun_add (corr_dd X y q w)

end Sphere.Proofs.M582Work
