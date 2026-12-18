import SphereWork.M577.Branch

noncomputable section
namespace Sphere.Proofs.M577Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Param → F} {p : Param}

def angular (f : Param → F) (p : Param) := deriv (fun t => f (p.1,t)) p.2
def curvature (f : Param → F) (p : Param) := iteratedDeriv 2 (fun t => f (p.1,t)) p.2

lemma slice_smooth (h : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 2 (fun t => f (p.1,t)) p.2 :=
  h.comp (f := fun t => (p.1,t)) p.2 (contDiffAt_const.prodMk contDiffAt_id)

private lemma partial_smooth {m n : WithTop ℕ∞} (hm : m + 1 ≤ n)
    (hf : ContDiffAt ℝ n f p) : ContDiffAt ℝ m (angular f) p := by
  let H := fun y : Param => fun t : ℝ => f (y.1,t)
  have c : ContDiffAt ℝ n (Function.uncurry H) (p,p.2) :=
    hf.comp (f := fun z : Param × ℝ => (z.1.1,z.2)) (p,p.2)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have h : ContDiffAt ℝ m (fun y : Param => fderiv ℝ (H y) y.2) p :=
    c.fderiv (g := Prod.snd) contDiffAt_snd hm
  exact h.clm_apply (contDiffAt_const (c := (1:ℝ)))

lemma angular_continuous (hf : ContDiffAt ℝ 2 f p) : ContinuousAt (angular f) p :=
  (partial_smooth (m := 1) (by norm_num) hf).continuousAt

lemma curvature_continuous (hf : ContDiffAt ℝ 2 f p) : ContinuousAt (curvature f) p := by
  have h₁ := partial_smooth (m := 1) (by norm_num) hf
  have h₂ := partial_smooth (m := 0) (by norm_num) h₁
  have e : curvature f = angular (angular f) := by
    funext z
    simp only [curvature,angular,iteratedDeriv_succ,iteratedDeriv_zero]
  rw [e]
  exact h₂.continuousAt

end

private lemma trig (θ : ℝ) : ∏ i, (6 * dir θ i ^ 2 - 2) = 2 * Real.cos (6*θ) := by
  have alg (a b : ℝ) :
      (6*(-a+b)^2-2)*(6*(-a + -b)^2-2)*(6*(a*2)^2-2) =
      ((6*(a^2+b^2)-2)^2-144*a^2*b^2)*(24*a^2-2) := by ring
  rw [Fin.prod_univ_three]
  simp [dir]
  rw [alg,show (6:ℝ)*θ = 2*(3*θ) by ring,Real.cos_two_mul,Real.cos_three_mul]
  norm_num [div_pow,Real.sq_sqrt,Real.sin_sq]
  ring

lemma Branch.limiting_product (B : Branch) :
    (fun θ => B.prodA (0,θ)) =ᶠ[𝓝 (0:ℝ)] fun θ => 2 * Real.cos (6*θ) := by
  have c : Continuous (fun θ : ℝ => ((0:ℝ),θ)) := by fun_prop
  filter_upwards [(c.tendsto 0).eventually B.graph] with θ h
  change equation ((0,θ),B.w (0,θ)) = 8 at h
  rw [equation_zero] at h
  have e (i) : B.A (0,θ) i = 6 * dir θ i ^ 2 - 2 := by
    rw [A,h,increment_zero]
    ring
  simpa only [prodA,e] using trig θ

lemma Branch.curvature_zero (B : Branch) : curvature B.prodA 0 = -72 := by
  let f (t : ℝ) := 2 * Real.cos (6*t)
  let g (t : ℝ) := -12 * Real.sin (6*t)
  have d (t : ℝ) : HasDerivAt f (g t) t := by
    convert (((hasDerivAt_id' t).const_mul 6).cos).const_mul 2 using 1
    unfold g
    ring
  have dd : HasDerivAt g (-72) 0 := by
    convert (((hasDerivAt_id' (0:ℝ)).const_mul 6).sin).const_mul (-12) using 1
    norm_num
  have e : deriv (fun θ => B.prodA (0,θ)) =ᶠ[𝓝 (0:ℝ)] g :=
    B.limiting_product.deriv.trans (Eventually.of_forall fun t => (d t).deriv)
  change iteratedDeriv 2 (fun θ => B.prodA (0,θ)) 0 = _
  rw [iteratedDeriv_succ,iteratedDeriv_one,e.deriv.eq_of_nhds,dd.deriv]

end Sphere.Proofs.M577Work
