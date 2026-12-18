/- Adapted from SphereWork/M506/Implicit.lean by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0. -/
/- The directional derivative, here along affine lines in each fibre.
   Adapted from SphereWork/M618/Implicit.lean by @inertia42 (PR #834),
   0cdb443366f3b93c565bfd034bc675f168e0a4ed, CC BY-NC 4.0. -/
import SphereWork.M584.Tube
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

noncomputable section
namespace Sphere.Proofs.M584Work
open Filter Metric Set
open scoped BigOperators Topology NNReal

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

def grad (f : P × V → ℝ) (p : P × V) : V →L[ℝ] ℝ :=
  fderiv ℝ (fun v => f (p.1,v)) p.2

theorem grad_smooth {f : P × V → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (grad f) := by
  let I := ContinuousLinearMap.inr ℝ P V
  let B := (ContinuousLinearMap.compL ℝ V (P × V) ℝ).flip I
  have he : grad f = B ∘ fderiv ℝ f := by
    funext p
    have a : HasFDerivAt (fun v : V => (p.1,v)) I p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _)
    exact (((hf.differentiable (by decide)) p).hasFDerivAt.comp p.2 a).fderiv
  rw [he]
  exact B.contDiff.comp (hf.fderiv_right (by decide))

def hessian (f : P × V → ℝ) (p : P × V) (v : V) : ℝ :=
  fderiv ℝ (grad f) p (0,v) v

lemma hessian_cont {f : P × V → ℝ} (hf : ContDiff ℝ 3 f) :
    Continuous (fun p : (P × V) × V => hessian f p.1 p.2) := by
  have d : ContDiff ℝ 1 (fderiv ℝ (grad f)) := (grad_smooth hf).fderiv_right (by decide)
  have c := d.continuous
  unfold hessian
  fun_prop

lemma hessian_line {f : P × V → ℝ} (hf : ContDiff ℝ 3 f) (p : P) (x v : V) (s : ℝ) :
    deriv (deriv (fun t : ℝ => f (p,x + t • v))) s =
      hessian f (p,x + s • v) v := by
  let u : ℝ → P × V := fun t => (p,x + t • v)
  have hv (t : ℝ) : HasDerivAt (fun r : ℝ => x + r • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  have hd (t : ℝ) : HasDerivAt u (0,v) t :=
    (hasDerivAt_const t p).prodMk (hv t)
  let A := ContinuousLinearMap.apply ℝ ℝ v
  have e : deriv (fun t : ℝ => f (p,x + t • v)) = (A ∘ grad f) ∘ u := by
    funext t
    have a : DifferentiableAt ℝ (fun y : V => f (p,y)) (x + t • v) :=
      (show DifferentiableAt ℝ f (p,x + t • v) from hf.differentiable (by decide) _).comp _
        (show DifferentiableAt ℝ (fun y : V => (p,y)) (x + t • v) by fun_prop)
    exact (a.hasFDerivAt.comp_hasDerivAt t (hv t)).deriv
  rw [e]
  have d : HasFDerivAt (A ∘ grad f) (A.comp (fderiv ℝ (grad f) (u s))) (u s) :=
    A.hasFDerivAt.comp _ ((grad_smooth hf).differentiable (by decide) _).hasFDerivAt
  exact (d.comp_hasDerivAt s (hd s)).deriv

lemma hessian_open [FiniteDimensional ℝ V] {f : P × V → ℝ} (hf : ContDiff ℝ 3 f)
    (hp : ∀ v : V, v ≠ 0 → 0 < deriv (deriv (fun t : ℝ => f (0,t • v))) 0) :
    ∀ᶠ z in 𝓝 (0 : P × V), ∀ v : V, v ≠ 0 → 0 < hessian f z v := by
  have c := hessian_cont hf
  have h : ∀ᶠ z in 𝓝 (0 : P × V), ∀ v ∈ sphere (0 : V) 1, 0 < hessian f z v := by
    apply tube (isCompact_sphere _ _)
    intro v hv
    have ne : v ≠ 0 := by intro h; simp [h] at hv
    have a : 0 < hessian f 0 v := by
      have e := hessian_line hf 0 0 v 0
      simp only [zero_add,zero_smul] at e
      exact (hp v ne).trans_eq e
    exact c.continuousAt.eventually (lt_mem_nhds a)
  filter_upwards [h] with z hz
  intro v ne
  let a := ‖v‖⁻¹
  have p := norm_pos_iff.mpr ne
  have hv : a • v ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      inv_mul_cancel₀ p.ne']
  have hsc : hessian f z (a • v) = a^2 * hessian f z v := by
    have eq : ((0,a • v) : P × V) = a • ((0,v) : P × V) := by simp
    simp only [hessian,eq,map_smul,smul_apply,smul_eq_mul]
    ring
  exact pos_of_mul_pos_right ((hz _ hv).trans_eq hsc) (sq_nonneg _)

end Sphere.Proofs.M584Work
