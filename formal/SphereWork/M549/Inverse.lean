import SphereWork.M549.Joint

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [CompleteSpace V] {f : ℝ → V → V} {x : V}

/-- The initial parameter map is the identity. Its local inverses
vary smoothly in both the parameter and the target. -/
theorem param_inverse (c : ContDiffAt ℝ ∞ (Function.uncurry f) (0,x))
    (e : f 0 = id) :
    ∃ g : ℝ → V → V, ContDiffAt ℝ ∞ (Function.uncurry g) (0,x) ∧
      g 0 x = x ∧ (∀ᶠ p in 𝓝 ((0:ℝ),x), f p.1 (g p.1 p.2) = p.2) ∧
      (∀ᶠ p in 𝓝 ((0:ℝ),x), g p.1 (f p.1 p.2) = p.2) := by
  let F := fun p : (ℝ × V) × V => f p.1.1 p.2 - p.1.2
  let b := ((0:ℝ),x)
  let u := (b,x)
  have zero : F u = 0 := by simp [u,b,F,e]
  have d : ContDiffAt ℝ ∞ F u :=
    (c.comp (f := fun p : (ℝ × V) × V => (p.1.1,p.2)) u (by fun_prop)).sub (by fun_prop)
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let R := ContinuousLinearMap.inr ℝ (ℝ × V) V
  have lin : HasFDerivAt (fun z => (b,z)) R x :=
    (hasFDerivAt_const b x).prodMk (hasFDerivAt_id x)
  have a : HasFDerivAt (fun z => f 0 z - x) ((fderiv ℝ F u).comp R) x :=
    (d.differentiableAt n).hasFDerivAt.comp _ lin
  rw [e] at a
  have inv : ((fderiv ℝ F u).comp R).IsInvertible := by
    rw [a.unique ((hasFDerivAt_id x).sub_const x)]
    exact invertible_of_injective Function.injective_id
  refine ⟨Function.curry (d.implicitFunction n inv),d.contDiffAt_implicitFunction n inv,
    d.implicitFunction_apply_self n inv,?_,?_⟩
  · filter_upwards [d.eventually_apply_implicitFunction n inv] with p hp
    exact sub_eq_zero.mp (hp.trans zero)
  · let Y := fun p : ℝ × V => ((p.1,f p.1 p.2),p.2)
    have y : ContinuousAt Y b :=
      (continuousAt_fst.prodMk c.continuousAt).prodMk continuousAt_snd
    have t : Tendsto Y (𝓝 b) (𝓝 u) := by simpa [Y,b,u,Function.uncurry,e] using y.tendsto
    filter_upwards [t.eventually (d.eventually_apply_eq_iff_implicitFunction n inv)] with p hp
    apply hp.mp
    rw [zero]
    exact sub_self _

end

end Sphere.Proofs.M549Work
