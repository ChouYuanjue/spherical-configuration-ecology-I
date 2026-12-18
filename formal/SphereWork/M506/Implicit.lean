/- The second directional derivative identity, here with arbitrary parameter space.
   Adapted from SphereWork/M618/Implicit.lean by @inertia42 (PR #834),
   0cdb443366f3b93c565bfd034bc675f168e0a4ed, CC BY-NC 4.0. -/
import SphereTasks.Part5
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

noncomputable section
namespace Sphere.Proofs.M506Work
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

lemma grad_line {f : P × V → ℝ} (hf : ContDiff ℝ 3 f) (v : V) :
    deriv (deriv (fun t : ℝ => f (0,t • v))) 0 =
      fderiv ℝ (grad f) 0 (0,v) v := by
  let u : ℝ → P × V := fun t => (0,t • v)
  have h0 : u 0 = 0 := by simp [u]
  have hd (t : ℝ) : HasDerivAt u (0,v) t := by
    have e : u = fun r : ℝ => r • ((0,v) : P × V) := by funext r; simp [u]
    rw [e]; simpa using (hasDerivAt_id' t).smul_const ((0,v) : P × V)
  let A := ContinuousLinearMap.apply ℝ ℝ v
  have e : deriv (fun t : ℝ => f (0,t • v)) =ᶠ[𝓝 0] (A ∘ grad f) ∘ u := by
    filter_upwards with t
    have a : DifferentiableAt ℝ (fun x : V => f (0,x)) (t • v) :=
      (show DifferentiableAt ℝ f (0,t • v) from hf.differentiable (by decide) _).comp (t • v)
        (show DifferentiableAt ℝ (fun x : V => ((0:P),x)) (t • v) by fun_prop)
    have hv : HasDerivAt (fun r : ℝ => r • v) v t := by
      simpa using (hasDerivAt_id' t).smul_const v
    exact (a.hasFDerivAt.comp_hasDerivAt t hv).deriv
  rw [e.deriv_eq]
  have d : HasFDerivAt (A ∘ grad f) (A.comp (fderiv ℝ (grad f) 0)) (u 0) := by
    rw [h0]
    exact A.hasFDerivAt.comp _ ((grad_smooth hf).differentiable (by decide) _).hasFDerivAt
  exact (d.comp_hasDerivAt 0 (hd 0)).deriv

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ P]

/-- Invert the parameter together with the normal gradient. The left inverse
on the whole product neighbourhood captures every nearby stationary point. -/
theorem stationary_graph {f : P × V → ℝ} (hf : ContDiff ℝ 3 f)
    (h0 : grad f 0 = 0)
    (hpos : ∀ v : V, v ≠ 0 → 0 < deriv (deriv (fun t : ℝ => f (0,t • v))) 0) :
    ∃ p : P → V, p 0 = 0 ∧ ContDiffAt ℝ 2 p 0 ∧
      (∀ᶠ w in 𝓝 0, grad f (w,p w) = 0) ∧
      ∀ᶠ z : P × V in 𝓝 0, grad f z = 0 → z.2 = p z.1 := by
  let : CompleteSpace (P × V) := FiniteDimensional.completeSpace ℝ _
  let F : P × V → P × (V →L[ℝ] ℝ) := fun x => (x.1,grad f x)
  have hF : ContDiffAt ℝ 2 F 0 := (contDiff_fst.prodMk (grad_smooth hf)).contDiffAt
  have hz : F 0 = 0 := Prod.ext rfl h0
  let D := fderiv ℝ F 0
  have hi : Function.Injective D := by
    apply (LinearMap.ker_eq_bot (f := D.toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨p,v⟩ h
    change fderiv ℝ (fun x : P × V => (x.1,grad f x)) 0 (p,v) = 0 at h
    have a := (ContinuousLinearMap.fst ℝ P V).hasFDerivAt (x := (0:P × V))
    have b := ((grad_smooth hf).differentiable (by decide) 0).hasFDerivAt
    erw [(a.prodMk b).fderiv] at h
    have hp : p = 0 := congrArg Prod.fst h
    subst p
    by_cases hv : v = 0
    · subst v; rfl
    have he : fderiv ℝ (grad f) 0 (0,v) = 0 := congrArg Prod.snd h
    have hh := hpos v hv
    rw [grad_line hf,he] at hh
    exact (lt_irrefl _ hh).elim
  have dim : Module.finrank ℝ (P × V) = Module.finrank ℝ (P × (V →L[ℝ] ℝ)) := by
    rw [Module.finrank_prod,Module.finrank_prod,
      ← (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] V →L[ℝ] ℝ).finrank_eq,
      Module.finrank_linearMap]
    simp
  let E := (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hi dim).toContinuousLinearEquiv
  have hd : HasFDerivAt F (E : (P × V) →L[ℝ] P × (V →L[ℝ] ℝ)) 0 :=
    (hF.differentiableAt (by decide)).hasFDerivAt
  have hs := hF.hasStrictFDerivAt hd (by decide)
  let J := hs.localInverse F E 0
  have hJ : ContDiffAt ℝ 2 J (F 0) := hF.to_localInverse hd (by decide)
  have hJ0 : J (F 0) = 0 := hs.localInverse_apply_image
  have hr : ∀ᶠ y in 𝓝 (F 0), F (J y) = y := hs.eventually_right_inverse
  rw [hz] at hJ hJ0 hr
  let I := ContinuousLinearMap.inl ℝ P (V →L[ℝ] ℝ)
  let p : P → V := fun w => (J (I w)).2
  have ht : Tendsto I (𝓝 0) (𝓝 0) := (map_zero I) ▸ I.continuous.continuousAt.tendsto
  refine ⟨p,congrArg Prod.snd hJ0,?_,?_,?_⟩
  · have j : ContDiffAt ℝ 2 J (I 0) := by rw [map_zero]; exact hJ
    exact (j.comp 0 (I.contDiff.contDiffAt (x := 0))).snd
  · filter_upwards [ht.eventually hr] with w hw
    have a : (J (I w)).1 = w := congrArg Prod.fst hw
    have b : grad f ((J (I w)).1,(J (I w)).2) = 0 := congrArg Prod.snd hw
    rw [a] at b
    exact b
  · filter_upwards [hs.eventually_left_inverse] with z h hgrad
    have e : F z = I z.1 := Prod.ext rfl hgrad
    exact congrArg Prod.snd ((show J (F z) = z from h).symm.trans (congrArg J e))

end Sphere.Proofs.M506Work
