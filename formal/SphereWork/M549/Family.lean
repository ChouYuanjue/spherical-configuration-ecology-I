import SphereWork.M549.Spectral
import SphereWork.M549.JetData
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-- A smoothly tuned potential, including its value at the limiting cap. -/
structure Family (ℓ : ℝ) where
  g : ℝ → ℝ → ℝ
  smooth : ∀ t, ContDiffAt ℝ ∞ (Function.uncurry g) (0,t)
  whole : ∀ δ, ContDiff ℝ ∞ (g δ)
  spectrum : ∀ᶠ δ in 𝓝 (0:ℝ), ∃ k, FiniteSpectrum (g δ) k
  tuned : ∀ᶠ δ in 𝓝 (0:ℝ), heightCoef (g δ) (codeQ+δ) = 2*ℓ*(eightL*δ)^2
  twist : 0 < cfLine 2 (g 0) codeQ 0 0 id

def Tracks (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ((f = softExp eightT2 ∧ ∃ s, Tendsto s (𝓝[>] (0:ℝ)) (𝓝 eightT2) ∧ ∀ δ, g δ = softExp (s δ)) ∨
    (f ≠ softExp eightT2 ∧ ∃ w, Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ δ t, g δ t = f t + w δ * scaledAtom 5 t))

lemma cap_near : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < codeQ + δ ∧ codeQ + δ < 1 :=
  (show Continuous (fun δ => codeQ+δ) by fun_prop).continuousAt.eventually
    (Ioo_mem_nhds (show 0 < codeQ+0 by rw [add_zero]; exact q_pos)
      (show codeQ+0 < 1 by rw [add_zero]; exact q_lt_one))

lemma invertible_of_injective {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : V →L[ℝ] V} (h : Function.Injective L) : L.IsInvertible := by
  have b : Function.Bijective L.toLinearMap :=
    ⟨h,LinearMap.injective_iff_surjective.mp (show Function.Injective L.toLinearMap from h)⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap b).toContinuousLinearEquiv,rfl⟩

namespace Spectrum

private def residual (ℓ : ℝ) (p : ℝ × ℝ) :=
  heightCoef (softExp p.2) (codeQ+p.1) - 2*ℓ*(eightL*p.1)^2

private lemma residual_smooth (h : M536) (ℓ : ℝ) :
    ContDiffAt ℝ ∞ (residual ℓ) (0,eightT2) := by
  have ht := t_pos h
  have c : Jet.Smooth (fun p : ℝ × ℝ => halfFn (softExp p.2) (codeQ+p.1)) (0,eightT2) := by
    apply halfFn_smooth (f := fun p : ℝ × ℝ => softExp p.2)
      (M := fun p => codeQ + p.1) (by fun_prop)
    · simpa using q_pos
    · simpa using q_lt_one
    intro t
    unfold Function.uncurry softExp
    fun_prop (disch := exact ht.ne')
  have a := c.smoothA.sub (show ContDiffAt ℝ ∞
    (fun p : ℝ × ℝ => 2*ℓ*(eightL*p.1)^2) (0,eightT2) by fun_prop)
  refine a.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.tendsto ((0:ℝ),eightT2)).eventually cap_near] with p hp
  exact congrArg (fun z => z - 2*ℓ*(eightL*p.1)^2) (Jet.height_eq (reg_soft p.2) hp.1 hp.2)

lemma tune_pure (h : M536) (a : M546) (ℓ : ℝ) :
    ∃ s : ℝ → ℝ, s 0 = eightT2 ∧ ContDiffAt ℝ ∞ s 0 ∧
      ∀ᶠ δ in 𝓝 (0:ℝ), heightCoef (softExp (s δ)) (codeQ+δ) = 2*ℓ*(eightL*δ)^2 := by
  let L := ContinuousLinearMap.inr ℝ ℝ ℝ
  have c := residual_smooth h ℓ
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let D := (fderiv ℝ (residual ℓ) (0,eightT2)).comp L
  have d : HasFDerivAt (residual ℓ ∘ L) D eightT2 :=
    (c.differentiableAt n).hasFDerivAt.comp eightT2 L.hasFDerivAt
  have e : residual ℓ ∘ L = fun s => heightCoef (softExp s) codeQ := by
    funext s
    change heightCoef (softExp s) (codeQ+0) - 2*ℓ*(eightL*0)^2 = _
    simp
  rw [e] at d
  have pos : 0 < D 1 := by rw [← d.hasDerivAt.deriv]; exact a.2.1
  have inv : D.IsInvertible := by
    apply invertible_of_injective
    intro x y hxy
    apply mul_right_cancel₀ pos.ne'
    have u := D.map_smul x 1
    have v := D.map_smul y 1
    simp only [smul_eq_mul,mul_one] at u v
    rw [← u,← v,hxy]
  refine ⟨c.implicitFunction n inv,c.implicitFunction_apply_self n inv,
    c.contDiffAt_implicitFunction n inv,?_⟩
  filter_upwards [c.eventually_apply_implicitFunction n inv] with δ he
  exact sub_eq_zero.mp (he.trans (by simp [residual,height_zero h]))

lemma pure_family (h : M536) (a : M546) (b : M535) (ℓ : ℝ) :
    ∃ F : Family ℓ, F.g 0 = softExp eightT2 ∧ Tracks (softExp eightT2) F.g := by
  obtain ⟨s,e,ds,tune⟩ := tune_pure h a ℓ
  have pos : 0 < s 0 := e.symm ▸ t_pos h
  have ev : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < s δ := ds.continuousAt.eventually (lt_mem_nhds pos)
  have tw : 0 < cfLine 2 (softExp (s 0)) codeQ 0 0 id := by
    have z := (b _ pos).2.1
    unfold eightGamma at z
    linarith
  have reg (t) : ContDiffAt ℝ ∞ (Function.uncurry (fun δ => softExp (s δ))) (0,t) := by
    unfold Function.uncurry softExp
    fun_prop (disch := exact pos.ne')
  let F : Family ℓ := ⟨fun δ => softExp (s δ),reg,fun _ => reg_soft _,
    ev.mono (fun _ hδ => ⟨1,pure_spec hδ⟩),tune,tw⟩
  have lim := ds.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [e] at lim
  exact ⟨F,congrArg softExp e,Or.inl ⟨rfl,s,lim,fun _ => rfl⟩⟩

end Spectrum

end Sphere.Proofs.M549Work
