import SphereWork.M549.ViewFrame
import SphereWork.M549.EvenSpan
import SphereWork.M549.Profiles

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Family.Chart
open Contact
variable {ℓ : ℝ} {P : Family ℓ} (C : P.Chart)
variable {δ : ℝ} {z : Coord}

private lemma turn_fixed (d : DifferentiableAt ℝ (C.view δ) z) (w : Coord) :
    paired (fderiv ℝ (C.view δ) z w) := by
  have e : T.toContinuousLinearMap ∘ C.view δ = C.view δ :=
    funext fun _ => T_eq.mpr (C.view_paired _ _)
  have u := T.toContinuousLinearMap.hasFDerivAt.comp _ d.hasFDerivAt
  rw [e] at u
  apply T_eq.mp
  exact DFunLike.congr_fun (u.unique d.hasFDerivAt) w

private lemma azimuth_fixed (d : DifferentiableAt ℝ (C.view δ) z) (w : Coord) :
    fixAngle (fderiv ℝ (C.view δ) z w) = 0 := by
  have e : fixAngle ∘ C.view δ = fun _ => 0 := by
    funext t
    rw [Function.comp_apply,view,as_ring]
    rfl
  have u := fixAngle.hasFDerivAt.comp _ d.hasFDerivAt
  rw [e] at u
  exact DFunLike.congr_fun (u.unique (hasFDerivAt_const 0 z)) w

lemma span (d : DifferentiableAt ℝ (C.view δ) z) (r : regular (read ∘ C.view δ) z)
    (b : ∀ᶠ y in 𝓝 z, C.Profile δ y) :
    EvenSpan (C.view δ z) (fderiv ℝ (C.view δ) z) := by
  let V := fderiv ℝ (C.view δ) z
  have q : Function.Injective (read.comp V).toLinearMap := by
    have i := r.2
    have u := read.hasFDerivAt.comp _ d.hasFDerivAt
    rw [u.fderiv] at i
    exact i
  have u (w) : Tangent (C.view δ z) (V w) ∧ bars (C.view δ z) (V w) ∧
      paired (V w) ∧ fixAngle (V w) = 0 :=
    ⟨velocity_tangent d w (b.mono fun _ h => h.cfg.2),
      fun i => const_edge d w (M := cap δ) (b.mono fun _ h => h.locked i),
      C.turn_fixed d w,C.azimuth_fixed d w⟩
  change EvenSpan (C.view δ z) V
  rw [view,as_ring] at u ⊢
  exact span_ring b.self_of_nhds.good V u (LinearMap.injective_iff_surjective.mp q)

structure Patch (δ : ℝ) (z : Coord) : Prop where
  profile : ∀ᶠ y in 𝓝 z, C.Profile δ y
  smooth : ContDiffAt ℝ 2 (C.view δ) z
  span : EvenSpan (C.view δ z) (fderiv ℝ (C.view δ) z)

lemma patch_near (h : P.strict) :
    ∀ᶠ p in 𝓝 ((0:ℝ),P.center), 0 < p.1 → C.Patch p.1 p.2 := by
  filter_upwards [(C.profile_near h).eventually_nhds,C.frame_near,
    C.view_C2.eventually (by norm_num)] with p a b c d
  have u : ∀ᶠ y in 𝓝 p.2, C.Profile p.1 y :=
    (open_test (x := p.1) (y := p.2) (f := fun δ y => 0 < δ → C.Profile δ y) a).mono
      fun _ h => h d
  have v := fixed_smooth c
  exact ⟨u,v,C.span (v.differentiableAt (by norm_num)) (b d) u⟩

end Family.Chart

end Sphere.Proofs.M549Work
