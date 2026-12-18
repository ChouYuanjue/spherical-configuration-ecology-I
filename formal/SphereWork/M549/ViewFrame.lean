import SphereWork.M549.Observe
import SphereWork.M549.Persist

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact

def regular (f : Coord → Coord) (z : Coord) :=
  DifferentiableAt ℝ f z ∧ Function.Injective (fderiv ℝ f z)

lemma regular.comp {f g : Coord → Coord} {z : Coord}
    (hg : regular g (f z)) (hf : regular f z) : regular (g ∘ f) z := by
  refine ⟨hg.1.comp _ hf.1,?_⟩
  rw [fderiv_comp _ hg.1 hf.1]
  exact hg.2.comp hf.2

lemma regular_of_left {f g : Coord → Coord} {z : Coord}
    (df : DifferentiableAt ℝ f z) (dg : DifferentiableAt ℝ g (f z))
    (e : (g ∘ f) =ᶠ[𝓝 z] id) : regular f z := by
  have q := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ dg df,fderiv_id] at q
  refine ⟨df,?_⟩
  intro a b h
  have u : (fderiv ℝ g (f z)).comp (fderiv ℝ f z) a =
      (fderiv ℝ g (f z)).comp (fderiv ℝ f z) b := congrArg (fderiv ℝ g (f z)) h
  rw [q] at u
  exact u

lemma stretch_regular {δ : ℝ} (h : 0 < δ) (z : Coord) : regular (stretch δ) z :=
  regular_of_left (g := unstretch δ) (by unfold stretch uh vh; fun_prop)
    (by unfold unstretch; fun_prop) (Eventually.of_forall (inv_stretch h))

end Contact

namespace Family.Chart
open Contact
variable {ℓ : ℝ} {P : Family ℓ} (C : P.Chart)

lemma frame_near : ∀ᶠ p in 𝓝 ((0:ℝ),P.center), 0 < p.1 →
    regular (read ∘ C.view p.1) p.2 := by
  have c : ContDiffAt ℝ 1 (Function.uncurry C.inv) (0,P.center) := C.smooth.of_le (by simp)
  have d : ContDiffAt ℝ 1 (Function.uncurry P.rect) (0,P.center) :=
    (P.rect_smooth _).of_le (by simp)
  have u : Tendsto (fun p : ℝ × Coord => (p.1,stretch p.1 (C.inv p.1 p.2)))
      (𝓝 (0,P.center)) (𝓝 (0,0)) :=
    (continuous_fst.tendsto _).prodMk_nhds ((continuous_snd.tendsto base).comp
      ((params_tendsto P.center).comp C.tendsto))
  filter_upwards [C.right.eventually_nhds,c.eventually (by norm_num),
    C.tendsto.eventually (d.eventually (by norm_num)),u.eventually observe_near]
    with p r a b o h
  have k : regular (C.inv p.1) p.2 := regular_of_left (g := P.rect p.1)
    ((fixed_smooth a).differentiableAt one_ne_zero)
    ((fixed_smooth b).differentiableAt one_ne_zero)
    (open_test (x := p.1) (y := p.2) (f := fun δ y => P.rect δ (C.inv δ y) = y) r)
  rw [show read ∘ C.view p.1 = observe p.1 ∘ stretch p.1 ∘ C.inv p.1 from
    funext fun _ => read_shape _ _]
  exact regular.comp o ((stretch_regular h _).comp k)

lemma view_C2 : ContDiffAt ℝ 2 (Function.uncurry C.view) (0,P.center) := by
  have c := shapeAt_smooth P.center
  rw [← C.init] at c
  exact (c.comp (f := fun p : ℝ × Coord => (p.1,C.inv p.1 p.2)) (0,P.center)
    (contDiffAt_fst.prodMk C.smooth)).of_le (by simp)

end Family.Chart

end Sphere.Proofs.M549Work
