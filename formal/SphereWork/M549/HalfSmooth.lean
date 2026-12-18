import SphereWork.M549.JetSmooth
import SphereWork.M549.Energy4

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Joint parameter dependence of the half-turn family. -/

lemma q_lt_one : codeQ < 1 := by linarith [q_bounds]

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
    {f : P → ℝ → ℝ} {M u v ψ : P → ℝ}

lemma polar_smooth {z a : P → ℝ} (hz : ContDiffAt ℝ ∞ z p)
    (ha : ContDiffAt ℝ ∞ a p) (h : z p ^ 2 < 1) :
    ContDiffAt ℝ ∞ (fun t => polar (z t) (a t)) p := by
  have hs : ContDiffAt ℝ ∞ (fun t => Real.sqrt (1 - z t ^ 2)) p :=
    (contDiffAt_const.sub (hz.pow 2)).sqrt (by linarith)
  apply contDiffAt_euclidean.mpr
  intro i
  fin_cases i
  · exact hs.mul (Real.contDiff_cos.contDiffAt.comp p ha)
  · exact hs.mul (Real.contDiff_sin.contDiffAt.comp p ha)
  · exact hz

lemma half_smooth (m : ContDiffAt ℝ ∞ M p)
    (a : ContDiffAt ℝ ∞ u p) (b : ContDiffAt ℝ ∞ v p) (d : ContDiffAt ℝ ∞ ψ p)
    (h : 0 < M p) (l : M p < 1) (hu : u p = 0) (hv : v p = 0) :
    ContDiffAt ℝ ∞ (fun t => inHalf (M t) (u t) (v t) (ψ t)) p := by
  have r := m.sqrt h.ne'
  have aa : ContDiffAt ℝ ∞ (fun t => Real.sqrt (M t) * Real.exp (u t)) p := by fun_prop
  have bb : ContDiffAt ℝ ∞ (fun t => -(Real.sqrt (M t) * Real.exp (v t))) p := by fun_prop
  have hh : ContDiffAt ℝ ∞ (fun t => Real.sqrt (M t) * Real.exp (-u t)) p := by fun_prop
  have ee : ContDiffAt ℝ ∞ (fun t => -(Real.sqrt (M t) * Real.exp (-v t))) p := by fun_prop
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [inHalf] <;>
    apply polar_smooth <;> first | assumption | fun_prop | simpa [hu,hv,Real.sq_sqrt h.le] using l

lemma family_energy {X : P → Points 8} (cx : ContDiffAt ℝ ∞ X p)
    (cf : ∀ t, ContDiffAt ℝ ∞ (Function.uncurry f) (p,t)) :
    ContDiffAt ℝ ∞ (fun z => Energy (dot (f z)) (X z)) p := by
  unfold Energy dot
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have ci := contDiffAt_pi.mp cx i
  have cj := contDiffAt_pi.mp cx j
  exact (cf _).comp (f := fun z => (z,⟪X z i,X z j⟫)) p
    (contDiffAt_id.prodMk (ci.inner ℝ cj))

lemma halfFn_smooth (m : ContDiffAt ℝ ∞ M p)
    (h : 0 < M p) (l : M p < 1) (cf : ∀ t, ContDiffAt ℝ ∞ (Function.uncurry f) (p,t)) :
    Jet.Smooth (fun z => halfFn (f z) (M z)) p := by
  have cx : ContDiffAt ℝ ∞ (fun z : (P × ℝ × ℝ × ℝ) => inHalf (M z.1) z.2.1 z.2.2.1 z.2.2.2) (p,0,0,0) :=
    half_smooth (M := fun z : (P × ℝ × ℝ × ℝ) => M z.1) (u := fun z => z.2.1) (v := fun z => z.2.2.1)
      (ψ := fun z => z.2.2.2) (m.comp _ contDiffAt_fst) (by fun_prop)
      (by fun_prop) (by fun_prop) h l rfl rfl
  apply family_energy (f := fun z : (P × ℝ × ℝ × ℝ) => f z.1) cx
  intro t
  exact (cf t).comp (f := fun z : (P × ℝ × ℝ × ℝ) × ℝ => (z.1.1,z.2)) ((p,0,0,0),t) (by fun_prop)

end

lemma smooth_fixed {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : 0 < M) (l : M < 1) :
    Jet.Smooth (fun _ : ℝ => halfFn f M) 0 :=
  halfFn_smooth (f := fun _ : ℝ => f) (M := fun _ => M) contDiffAt_const h l
    (fun _ => hf.contDiffAt.comp _ contDiffAt_snd)

end Sphere.Proofs.M549Work
