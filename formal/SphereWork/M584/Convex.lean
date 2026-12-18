import SphereWork.M584.Hessian
import Mathlib.Analysis.Convex.Deriv

noncomputable section
namespace Sphere.Proofs.M584Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A uniform uniqueness statement on a *closed* ball. This also controls
possible boundary minimizers, without assuming stationarity at the centre. -/
lemma unique_ball {F : ℝ × V → ℝ} (hf : ContDiff ℝ 3 F) {t r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ closedBall (0 : V) r, ∀ v, v ≠ 0 → 0 < hessian F (t,x) v) :
    ∃ x ∈ closedBall (0 : V) r, ∀ y ∈ closedBall (0 : V) r,
      F (t,x) ≤ F (t,y) ∧ (F (t,x) = F (t,y) → y = x) := by
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  have c : Continuous (fun x => F (t,x)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,hx,m⟩ := (isCompact_closedBall (0 : V) r).exists_isMinOn
    ⟨0,mem_closedBall_self hr.le⟩ c.continuousOn
  refine ⟨x,hx,fun y hy => ⟨isMinOn_iff.mp m _ hy,?_⟩⟩
  intro e
  by_contra ne
  let v := y-x
  let L (s : ℝ) := x + s • v
  have mem {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : L s ∈ closedBall (0 : V) r := by
    have hc := convex_closedBall (0:V) r hx hy
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    rwa [show L s = (1-s) • x + s • y by unfold L v; module]
  let g (s : ℝ) := F (t,L s)
  have cg : Continuous g := c.comp (show Continuous L by unfold L; fun_prop)
  have sc : StrictConvexOn ℝ (Icc (0:ℝ) 1) g := by
    apply strictConvexOn_of_deriv2_pos' (convex_Icc _ _) cg.continuousOn
    intro s hs
    change 0 < deriv (deriv (fun s => F (t,x+s • v))) s
    rw [hessian_line hf]
    exact h _ (mem hs) v (sub_ne_zero.mpr ne)
  have a := sc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num)
    (by norm_num)
  have e₀ : g 0 = F (t,x) := by simp [g,L]
  have e₁ : g 1 = F (t,y) := by simp [g,L,v]
  simp only [e₀,e₁,smul_eq_mul,mul_zero,mul_one,zero_add] at a
  have m' : F (t,x) ≤ g (1/2) := isMinOn_iff.mp m _ (mem (by constructor <;> norm_num))
  linarith

variable {n : ℕ} {X : Points n} {f g : ℝ → ℝ}

def objective (f g : ℝ → ℝ) (D : ℝ) (X : Points n) (p : ℝ × sectionSpace X) :=
  Energy (dot (adjusted f g D p.1)) (sliceMap X p.2)

lemma objective_reg (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (D : ℝ)
    (cx : Configuration X) : ContDiff ℝ 3 (objective f g D X) := by
  have a : ContDiff ℝ 3 (fun p : ℝ × sectionSpace X => (p.1,sliceMap X p.2)) :=
    contDiff_fst.prodMk ((slice_smooth cx).comp contDiff_snd)
  have e := (joint_energy (n := n) hf hg D).comp a
  simp only [Function.comp_def] at e
  exact e

lemma objective_pos (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) {D : ℝ}
    (cx : Configuration X)
    (hp : ∀ v, normalSlice X v → v ≠ 0 → 0 < secondVar (addLine f D) X v) :
    ∀ᶠ p in 𝓝 (0 : ℝ × sectionSpace X), ∀ v, v ≠ 0 →
      0 < hessian (objective f g D X) p v := by
  apply hessian_open (objective_reg hf hg _ cx)
  intro v ne
  have nv : normalSlice X v.val := v.property
  have reg : ContDiff ℝ 2 (addLine f D) := by
    have hf' : ContDiff ℝ 2 f := hf.of_le (by decide)
    unfold addLine
    fun_prop
  have d := (circle_variation n _ _ _ reg.contDiffOn cx nv.1).2.2
  have e : (fun t : ℝ => objective f g D X (0,t • v)) =
      fun t => Energy (dot (addLine f D)) (sphericalPath X v.val t) := by
    funext t; simp only [objective,adjusted_zero,slice_line]
  rw [e,d.deriv]
  exact hp _ nv (fun h => ne (Subtype.ext h))

end Sphere.Proofs.M584Work
