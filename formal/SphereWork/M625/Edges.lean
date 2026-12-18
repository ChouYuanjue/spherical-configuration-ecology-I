/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/Edges.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. Both parameters vary and both pole signs contribute to the edge slopes.
-/
import SphereWork.M625.Ray

noncomputable section
namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology

abbrev Family := Plane → Plane → V
abbrev Param := Plane × ℝ

def edge (W : Family) (i j : Fin 7) (x : Param) :=
  ⟪ray (W x.1) x.2 i,ray (W x.1) x.2 j⟫

def Reduced (W : Family) : Prop :=
  AnalyticAt ℝ (fun p : Plane × Plane => W p.1 p.2) 0 ∧
  ∀ᶠ q in 𝓝 (0 : Plane), ∃ f P, reducedPent f (W q) P

theorem dot_analytic {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : V → E} {x : V} (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun t => ⟪u t,v t⟫) x := by
  have comp {w : V → E} (hw : AnalyticAt ℝ w x) (i : Fin 3) :
      AnalyticAt ℝ (fun t => w t i) x :=
    (((EuclideanSpace.proj i : E →L[ℝ] ℝ)).analyticAt _).comp hw
  simp only [dotCoordinates]
  exact (((comp hu 0).mul (comp hv 0)).add ((comp hu 1).mul (comp hv 1))).add
    ((comp hu 2).mul (comp hv 2))

variable {W : Family}

theorem Reduced.ray_analytic (h : Reduced W) (i : Fin 7) :
    AnalyticAt ℝ (fun x : Param => ray (W x.1) x.2 i) 0 := by
  have a : AnalyticAt ℝ (fun x : Param => (x.1,x.2 • axis)) 0 :=
    analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const)
  have b := h.1.comp_of_eq a (by simp)
  let u := fun x : Param => criticalMode (x.2 • axis) i + W x.1 (x.2 • axis) i
  have m : AnalyticAt ℝ (fun x : Param => criticalMode (x.2 • axis) i) 0 := by
    simp only [mode_smul,Pi.smul_apply]
    exact analyticAt_snd.smul analyticAt_const
  have au : AnalyticAt ℝ u 0 := m.add (((pointCLM i).analyticAt _).comp b)
  have d : AnalyticAt ℝ (fun x => ‖u x‖^2) 0 := by
    simpa only [real_inner_self_eq_norm_sq] using dot_analytic au au
  have p : AnalyticAt ℝ (fun x => 1+‖u x‖^2) 0 := analyticAt_const.add d
  have n : AnalyticAt ℝ (fun x => 1-‖u x‖^2) 0 := analyticAt_const.sub d
  exact (p.inv (by dsimp; positivity)).smul
    ((n.smul (analyticAt_const (v := bipyramid i))).add
      ((analyticAt_const (v := (2 : ℝ))).smul au))

theorem Reduced.edge_analytic (h : Reduced W) (i j : Fin 7) :
    AnalyticAt ℝ (edge W i j) 0 := dot_analytic (h.ray_analytic i) (h.ray_analytic j)

theorem radial_analytic {g : Param → ℝ} (hg : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (radial g) 0 := by
  let B := ContinuousLinearMap.apply ℝ ℝ ((0,1) : Param)
  have e : radial g =ᶠ[𝓝 0] B ∘ fderiv ℝ g := by
    filter_upwards [hg.eventually_analyticAt] with x hx
    have hd : HasDerivAt (fun r : ℝ => (x.1,r)) (0,1) x.2 := by
      have e : (fun r : ℝ => (x.1,r)) = fun r : ℝ => ((x.1,0) : Param) + r • ((0,1) : Param) := by
        funext r; simp
      rw [e]
      simpa using ((hasDerivAt_id' x.2).smul_const ((0,1) : Param)).const_add ((x.1,0) : Param)
    exact (hx.differentiableAt.hasFDerivAt.comp_hasDerivAt x.2 hd).deriv
  exact ((B.analyticAt _).comp hg.fderiv).congr e.symm

theorem analytic_regular {g : Param → ℝ} (hg : AnalyticAt ℝ g 0) : regular g := by
  filter_upwards [hg.eventually_analyticAt] with x hx
  exact hx.differentiableAt.comp x.2 (differentiableAt_const _ |>.prodMk differentiableAt_id)

theorem edge_north {q : Plane} {f : ℝ → ℝ} {P : Plane → ℝ} (h : reducedPent f (W q) P)
    (j : ℕ) : radial (edge W 0 (pentRingIndex j)) (q,0) = 2*cos (2*θ j-φ) := by
  have e := (HasDerivAt.inner ℝ (ray_deriv h 0) (ray_deriv h (pentRingIndex j))).deriv
  rw [ray_zero h,modePoint] at e
  refine e.trans ?_
  simp [dotCoordinates,bipyramid,criticalMode,xyz,axis,cos_sub]
  ring

theorem edge_south {q : Plane} {f : ℝ → ℝ} {P : Plane → ℝ} (h : reducedPent f (W q) P)
    (j : ℕ) : radial (edge W 1 (pentRingIndex j)) (q,0) = 2*cos (2*θ j-φ+π) := by
  have e := (HasDerivAt.inner ℝ (ray_deriv h 1) (ray_deriv h (pentRingIndex j))).deriv
  rw [ray_zero h,modePoint] at e
  refine e.trans ?_
  rw [cos_add_pi]
  simp [dotCoordinates,bipyramid,criticalMode,xyz,axis,cos_sub]
  ring

theorem edge_ring {q : Plane} {f : ℝ → ℝ} {P : Plane → ℝ} (h : reducedPent f (W q) P)
    (i j : ℕ) : radial (edge W (pentRingIndex i) (pentRingIndex j)) (q,0) = 0 := by
  have e := (HasDerivAt.inner ℝ (ray_deriv h (pentRingIndex i))
    (ray_deriv h (pentRingIndex j))).deriv
  rw [ray_zero h,modePoint,modePoint,ringPoint,ringPoint] at e
  refine e.trans ?_
  simp [dotCoordinates,xyz]

end Sphere.Proofs.M625
