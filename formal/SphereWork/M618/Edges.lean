import SphereWork.M618.Ray

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology

abbrev Family := ℝ → ℝ × ℝ → Points 7
abbrev Param := ℝ × ℝ

def edge (W : Family) (i j : Fin 7) (x : Param) :=
  ⟪ray (W x.1) x.2 i,ray (W x.1) x.2 j⟫

def Reduced (W : Family) : Prop :=
  AnalyticAt ℝ (fun p : ℝ × Param => W p.1 p.2) 0 ∧
  ∀ᶠ q in 𝓝 (0 : ℝ), ∃ P, reducedPent (halfBranch q) (W q) P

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
  have a : AnalyticAt ℝ (fun x : Param => (x.1,((0,x.2) : Param))) 0 :=
    analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  have b := h.1.comp_of_eq a rfl
  let u := fun x : Param => criticalMode (0,x.2) i + W x.1 (0,x.2) i
  have e : (fun x : Param => criticalMode (0,x.2) i) =
      fun x => x.2 • criticalMode (0,1) i := by
    funext x; unfold criticalMode; split
    · simp
    · apply PiLp.ext; intro j; fin_cases j <;> simp [xyz]
  have m : AnalyticAt ℝ (fun x : Param => criticalMode (0,x.2) i) 0 := by
    rw [e]; exact analyticAt_snd.smul analyticAt_const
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

theorem edge_spoke {q : ℝ} {P : Param → ℝ} (h : reducedPent (halfBranch q) (W q) P)
    (j : ℕ) : radial (edge W 0 (pentRingIndex j)) (q,0) = 2*sin (2*θ j) := by
  have e := (HasDerivAt.inner ℝ (ray_deriv h 0 (by decide))
    (ray_deriv h (pentRingIndex j) (ringIndex_ne_one j))).deriv
  rw [ray_zero h,modePoint] at e
  refine e.trans ?_
  simp [dotCoordinates,bipyramid,criticalMode,xyz]

theorem edge_ring {q : ℝ} {P : Param → ℝ} (h : reducedPent (halfBranch q) (W q) P)
    (i j : ℕ) : radial (edge W (pentRingIndex i) (pentRingIndex j)) (q,0) = 0 := by
  have e := (HasDerivAt.inner ℝ (ray_deriv h (pentRingIndex i) (ringIndex_ne_one i))
    (ray_deriv h (pentRingIndex j) (ringIndex_ne_one j))).deriv
  rw [ray_zero h,modePoint,modePoint,ringPoint,ringPoint] at e
  refine e.trans ?_
  simp [dotCoordinates,xyz]

theorem edge_second (h : Reduced W) (h15 : M615) (i : Fin 5) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    radial (radial (edge W (pentRingIndex i.val) (pentRingIndex (i.val+k)))) 0 =
    2*ringSecond i.val k (π/2) := by
  obtain ⟨P,hp⟩ := h.2.self_of_nhds
  rw [show halfBranch 0 = invOne from by ext t; simp [halfBranch]] at hp
  have e := h15.2.2 _ _ hp i k hk (π/2)
  simp only [cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,iteratedDeriv_succ,
    iteratedDeriv_zero] at e
  exact e

end Sphere.Proofs.M618Work
