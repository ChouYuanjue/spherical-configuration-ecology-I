import SphereWork.M618.Edges
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Analytic.Uniqueness

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter Set
open scoped Topology

variable {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem local_inj {g : V → Z} (hg : AnalyticAt ℝ g 0)
    (h : ∀ v, fderiv ℝ g 0 v = 0 → v = 0) :
    ∃ s ∈ 𝓝 (0:V), InjOn g s := by
  let L := fderiv ℝ g 0
  have hinj : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.mpr h
  obtain ⟨B,hB⟩ := L.toLinearMap.exists_leftInverse_of_injective hinj
  let A := B.toContinuousLinearMap
  have e : A.comp L = (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) := by
    apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun hB x
  have hd : HasStrictFDerivAt g L 0 :=
    (hg.contDiffAt (n := 1)).hasStrictFDerivAt hg.differentiableAt.hasFDerivAt one_ne_zero
  have hd' := (A.hasStrictFDerivAt (x := g 0)).comp 0 hd
  rw [e] at hd'
  let I := hd'.toOpenPartialHomeomorph (A ∘ g)
  exact ⟨I.source,I.open_source.mem_nhds hd'.mem_toOpenPartialHomeomorph_source,
    fun x hx y hy he => I.injOn hx hy (congrArg A he)⟩

/-- The radii in the individual fibres need not have a uniform lower bound.
Extend the analytic identity through a single ball in the joint domain. -/
theorem uniform_germ {g : Param → Z} (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ q in 𝓝 (0:ℝ), ∀ᶠ r in 𝓝 (0:ℝ), g (q,r) = 0) :
    ∀ᶠ p in 𝓝 (0:Param), g p = 0 := by
  obtain ⟨ε,hε,ha⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
  have hf : ∀ᶠ p in 𝓝 (0:Param), ∀ᶠ r in 𝓝 (0:ℝ), g (p.1,r) = 0 :=
    (continuous_fst.tendsto (0:Param)).eventually he
  filter_upwards [hf,Metric.ball_mem_nhds (0:Param) hε] with p hp hm
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hm
  have h : AnalyticOnNhd ℝ (fun r => g (p.1,r)) (Metric.ball (0:ℝ) ε) := by
    intro r h
    have a : AnalyticAt ℝ g (p.1,r) :=
      ha (by rw [dist_zero_right,Prod.norm_def,max_lt_iff]
             exact ⟨hm.1,by simpa [Metric.mem_ball] using h⟩)
    exact a.comp (analyticAt_const.prod analyticAt_id)
  exact h.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (convex_ball (0:ℝ) ε).isPreconnected (Metric.mem_ball_self hε) hp
    (show p.2 ∈ Metric.ball (0:ℝ) ε by simpa [Metric.mem_ball] using hm.2)

def grad (f : Param × V → ℝ) (p : Param × V) : V →L[ℝ] ℝ :=
  fderiv ℝ (fun v => f (p.1,v)) p.2

omit [FiniteDimensional ℝ V] in
lemma grad_analytic {f : Param × V → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (grad f) 0 := by
  let I := ContinuousLinearMap.inr ℝ Param V
  let B := (ContinuousLinearMap.compL ℝ V (Param × V) ℝ).flip I
  have he : grad f =ᶠ[𝓝 0] B ∘ fderiv ℝ f := by
    filter_upwards [hf.eventually_analyticAt] with p hp
    have a : HasFDerivAt (fun v : V => (p.1,v)) I p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _)
    exact (hp.differentiableAt.hasFDerivAt.comp p.2 a).fderiv
  exact ((B.analyticAt _).comp hf.fderiv).congr he.symm

omit [FiniteDimensional ℝ V] in
lemma grad_line {f : Param × V → ℝ} (hf : AnalyticAt ℝ f 0) (v : V) :
    deriv (deriv (fun t : ℝ => f (0,t • v))) 0 =
      fderiv ℝ (grad f) 0 (0,v) v := by
  let u : ℝ → Param × V := fun t => (0,t • v)
  have h0 : u 0 = 0 := by simp [u]
  have hd (t : ℝ) : HasDerivAt u (0,v) t := by
    have e : u = fun r : ℝ => r • ((0,v) : Param × V) := by funext r; simp [u]
    rw [e]; simpa using (hasDerivAt_id' t).smul_const ((0,v) : Param × V)
  have ht : Tendsto u (𝓝 0) (𝓝 0) := h0 ▸ (hd 0).continuousAt.tendsto
  let A := ContinuousLinearMap.apply ℝ ℝ v
  have e : deriv (fun t : ℝ => f (0,t • v)) =ᶠ[𝓝 0] (A ∘ grad f) ∘ u := by
    filter_upwards [ht.eventually hf.eventually_analyticAt] with t h
    have a : DifferentiableAt ℝ (fun x : V => f (0,x)) (t • v) :=
      (show DifferentiableAt ℝ f (0,t • v) from h.differentiableAt).comp (t • v)
        (show DifferentiableAt ℝ (fun x : V => ((0:Param),x)) (t • v) by fun_prop)
    have hv : HasDerivAt (fun r : ℝ => r • v) v t := by
      simpa using (hasDerivAt_id' t).smul_const v
    exact (a.hasFDerivAt.comp_hasDerivAt t hv).deriv
  rw [e.deriv_eq]
  have d : HasFDerivAt (A ∘ grad f) (A.comp (fderiv ℝ (grad f) 0)) (u 0) := by
    rw [h0]
    exact A.hasFDerivAt.comp _ (grad_analytic hf).differentiableAt.hasFDerivAt
  exact (d.comp_hasDerivAt 0 (hd 0)).deriv

theorem grad_unique {f : Param × V → ℝ} (hf : AnalyticAt ℝ f 0)
    (hpos : ∀ v : V, v ≠ 0 → 0 < deriv (deriv (fun t : ℝ => f (0,t • v))) 0) :
    ∃ s ∈ 𝓝 (0 : Param × V), InjOn (fun x => (x.1,grad f x)) s := by
  apply local_inj (analyticAt_fst.prod (grad_analytic hf))
  rintro ⟨p,v⟩ h
  have a := (ContinuousLinearMap.fst ℝ Param V).hasFDerivAt (x := (0:Param × V))
  have b := (grad_analytic hf).differentiableAt.hasFDerivAt
  erw [(a.prodMk b).fderiv] at h
  have hp : p = 0 := congrArg Prod.fst h
  subst p
  by_cases hv : v = 0
  · subst v; rfl
  · have he : fderiv ℝ (grad f) 0 (0,v) = 0 := congrArg Prod.snd h
    have hh := hpos v hv
    rw [grad_line hf,he] at hh
    exact (lt_irrefl _ hh).elim

end Sphere.Proofs.M618Work
