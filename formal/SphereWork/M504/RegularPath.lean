import SphereWork.M504.LocalMinBridge
import SphereWork.M504.BranchHessian

noncomputable section
open NormedSpace Filter Metric Set
open scoped Topology RealInnerProductSpace

namespace Sphere.Proofs.M504Work
open Sphere.Tasks
variable {n k m : ℕ}

theorem geodesic_smooth (X v : Points n) :
    ContDiff ℝ ⊤ (geodesic X v) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  apply contDiffAt_pi.mpr
  intro i
  have hL : ContDiff ℝ ⊤ (fun t : ℝ => t • rotateGenerator (X i) (v i)) :=
    contDiff_id.smul contDiff_const
  exact ((exp_analytic (𝕂 := ℝ) _).contDiffAt.comp t hL.contDiffAt).clm_apply
    contDiffAt_const

private theorem point_on_chart {X : Points n} (v : normalSpace X) :
    ambientChart X ((0,v),0) = normalMap X v := by
  funext i
  change (1+(0:Vec n) i) • (exp (0:E →L[ℝ] E)) (normalMap X v i) = normalMap X v i
  rw [exp_zero]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem rotation_line_deriv {X : Points n} (v : normalSpace X) (A : skewSpace) :
    HasDerivAt (fun t : ℝ => ambientChart X ((t • A,v),0))
      (evalSkew (normalMap X v) A) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have d := (hasDerivAt_exp_smul_const A.val (0:ℝ)).clm_apply
    (hasDerivAt_const (0:ℝ) (normalMap X v i))
  rw [zero_smul ℝ A.val,exp_zero,one_mul,map_zero,add_zero] at d
  simpa only [ambientChart,add_zero,Pi.zero_apply,one_smul,evalSkew] using! d

/- At a normal stationary point, the second derivative along a smooth path
only depends on its first-order velocity, with no acceleration contribution. -/
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
theorem second_critical_path {X : Points n} (hX : UnitPoints X) (a w : Fin k → ℝ)
    (z : Vec m) {u : ℝ → normalSpace X} (hu : ContDiffAt ℝ 2 u 0)
    (hG : normalGrad a w (z,u 0) = 0) :
    HasDerivAt (deriv (fun t => reduced a w (z,u t)))
      (normalHess a w (z,u 0) (deriv u 0) (deriv u 0)) 0 := by
  have ev : deriv (fun t => reduced a w (z,u t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => normalGrad a w (z,u t) (deriv u t)) := by
    filter_upwards [hu.eventually (by norm_num)] with t ht
    exact ((normalGrad_partial hX a w z (u t)).comp_hasDerivAt t
      (ht.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hvel : HasDerivAt (deriv u) (deriv (deriv u) 0) 0 :=
    ((hu.derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd : HasDerivAt (fun t : ℝ => (z,u t)) ((0:Vec m),deriv u 0) 0 :=
    (hasDerivAt_const (0:ℝ) z).prodMk (hu.differentiableAt (by norm_num)).hasDerivAt
  have hG' := ((normalGrad_smooth (m:=m) hX a w).differentiable
    (by norm_num) (z,u 0)).hasFDerivAt
  have hg := hG'.comp_hasDerivAt 0 hd
  have h := (hg.clm_apply hvel).congr_of_eventuallyEq ev
  simpa only [Function.comp_def,normalHess,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply,hG,ContinuousLinearMap.zero_apply,add_zero] using h


private theorem freeze_second {B D R F : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (B × D) × R → F} {β : ℝ → B} {u : ℝ → D} {q : D} {v : F}
    (hf : DifferentiableAt ℝ f ((0,q),0))
    (hb : β 0 = 0) (hu : u 0 = q) (hβ : DifferentiableAt ℝ β 0)
    (hd : DifferentiableAt ℝ u 0) (hz : deriv u 0 = 0)
    (hv : HasDerivAt (fun t => f ((β t,u t),0)) v 0) :
    HasDerivAt (fun t : ℝ => f ((t • deriv β 0,q),0)) v 0 := by
  let A := deriv β 0
  have hw : HasDerivAt (fun t => ((β t,u t),(0:R))) ((A,0),0) (0:ℝ) := by
    have hh := hd.hasDerivAt
    rw [hz] at hh
    exact (hβ.hasDerivAt.prodMk hh).prodMk (hasDerivAt_const (0:ℝ) (0:R))
  have hv' := (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hw (by simp [hb,hu])).unique hv
  have ha : HasDerivAt (fun t : ℝ => t • A) A 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const A
  have hw' := (ha.prodMk (hasDerivAt_const (0:ℝ) q)).prodMk (hasDerivAt_const (0:ℝ) (0:R))
  rw [← hv']
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hw' (by simp)

/- The positive normal Hessian implies precisely the required strict
inequality in every nonrotational tangent direction at the branch point. -/
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 2300000 in
theorem branch_nondegenerate {X : Points n} (hX : UnitPoints X) (hR : FullRank X)
    (a w : Fin k → ℝ) (z : Vec m) (q : normalSpace X)
    (hSrc : (((0:skewSpace),q),(0:Vec n)) ∈ (normalChartHome hX hR).source)
    (hNear : ‖(((0:skewSpace),q),(0:Vec n))‖ < 1)
    (hInv : ContDiffAt ℝ 3 (normalChartHome hX hR).symm (normalMap X q))
    (hG : normalGrad a w (z,q) = 0)
    (hPos : ∀ v : normalSpace X, v ≠ 0 → 0 < normalHess a w (z,q) v v) :
    Nondegenerate (shiftedKernel a w z) (normalMap X q) := by
  intro v hV hnR
  let Y := normalMap X q
  let e := normalChartHome hX hR
  let q₀ : ChartDomain X := ((0,q),0)
  let γ := geodesic Y v
  let α (t : ℝ) := e.symm (γ t)
  let u (t : ℝ) := (α t).1.2
  have hY : UnitPoints Y := unit_normalMap hX q
  have hq : ambientChart X q₀ = Y := point_on_chart q
  have hγ0 : γ 0 = Y := geodesic_zero Y v
  have hα0 : α 0 = q₀ := by
    unfold α
    rw [hγ0,← hq]
    change e.symm (e q₀) = q₀
    exact e.left_inv (show q₀ ∈ e.source from hSrc)
  have hu0 : u 0 = q := congrArg (fun b : ChartDomain X => b.1.2) hα0
  have hγ : ContDiffAt ℝ 2 γ 0 := (geodesic_smooth Y v).contDiffAt.of_le le_top
  have hInv' : ContDiffAt ℝ 2 e.symm (γ 0) := by
    rw [hγ0]
    exact hInv.of_le (by norm_num)
  have hα : ContDiffAt ℝ 2 α 0 := hInv'.comp 0 hγ
  have hu : ContDiffAt ℝ 2 u 0 :=
    contDiff_snd.contDiffAt.comp 0 (contDiff_fst.contDiffAt.comp 0 hα)
  have ht : e.target ∈ 𝓝 Y := by
    apply e.open_target.mem_nhds
    rw [← hq]
    exact e.map_source hSrc
  have hT : Tendsto γ (𝓝 0) (𝓝 Y) := by
    have h := hγ.continuousAt
    change Tendsto γ (𝓝 0) (𝓝 (γ 0)) at h
    rwa [hγ0] at h
  have he : (fun t : ℝ => ambientChart X (α t)) =ᶠ[𝓝 0] γ := by
    filter_upwards [hT ht] with t ht'
    change e (e.symm (γ t)) = γ t
    exact e.right_inv ht'
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), (α t).2 = 0 := by
    have hαn : ‖α 0‖ < 1 := by rw [hα0]; exact hNear
    have ev : ∀ᶠ t in 𝓝 (0:ℝ), ‖α t‖ < 1 :=
      hα.continuousAt.norm.eventually (gt_mem_nhds hαn)
    filter_upwards [ev,he] with t hnorm ht'
    have hunit : UnitPoints (ambientChart X (α t)) := by
      rw [ht']; exact geodesic_unit hY t
    exact radial_vanishes (p:=α t) hX hnorm hunit
  let β (t : ℝ) := (α t).1.1
  have hb : ContDiffAt ℝ 2 β 0 :=
    contDiff_fst.contDiffAt.comp 0 (contDiff_fst.contDiffAt.comp 0 hα)
  have hb0 : β 0 = 0 := congrArg (fun b : ChartDomain X => b.1.1) hα0
  have hγv : HasDerivAt (fun t => ambientChart X ((β t,u t),0)) v 0 := by
    apply (geodesic_vel hY hV).congr_of_eventuallyEq
    filter_upwards [he,hr] with t hte htr
    change ambientChart X ((β t,u t),0) = γ t
    rw [← hte,← htr]
  have hvN : deriv u 0 ≠ 0 := by
    intro hbad
    let A := deriv β 0
    have hdif : DifferentiableAt ℝ (ambientChart X) ((0,q),0) :=
      (ambient_smooth hX).differentiable (by simp) q₀
    have hall : HasDerivAt (fun t : ℝ => ambientChart X ((t • A,q),0)) v 0 :=
      freeze_second (B:=skewSpace) (D:=normalSpace X) (R:=Vec n) (F:=Points n)
        hdif hb0 hu0 (hb.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num))
        hbad hγv
    exact hnR (evalSkew_image.mp ⟨A,(rotation_line_deriv q A).unique hall⟩)
  have hG0 : normalGrad a w (z,u 0) = 0 := by rw [hu0]; exact hG
  have hSeq : (fun t => reduced a w (z,u t)) =ᶠ[𝓝 (0:ℝ)]
      fun t => Energy (dot (shiftedKernel a w z)) (γ t) := by
    filter_upwards [hr,he] with t ht' ht
    have hshape : shape (normalMap X (u t)) = shape (γ t) := by
      rw [← ht]
      exact (ambient_shape ht').symm
    rw [reduced,← objective_kernel,objective_shape a w z hshape]
  have hs := (second_critical_path hX a w z hu hG0).congr_of_eventuallyEq hSeq.deriv.symm
  have hv2 := geo_secondVar ((shiftedKernel_smooth a w z).of_le le_top) hY hV
  have hIso := hs.unique hv2
  rw [← hIso,hu0]
  exact hPos _ hvN

end Sphere.Proofs.M504Work
