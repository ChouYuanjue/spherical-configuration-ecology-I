import SphereWork.M504.Radial
import SphereWork.M504.SphereExp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Metric Set Filter NormedSpace
open scoped Topology RealInnerProductSpace

namespace Sphere.Proofs.M504Work
open Sphere.Tasks
variable {n : ℕ}

/-! The ambient chart adds positive radial scale factors so its derivative
is square. Unit tuples near the base have radial parameters exactly zero. -/
def ambientChart (X : Points n) (p : ChartDomain X) : Points n :=
  fun i => (1+p.2 i) • exp p.1.1.val (normalMap X p.1.2 i)

theorem ambient_zero (X : Points n) : ambientChart X 0 = X := by
  funext i
  change (1+(0 : Vec n) i) • exp (0 : E →L[ℝ] E) (normalMap X 0 i) = X i
  rw [normal_zero,exp_zero]
  simp

private theorem chart_subtype_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) : ContDiff ℝ ⊤ (fun a : S => a.val) :=
  S.subtypeL.contDiff

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
theorem ambient_smooth {X : Points n} (hX : UnitPoints X) :
    ContDiff ℝ ⊤ (ambientChart X) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  apply contDiffAt_pi.mpr
  intro i
  have hpA : ContDiff ℝ ⊤ (fun p : ChartDomain X => p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hA : ContDiff ℝ ⊤ (fun p : ChartDomain X => p.1.1.val) :=
    (chart_subtype_smooth (V:=E →L[ℝ] E) skewSpace).comp hpA
  have hv : ContDiff ℝ ⊤ (fun p : ChartDomain X => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hr : ContDiff ℝ ⊤ (fun p : ChartDomain X => p.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_snd
  have hp : ContDiffAt ℝ ⊤ (fun p : ChartDomain X => normalMap X p.1.2 i) p :=
    (contDiffAt_pi.mp ((normal_smooth hX).comp hv).contDiffAt) i
  have he : ContDiffAt ℝ ⊤ (fun p : ChartDomain X => exp p.1.1.val) p :=
    (exp_analytic (𝕂 := ℝ) _).contDiffAt.comp p hA.contDiffAt
  exact (contDiffAt_const.add hr.contDiffAt).smul (he.clm_apply hp)

private lemma exp_smul_zero (A : E →L[ℝ] E) : exp ((0:ℝ) • A) = 1 :=
  (congrArg (fun C : E →L[ℝ] E => exp C) (zero_smul ℝ A)).trans exp_zero

private lemma exp_line_deriv (A : E →L[ℝ] E) :
    HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
  have hd := hasDerivAt_exp_smul_const A (0:ℝ)
  rw [exp_smul_zero A,one_mul] at hd
  exact hd

private lemma radial_line_deriv (r : ℝ) :
    HasDerivAt (fun t : ℝ => 1+t*r) r 0 := by
  simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const r).const_add 1

private theorem ambientScalarLine {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : V) : HasDerivAt (fun t : ℝ => t • p) p 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const p

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem ambient_fderiv {X : Points n} (hX : UnitPoints X) (hR : FullRank X) :
    HasFDerivAt (ambientChart X) (chartLinear hX hR : ChartDomain X →L[ℝ] Points n) 0 := by
  have hd := ((ambient_smooth hX).contDiffAt (x:=(0 : ChartDomain X))).differentiableAt
    (show (⊤ : WithTop ℕ∞) ≠ 0 by simp)
  have hEq : fderiv ℝ (ambientChart X) 0 =
      (chartLinear hX hR : ChartDomain X →L[ℝ] Points n) := by
    apply ContinuousLinearMap.ext
    intro p
    funext i
    have hl : HasDerivAt (fun t : ℝ => t • p) p 0 := ambientScalarLine p
    have h1 := hasDerivAt_pi.mp (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)) i
    have h2 := (exp_line_deriv p.1.1.val).clm_apply (normal_line_deriv hX p.1.2 i)
    rw [zero_smul ℝ p.1.1.val,zero_smul ℝ p.1.2,exp_zero,normal_zero] at h2
    have h3 := (radial_line_deriv (p.2 i)).smul h2
    rw [zero_mul,add_zero] at h3
    apply h1.unique
    have hcoeff : ((chartLinear hX hR : ChartDomain X →L[ℝ] Points n) p) i =
        p.1.1.val (X i) + p.1.2.val i + p.2 i • X i := chartLinear_val hX hR p i
    rw [hcoeff]
    have hfn (t : ℝ) : (ambientChart X ∘ (fun t : ℝ => t • p)) t i =
        (1+t*p.2 i) • (exp (t • p.1.1.val)) (normalMap X (t • p.1.2) i) := rfl
    simp_rw [hfn]
    have hv0 : normalMap X ((0:ℝ) • p.1.2) i = X i := by
      rw [zero_smul ℝ p.1.2,normal_zero]
    have hev : (fun t : ℝ => (1+t*p.2 i) •
        (exp (t • p.1.1.val)) (normalMap X (t • p.1.2) i)) =ᶠ[𝓝 0]
        ((fun t : ℝ => 1+t*p.2 i) •
          fun t => (exp (t • p.1.1.val)) (normalMap X (t • p.1.2) i)) :=
      Eventually.of_forall fun _ => rfl
    have hh := h3.congr_of_eventuallyEq hev
    simpa only [exp_smul_zero p.1.1.val,hv0,one_apply_eq_self,one_smul] using hh
  exact hEq ▸ hd.hasFDerivAt

def normalChartHome {X : Points n} (hX : UnitPoints X) (hR : FullRank X) :
    OpenPartialHomeomorph (ChartDomain X) (Points n) :=
  let hs : ContDiffAt ℝ 3 (ambientChart X) 0 := (ambient_smooth hX).contDiffAt.of_le le_top
  hs.toOpenPartialHomeomorph (ambientChart X) (ambient_fderiv hX hR) (by norm_num)

theorem source_zero {X : Points n} (hX : UnitPoints X) (hR : FullRank X) :
    (0 : ChartDomain X) ∈ (normalChartHome hX hR).source := by
  have hs : ContDiffAt ℝ 3 (ambientChart X) 0 := (ambient_smooth hX).contDiffAt.of_le le_top
  exact hs.mem_toOpenPartialHomeomorph_source (ambient_fderiv hX hR) (by norm_num)

theorem target_base {X : Points n} (hX : UnitPoints X) (hR : FullRank X) :
    X ∈ (normalChartHome hX hR).target := by
  have hm := (normalChartHome hX hR).map_source (source_zero hX hR)
  change ambientChart X 0 ∈ (normalChartHome hX hR).target at hm
  simpa only [ambient_zero] using hm

theorem chart_inv_base {X : Points n} (hX : UnitPoints X) (hR : FullRank X) :
    (normalChartHome hX hR).symm X = 0 := by
  calc
    _ = (normalChartHome hX hR).symm (ambientChart X 0) :=
      congrArg (normalChartHome hX hR).symm (ambient_zero X).symm
    _ = 0 := (normalChartHome hX hR).left_inv (source_zero hX hR)

theorem chart_inv_smooth {X : Points n} (hX : UnitPoints X) (hR : FullRank X) :
    ContDiffAt ℝ 3 (normalChartHome hX hR).symm X := by
  have hs : ContDiffAt ℝ 3 (ambientChart X) 0 := (ambient_smooth hX).contDiffAt.of_le le_top
  have h := hs.to_localInverse (ambient_fderiv hX hR) (by norm_num)
  change ContDiffAt ℝ 3 (normalChartHome hX hR).symm (ambientChart X 0) at h
  simpa only [ambient_zero] using h

theorem ambient_shape {X : Points n} {p : ChartDomain X} (hr : p.2 = 0) :
    shape (ambientChart X p) = shape (normalMap X p.1.2) := by
  refine (shape_eq_iff _ _).mpr ⟨expIsometry p.1.1,Equiv.refl _,fun i => ?_⟩
  simp only [ambientChart,hr,Pi.zero_apply,add_zero,one_smul,expIsometry_apply,Equiv.refl_apply]

theorem radial_vanishes {X : Points n} (hX : UnitPoints X) {p : ChartDomain X}
    (hp : ‖p‖ < 1) (hu : UnitPoints (ambientChart X p)) : p.2 = 0 := by
  funext i
  have hi : |p.2 i| < 1 := by
    have hle : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
    have hn : ‖p.2 i‖ ≤ ‖p.2‖ := norm_le_pi_norm p.2 i
    simpa only [Real.norm_eq_abs] using (hn.trans hle).trans_lt hp
  have hp' := hu i
  rw [ambientChart,norm_smul,exp_skew_norm,unit_normalMap hX p.1.2 i,mul_one,Real.norm_eq_abs] at hp'
  have hl : 0 < 1+p.2 i := by linarith [(abs_lt.mp hi).1]
  rw [abs_of_pos hl] at hp'
  change p.2 i = 0
  linarith

private lemma chart_norm_lt {V : Type} [NormedAddCommGroup V] {p : V} {r : ℝ}
    (h : p ∈ ball (0 : V) r) : ‖p‖ < r := by
  simpa only [mem_ball,dist_zero_right] using h

/-- Every sufficiently close unit configuration has a normal representative
with arbitrarily small normal coordinate. The full chart controls all nearby
unit tuples, irrespective of their stabilizer. -/
theorem near_normal_shape {X : Points n} (hX : UnitPoints X) (hR : FullRank X)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ Y in 𝓝 X, UnitPoints Y →
      ∃ v : normalSpace X, ‖v‖ < ρ ∧ shape Y = shape (normalMap X v) := by
  let e := normalChartHome hX hR
  have ht := e.open_target.mem_nhds (target_base hX hR)
  have hc := (chart_inv_smooth hX hR).continuousAt
  have ev : ∀ᶠ Y : Points n in 𝓝 X, e.symm Y ∈ ball (0 : ChartDomain X) (min ρ 1) :=
    hc (by rw [chart_inv_base]; exact ball_mem_nhds _ (lt_min hρ zero_lt_one))
  filter_upwards [ht,ev] with Y hy hpy hunit
  let p := e.symm Y
  have hp : ‖p‖ < min ρ 1 := chart_norm_lt (V:=ChartDomain X) (p:=p) hpy
  have hpY : ambientChart X p = Y := e.right_inv hy
  have hn : ‖p.1.2‖ ≤ ‖p‖ := (le_max_right _ _).trans (le_max_left _ _)
  have hz := radial_vanishes hX (hp.trans_le (min_le_right _ _)) (hpY.symm ▸ hunit)
  refine ⟨p.1.2,hn.trans_lt (hp.trans_le (min_le_left _ _)),?_⟩
  rw [← hpY]
  exact ambient_shape hz

end Sphere.Proofs.M504Work
