import SphereWork.M506.Family
import SphereWork.M506.Rank

noncomputable section
namespace Sphere.Proofs.M506Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n m r : ℕ} {X : Points n} {f : ℝ → ℝ}

theorem graph (m : ℕ) (h125 : M125) (hf : ContDiff ℝ 3 f)
    (hx : Minimum (dot f) X) (hn : Nondegenerate f X) :
    ∃ p : Vec m → sectionSpace X, p 0 = 0 ∧ ContDiffAt ℝ 2 p 0 ∧
      (∀ᶠ w in 𝓝 0, grad (family f X m) (w,p w) = 0) ∧
      ∀ᶠ z : Vec m × sectionSpace X in 𝓝 0,
        grad (family f X m) z = 0 → z.2 = p z.1 := by
  apply stationary_graph (family_smooth hf hx.1)
  · exact critical 0 0 (slice_config hx.1) (by rw [nodes_zero,slice_zero]; exact hx)
  intro v hv
  have h : normalSlice X v.val := v.property
  have hr : ¬ Rotational X v.val :=
    fun e => hv (Subtype.ext (eq_zero_of_normal_rotational h e))
  have d := (h125 _ _ _ _ (hf.of_le (by decide)).contDiffOn hx.1 h.1).2.2
  have e : (fun t : ℝ => family f X m (0,t • v)) =
      fun t => Energy (dot f) (sphericalPath X v.val t) := by
    funext t
    simp only [family,nodes_zero,slice_line]
  rw [e,d.deriv]
  exact hn _ h.1 hr

lemma normal_gradient (h125 : M125) (hf : ContDiff ℝ 3 f) (hc : Configuration X)
    (w : Vec m) (v : sectionSpace X) :
    grad (family f X m) (w,0) v =
      firstVar f X v.val + ∑ j, w j * probes m X v.val j := by
  have h : normalSlice X v.val := v.property
  have d := (h125 _ f _ _ (hf.of_le (by decide)).contDiffOn hc h.1).2.1
  let g j := expPot ((j : Fin m).val+1 : ℝ)
  have dg (j : Fin m) : ContDiffOn ℝ 2 (g j) (Iio 1) := by
    apply ContDiff.contDiffOn
    unfold g expPot
    fun_prop
  have de (j : Fin m) : HasDerivAt
      (fun t => w j * Energy (dot (g j)) (sphericalPath X v.val t))
      (w j * probes m X v.val j) (0:ℝ) :=
    ((h125 _ (g j) _ _ (dg j) hc h.1).2.1).const_mul _
  have l : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have a : DifferentiableAt ℝ (fun u => family f X m (w,u)) 0 :=
    ((family_smooth (m := m) hf hc).differentiable (by decide) _).comp 0
      ((differentiableAt_const w).prodMk differentiableAt_id)
  have da := a.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp)
  have db := d.fun_add (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => de j))
  apply da.unique
  simpa only [Function.comp_def,family,slice_line,expand_energy,g] using db

lemma kernel_test (h125 : M125) (hf : ContDiff ℝ 3 f) (hc : Configuration X)
    {p : Vec m → sectionSpace X} (hp : p 0 = 0) (hs : ContDiffAt ℝ 2 p 0)
    (he : ∀ᶠ w in 𝓝 0, grad (family f X m) (w,p w) = 0)
    (b : Vec m) (hb : fderiv ℝ p 0 b = 0) (v : sectionSpace X) :
    ∑ j, b j * probes m X v.val j = 0 := by
  let F := grad (family f X m)
  have hd : DifferentiableAt ℝ F 0 :=
    (grad_smooth (family_smooth hf hc)).differentiable (by decide) 0
  have h := (hasFDerivAt_id (𝕜 := ℝ) (0:Vec m)).prodMk
    (hs.differentiableAt (by decide)).hasFDerivAt
  have hd' : HasFDerivAt F (fderiv ℝ F 0) (id (0:Vec m),p 0) := by
    rw [hp]; exact hd.hasFDerivAt
  have hg := hd'.comp 0 h
  have hz : (fun w => F (w,p w)) =ᶠ[𝓝 0] (fun _ => 0) := he
  have h0 : fderiv ℝ F 0 (b,0) = 0 := by
    have t := hg.fderiv.symm.trans (hz.fderiv_eq (𝕜 := ℝ))
    have e := DFunLike.congr_fun t b
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply,hb,fderiv_const_apply,zero_apply] using e
  let A := ContinuousLinearMap.apply ℝ ℝ v
  have hl : HasDerivAt (fun t : ℝ => t • ((b,0) : Vec m × sectionSpace X)) (b,0) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const ((b,0) : Vec m × sectionSpace X)
  have d := (A.hasFDerivAt.comp 0 hd.hasFDerivAt).comp_hasDerivAt_of_eq 0 hl (by simp)
  have e : HasDerivAt (fun t : ℝ => firstVar f X v.val +
      t * (∑ j, b j * probes m X v.val j)) 0 0 := by
    rw [ContinuousLinearMap.comp_apply,h0,map_zero] at d
    have eq (t : ℝ) : A (F (t • ((b,0) : Vec m × sectionSpace X))) =
        firstVar f X v.val + t * (∑ j, b j * probes m X v.val j) := by
      change grad (family f X m) (t • b,t • (0:sectionSpace X)) v = _
      rw [smul_zero,normal_gradient h125 hf hc,Finset.mul_sum]
      simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    simpa only [Function.comp_def,eq] using d
  simpa only [one_mul] using
    ((((hasDerivAt_id' (0:ℝ)).mul_const (∑ j, b j * probes m X v.val j)).const_add
      (firstVar f X v.val)).unique e)

end Sphere.Proofs.M506Work
