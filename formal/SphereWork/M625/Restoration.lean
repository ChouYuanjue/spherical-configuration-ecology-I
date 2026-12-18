import SphereWork.M625.Frame
import SphereWork.M625.SlicePositive
import SphereWork.M625.Symmetry

/-! # Local coverage and restoration of all tangent directions -/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


theorem augment_surjective : Function.Surjective (fderiv ℝ augment 0) := by
  intro v
  obtain ⟨d,A,m,h⟩ := ambient_decompose v
  refine ⟨(d,A,m),funext fun i => ?_⟩
  change fderiv ℝ augment (center 0) (d,A,m) i = v i
  rw [augment_derivative,h i]
  simp only [velocity,chart_zero,chart_linearization,Pi.add_apply,Pi.smul_apply]
  exact add_comm _ _

def Covered (δ : ℝ) (X : V) : Prop :=
  ∃ x : Slice, ‖x‖ < δ ∧ shape X = shape (chart x)

theorem cover {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y in 𝓝 bipyramid, Configuration Y → Covered δ Y := by
  have ha := augment_analytic 0
  have hd := (ha.contDiffAt (n := 1)).hasStrictFDerivAt
    ha.differentiableAt.hasFDerivAt one_ne_zero
  have hs : (fderiv ℝ augment 0).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr augment_surjective
  have hm := hd.map_nhds_eq_of_surj hs
  rw [augment_zero] at hm
  have hpos (i : I) : ∀ᶠ y in 𝓝 (0:Frame), 0 < 1+y.2.2 i := by
    have hc : Continuous (fun y : Frame => 1+y.2.2 i) := by fun_prop
    exact (hc.tendsto 0).eventually (lt_mem_nhds (by simp))
  have hx : ∀ᶠ y in 𝓝 (0:Frame), ‖y.1‖ < δ :=
    (continuous_fst.tendsto (0:Frame)).norm.eventually (gt_mem_nhds (by simpa using hδ))
  rw [← hm,eventually_map]
  filter_upwards [hx,eventually_all.mpr hpos] with y hy hp
  intro hY
  refine ⟨y.1,hy,(shape_eq_iff _ _).mpr ⟨turnBy y.2.1,Equiv.refl I,fun i => ?_⟩⟩
  have hn := hY.2 i
  rw [augment,norm_smul,LinearIsometryEquiv.norm_map,chart_unit,Real.norm_eq_abs,
    abs_of_pos (hp i),mul_one] at hn
  rw [augment,hn,one_smul]
  rfl

theorem surj_open {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {T : U →L[ℝ] W} (h : Function.Surjective T) :
    ∀ᶠ S : U →L[ℝ] W in 𝓝 T, Function.Surjective S := by
  obtain ⟨g,hg⟩ := T.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)
  let R := g.toContinuousLinearMap
  have he : (T.comp R).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ W,ContinuousLinearMap.ext fun w => ?_⟩
    exact (DFunLike.congr_fun hg w).symm
  have hc : ContinuousAt (fun S : U →L[ℝ] W => S.comp R) T :=
    continuousAt_id.clm_comp continuousAt_const
  filter_upwards [hc.tendsto.eventually he.eventually_nhds] with S hs
  intro w
  obtain ⟨v,hv⟩ := hs.surjective w
  exact ⟨R v,hv⟩

theorem frame_near :
    ∀ᶠ x in 𝓝 (0:Slice), Function.Surjective (fderiv ℝ augment (center x)) := by
  have hc : Tendsto center (𝓝 0) (𝓝 0) := by
    exact (show Continuous center by unfold center; fun_prop).tendsto 0
  exact ((augment_analytic 0).fderiv.continuousAt.tendsto.comp hc).eventually
    (surj_open (T := fderiv ℝ augment 0) augment_surjective)

theorem restore {L c : ℝ} {q : Plane} {x : Slice}
    (hs : Function.Surjective (fderiv ℝ augment (center x)))
    (ha : KernelAnalytic (potential L c q) (chart x))
    (hm : Minimum (dot (potential L c q)) (chart x))
    (hp : SlicePositive L c q x) : Nondegenerate (potential L c q) (chart x) := by
  intro v hv hn
  obtain ⟨⟨d,A,m⟩,he⟩ := hs v
  have h := tilted_arc x d A
  have heq : v = velocity x d A := by
    funext i
    have hi : m i • chart x i + velocity x d A i = v i :=
      (augment_derivative x (d,A,m) i).symm.trans (congrFun he i)
    have ht := hv i
    rw [← hi,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,chart_unit,
      one_pow,mul_one,h.tangents.1 i,add_zero] at ht
    rw [← hi,ht,zero_smul,zero_add]
  have hd : d ≠ 0 := by
    rintro rfl
    apply hn
    rw [heq,velocity,map_zero,zero_add]
    exact rotateD_rotational _ _
  have henergy : (fun t => Energy (dot (potential L c q)) (tilted x d A t)) =
      (fun t : ℝ => lifted L c q (x+t • d)) := by
    funext t
    exact diagonalAction_energy (turnBy (t • A)) (Equiv.refl I) _ _
  rw [heq,← h.variation ha hm,henergy]
  exact hp d hd

end
end Sphere.Proofs.M625
