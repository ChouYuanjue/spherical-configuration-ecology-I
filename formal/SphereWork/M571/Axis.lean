import SphereWork.M571.Squares
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M571
open Sphere Sphere.Tasks

/- Reflection-isometry construction adapted from M104, CC BY-NC 4.0. -/
private lemma reflection_inner_self (u x : E) :
    ⟪reflection u x, u⟫ = ⟪x, u⟫ - 2 * ⟪x, u⟫ * ⟪u, u⟫ := by
  simp [reflection, inner_sub_left, inner_smul_left]

private lemma reflection_norm (u : E) (hu : ‖u‖ = 1) (x : E) : ‖reflection u x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  simp only [reflection, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, huu]
  rw [real_inner_comm x u]
  ring

private lemma reflection_sq (u : E) (hu : ‖u‖ = 1) (x : E) :
    reflection u (reflection u x) = x := by
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hinner : ⟪reflection u x, u⟫ = -⟪x, u⟫ := by
    rw [reflection_inner_self, huu]; ring
  rw [reflection]
  rw [hinner]
  rw [reflection]
  module

private noncomputable def reflectionEquiv (u : E) (hu : ‖u‖ = 1) : O :=
  let L : E →ₗ[ℝ] E :=
    { toFun := reflection u
      map_add' := by
        intro x y
        have hi : ⟪x + y, u⟫ = ⟪x, u⟫ + ⟪y, u⟫ := by rw [inner_add_left]
        simp only [reflection, hi]
        module
      map_smul' := by
        intro c x
        have hi : ⟪c • x, u⟫ = c * ⟪x, u⟫ := by
          rw [inner_smul_left, conj_trivial]
        simp only [reflection, hi, RingHom.id_apply]
        have h : 2 * (c * ⟪x, u⟫) = c * (2 * ⟪x, u⟫) := by ring
        rw [h]
        module }
  { toLinearEquiv := LinearEquiv.ofInvolutive L (reflection_sq u hu)
    norm_map' := reflection_norm u hu }


lemma north_inner (x : E) : ⟪x,zunit⟫ = x 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [zunit,xyz,RCLike.inner_apply]

lemma north_unit : ‖zunit‖=1 := by
  have h := north_inner zunit
  rw [real_inner_self_eq_norm_sq] at h
  change ‖zunit‖^2 = 1 at h
  nlinarith [norm_nonneg zunit]

def direction (x : E) : E := if x=0 then zunit else ‖x‖⁻¹ • x

lemma direction_unit (x : E) : ‖direction x‖=1 := by
  unfold direction; split_ifs with h
  · exact north_unit
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma scalar_direction (x : E) : ‖x‖ • direction x = x := by
  unfold direction;split_ifs with h
  · simp [h]
  · rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

lemma dir_lim {x : ℕ → E} {a : E} (hx : Tendsto x atTop (𝓝 a)) (ha:a≠0) :
    Tendsto (fun n => direction (x n)) atTop (𝓝 (direction a)) := by
  have he : ∀ᶠ n in atTop, x n ≠ 0 := hx (isOpen_ne.mem_nhds ha)
  rw [direction,if_neg ha]
  exact ((hx.norm.inv₀ (norm_ne_zero_iff.mpr ha)).smul hx).congr' (by
    filter_upwards [he] with n hn using (if_neg hn).symm)

def fixAxis (u : E) : O :=
  if ho : u+zunit=0 then (Submodule.reflection (ℝ ∙ zunit)ᗮ) else
      (reflectionEquiv (direction (u+zunit)) (direction_unit _)).trans (reflectionEquiv zunit north_unit)

lemma fixAxis_align (u : E) (hu : ‖u‖=1) : fixAxis u u = zunit := by
  unfold fixAxis;split_ifs with h
  · have h' : u = -zunit := eq_neg_of_add_eq_zero_left h
    rw [h',map_neg]
    have hz : (ℝ ∙ zunit)ᗮ.reflection zunit = -zunit := by
      apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      simpa using (Submodule.mem_span_singleton_self zunit)
    rw [hz,neg_neg]
  · change reflection zunit (reflection (direction (u+zunit)) u)=zunit
    rw [direction,if_neg h]
    have hnorm := norm_add_sq_real u zunit
    rw [hu,north_unit] at hnorm
    have hs : ⟪u,u⟫=1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
    have hnn : ‖u+zunit‖≠0 := norm_ne_zero_iff.mpr h
    have coeff : 2*⟪u,‖u+zunit‖⁻¹ • (u+zunit)⟫*‖u+zunit‖⁻¹=1 := by
      rw [real_inner_smul_right,inner_add_right,hs]
      field_simp
      nlinarith only [hnorm]
    have hh : reflection (‖u+zunit‖⁻¹ • (u+zunit)) u = -zunit := by
      rw [reflection,smul_smul,coeff,one_smul];abel
    rw [hh,reflection,inner_neg_left,real_inner_self_eq_norm_sq,north_unit]
    norm_num;module

lemma fixAxis_lim {u x : ℕ → E} {v : E} (hu : Tendsto u atTop (𝓝 zunit)) (hx : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun n => fixAxis (u n) (x n)) atTop (𝓝 v) := by
  have hz : zunit+zunit≠0 := by
    intro he
    have e := congrArg (fun t:E => t 2) he
    simp [zunit,xyz,PiLp.add_apply,PiLp.zero_apply] at e
  have he : ∀ᶠ n in atTop, u n+zunit≠0 := (hu.add tendsto_const_nhds) (isOpen_ne.mem_nhds hz)
  have hd := dir_lim (hu.add tendsto_const_nhds) hz
  have hdir : direction (zunit+zunit)=zunit := by
    rw [direction,if_neg hz,←two_smul ℝ zunit,norm_smul,north_unit,smul_smul]
    norm_num
  rw [hdir] at hd
  have refc : Continuous (fun p : E×E => reflection p.1 p.2) := by unfold reflection; fun_prop
  have h1 := refc.continuousAt.tendsto.comp (hd.prodMk_nhds hx)
  have h2 := refc.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=zunit)).prodMk_nhds h1)
  change Tendsto (fun n => reflection zunit (reflection (direction (u n+zunit)) (x n)))
    atTop (𝓝 (reflection zunit (reflection zunit v))) at h2
  rw [reflection_sq zunit north_unit] at h2
  apply h2.congr'
  filter_upwards [he] with n hn
  rw [fixAxis,dif_neg hn]
  rfl

end Sphere.Work.M571
