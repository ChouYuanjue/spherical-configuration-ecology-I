import SphereWork.M624.Mode
import SphereWork.M624.Expansion

/-!
# Compactness of normalized displacements

Scale the critical component like r and its complement like r². The sup norm on
the product puts the rescaled pair on a single compact sphere. At r = 0 the
sphere equations determine the radial component of the second term.
-/

namespace Sphere.Proofs.M624
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology
noncomputable section

abbrev Direction := (ℝ × ℝ) × V

def residual (u : V) := u - criticalMode (modePart u)

def scale (u : V) : ℝ := max ‖modePart u‖ (Real.sqrt ‖residual u‖)

def direction (u : V) : Direction :=
  ((scale u)⁻¹ • modePart u, (scale u ^ 2)⁻¹ • residual u)

theorem scale_cont : Continuous scale :=
  modePart_cont.norm.max
    (Real.continuous_sqrt.comp (continuous_id.sub (mode_cont.comp modePart_cont)).norm)

theorem scale_zero : scale 0 = 0 := by
  simp [scale,modePart_zero,residual,mode_zero]

theorem scale_pos {u : V} (hu : u ≠ 0) : 0 < scale u := by
  by_cases h : modePart u = 0
  · have hr : residual u = u := by rw [residual,h,mode_zero,sub_zero]
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hr.symm ▸ hu))) (le_max_right _ _)
  · exact lt_of_lt_of_le (norm_pos_iff.mpr h) (le_max_left _ _)

theorem direction_unit {u : V} (hu : u ≠ 0) : ‖direction u‖ = 1 := by
  have hr := scale_pos hu
  have hr' := sq_pos_of_pos hr
  rw [Prod.norm_def]
  simp only [direction,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,abs_of_pos hr']
  have h₁ : ‖modePart u‖ ≤ scale u := le_max_left _ _
  have h₂ : ‖residual u‖ ≤ scale u ^ 2 := by
    have h : Real.sqrt ‖residual u‖ ≤ scale u := le_max_right _ _
    simpa using pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  apply le_antisymm
  · exact max_le ((inv_mul_le_iff₀ hr).mpr (by simpa using h₁))
      ((inv_mul_le_iff₀ hr').mpr (by simpa using h₂))
  · rcases le_total (Real.sqrt ‖residual u‖) ‖modePart u‖ with h|h
    · apply le_trans _ (le_max_left _ _)
      rw [show ‖modePart u‖ = scale u from (max_eq_left h).symm,inv_mul_cancel₀ hr.ne']
    · apply le_trans _ (le_max_right _ _)
      have hv : scale u ^ 2 = ‖residual u‖ := by
        rw [scale,max_eq_right h,Real.sq_sqrt (norm_nonneg _)]
      rw [← hv,inv_mul_cancel₀ hr'.ne']

theorem direction_eq {u : V} (hu : u ≠ 0) :
    secant (scale u) (criticalMode (direction u).1) (direction u).2 = u := by
  have hr := scale_pos hu
  simp only [secant,direction,mode_smul,smul_add,smul_inv_smul₀ hr.ne']
  rw [smul_smul,← sq,smul_inv_smul₀ (sq_pos_of_pos hr).ne',residual,add_sub_cancel]

private theorem radial {Y : V} (hp : Configuration bipyramid) (hy : Configuration Y)
    {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ} {w : V}
    (he : Y = bipyramid + secant r (criticalMode z) w) (i : I) :
    2 * ⟪bipyramid i,w i⟫ + ‖(criticalMode z + r • w) i‖^2 = 0 := by
  have h := norm_add_sq_real (bipyramid i) (r • (criticalMode z + r • w) i)
  rw [show bipyramid i + r • (criticalMode z + r • w) i = Y i from congrFun he.symm i,
    hy.2 i,hp.2 i,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    show ⟪bipyramid i,(criticalMode z + r • w) i⟫ = r*⟪bipyramid i,w i⟫ by
      rw [Pi.add_apply,Pi.smul_apply,inner_add_right,mode_tangent z i,
        real_inner_smul_right,zero_add]] at h
  apply (mul_eq_zero.mp (show r^2 * (2 * ⟪bipyramid i,w i⟫ +
    ‖(criticalMode z + r • w) i‖^2) = 0 by linarith only [h])).resolve_left
  exact (sq_pos_of_pos hr).ne'

def regular (r : ℝ) (p : Direction) : Prop :=
  (∀ i, 2 * ⟪bipyramid i,p.2 i⟫ + ‖(criticalMode p.1 + r • p.2) i‖^2 = 0) ∧
  (∀ v, Rotational bipyramid v → bracket p.2 v = 0) ∧
  (∀ z, bracket p.2 (criticalMode z) = 0)

theorem direction_regular {Y : V} (hp : Configuration bipyramid) (hy : Configuration Y)
    (hu : Y-bipyramid ≠ 0) (hrot : ∀ v, Rotational bipyramid v → bracket (Y-bipyramid) v = 0) :
    regular (scale (Y-bipyramid)) (direction (Y-bipyramid)) := by
  refine ⟨radial hp hy (scale_pos hu) (by rw [direction_eq hu,add_sub_cancel]),?_,?_⟩
  · intro v hv
    simp only [direction,bracket_smul,residual,bracket_sub,hrot v hv,mode_rot _ _ hv,
      sub_zero,mul_zero]
  · intro z
    simp only [direction,bracket_smul,residual,residual_mode,mul_zero]

theorem regular_limit {r : ℕ → ℝ} {p : ℕ → Direction} {x : Direction}
    (hr : Tendsto r atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 x))
    (h : ∀ n, regular (r n) (p n)) :
    (∀ i, 2 * ⟪bipyramid i,x.2 i⟫ + ‖criticalMode x.1 i‖^2 = 0) ∧
      (∀ v, Rotational bipyramid v → bracket x.2 v = 0) ∧
      (∀ z, bracket x.2 (criticalMode z) = 0) := by
  have hw := (continuous_snd.tendsto x).comp hp
  refine ⟨fun i => ?_,fun v hv => ?_,fun z => ?_⟩
  · have hc : Continuous (fun t : ℝ × Direction =>
        2 * ⟪bipyramid i,t.2.2 i⟫ + ‖(criticalMode t.2.1 + t.1 • t.2.2) i‖^2) := by
      have := mode_cont
      fun_prop
    have he := (isClosed_eq hc (continuous_const (y := (0:ℝ)))).mem_of_tendsto
      (hr.prodMk_nhds hp) (Eventually.of_forall fun n => (h n).1 i)
    simpa using he
  · exact (isClosed_eq (bracket_cont v) continuous_const).mem_of_tendsto hw
      (Eventually.of_forall fun n => (h n).2.1 v hv)
  · exact (isClosed_eq (bracket_cont (criticalMode z)) continuous_const).mem_of_tendsto hw
      (Eventually.of_forall fun n => (h n).2.2 z)

end
end Sphere.Proofs.M624
