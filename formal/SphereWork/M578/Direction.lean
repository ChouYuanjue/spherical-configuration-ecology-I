import SphereWork.M578.Contact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
namespace Sphere.Proofs.M578Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

def direction (θ : ℝ) : Vec 3 :=
  (Real.cos θ / Real.sqrt 6) • ![-1,-1,2] + (Real.sin θ / Real.sqrt 2) • ![1,-1,0]

private def base : Vec 3 := (2 / Real.sqrt 3) • ![-1,-1,2]

private def axial (d : Vec 3) : ℝ := d 2 / 2 * Real.sqrt 6
private def lateral (d : Vec 3) : ℝ := (d 0 - d 1) / 2 * Real.sqrt 2
private def angle (d : Vec 3) : ℝ := Real.arctan (lateral d / axial d)

/-- Polar coordinates in the open half-plane containing the limiting ray. -/
private lemma polar_coords (d : Vec 3) (hd : 0 < axial d) (hz : ∑ i, d i = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ d = ρ • direction (angle d) := by
  have hc : 0 < Real.cos (angle d) := Real.cos_arctan_pos _
  let ρ := axial d / Real.cos (angle d)
  have hcos : ρ * Real.cos (angle d) = axial d := div_mul_cancel₀ _ hc.ne'
  have hsin : ρ * Real.sin (angle d) = lateral d := by
    have t : Real.tan (angle d) = lateral d / axial d := Real.tan_arctan _
    rw [Real.tan_eq_sin_div_cos] at t
    calc
      _ = axial d * (Real.sin (angle d) / Real.cos (angle d)) := by unfold ρ; ring
      _ = _ := by rw [t,mul_div_cancel₀ _ hd.ne']
  have a : ρ * (Real.cos (angle d) / Real.sqrt 6) = d 2 / 2 := by
    rw [← mul_div_assoc,hcos,axial,mul_div_cancel_right₀ _ (by positivity)]
  have b : ρ * (Real.sin (angle d) / Real.sqrt 2) = (d 0 - d 1) / 2 := by
    rw [← mul_div_assoc,hsin,lateral,mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨ρ,div_pos hd hc,?_⟩
  rw [Fin.sum_univ_three] at hz
  funext i
  fin_cases i <;> simp [direction,mul_add,← mul_assoc,a,b] <;> linarith

/-- A single angular neighborhood works for all the rescaled vectors in M576. -/
lemma angle_neighborhood {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ {ε : ℝ} {X : Points 8}, 0 < ε → UnitPoints X →
      X = parityProjection X →
      ‖(1 / Real.sqrt ε) • cubeD X - (2 / Real.sqrt 3) • ![-1,-1,2]‖ < η →
      ∃ θ ∈ Ioo (-r) r, ∃ ρ : ℝ, 0 < ρ ∧ cubeD X = ρ • direction θ := by
  have ha : 0 < axial base := by simp [axial,base]
  have hθ : angle base = 0 := by simp [angle,lateral,base]
  have ca : ContinuousAt axial base :=
    (((continuous_apply (2 : Fin 3) : Continuous (fun d : Vec 3 => d 2)).div_const 2).mul_const
      (Real.sqrt 6)).continuousAt
  have cb : ContinuousAt lateral base := by unfold lateral; fun_prop (disch := norm_num)
  have ct : ContinuousAt angle base :=
    Real.continuous_arctan.continuousAt.comp (cb.div ca ha.ne')
  have ht : angle base ∈ Ioo (-r) r := by rw [hθ]; exact ⟨neg_lt_zero.mpr hr,hr⟩
  have hn : ∀ᶠ d in 𝓝 base, 0 < axial d ∧ angle d ∈ Ioo (-r) r :=
    (ca.eventually (lt_mem_nhds ha)).and (ct.eventually (isOpen_Ioo.mem_nhds ht))
  obtain ⟨η,hη,h⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨η,hη,?_⟩
  intro ε X he ux hx hnear
  let d := (1 / Real.sqrt ε) • cubeD X
  have dist_lt : dist d base < η := by rw [dist_eq_norm]; exact hnear
  have hd := h dist_lt
  have hz : ∑ i, d i = 0 := by
    simp only [d,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,cubeD_sum ux hx,mul_zero]
  obtain ⟨ρ,hρ,e⟩ := polar_coords d hd.1 hz
  refine ⟨angle d,hd.2,Real.sqrt ε * ρ,mul_pos (Real.sqrt_pos.mpr he) hρ,?_⟩
  rw [← smul_smul,← e]
  unfold d
  rw [smul_smul,one_div,mul_inv_cancel₀ (Real.sqrt_pos.mpr he).ne',one_smul]

private lemma direction_neg (θ : ℝ) (a : Fin 3) :
    direction (-θ) (Equiv.swap 0 1 a) = direction θ a := by
  fin_cases a <;> norm_num [direction,Equiv.swap_apply_def] <;> ring

/-- Reflection of the angle interchanges the first two axes. This also
interchanges the corresponding two labels in each parity class. -/
lemma shape_neg (ux : UnitPoints X) (uy : UnitPoints Y)
    (cx : allCubeContacts X q) (cy : allCubeContacts Y q)
    {θ r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hx : cubeD X = r • direction θ) (hy : cubeD Y = t • direction (-θ)) :
    shape X = shape Y := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ : Equiv.Perm (Fin 8) := (Equiv.swap 1 2).trans (Equiv.swap 5 6)
  refine shape_ray ux uy cx cy hr ht τ σ ?_ ?_ hx ?_
  · intro i a
    fin_cases i <;> fin_cases a <;> rfl
  · intro i
    fin_cases i <;> decide
  · intro a
    rw [hy,Pi.smul_apply,smul_eq_mul]
    exact congrArg (t * ·) (direction_neg θ a)

end Sphere.Proofs.M578Work
