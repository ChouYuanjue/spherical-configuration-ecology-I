import SphereTasks.Part3
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M318Work

-- Ring coordinates and the second moment are adapted from SphereProofs/M405.lean
-- (revision 780a844, CC BY-NC 4.0).
private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_sum_fin3]
  simp [xyz]

private lemma polar_inner (s t a c : ℝ) :
    ⟪polar s a, polar t c⟫ =
      Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - t ^ 2) * Real.cos (a - c) + s * t := by
  unfold polar
  rw [inner_xyz, Real.cos_sub]
  ring

private lemma polar_norm {z a : ℝ} (hz : z ^ 2 ≤ 1) : ‖polar z a‖ = 1 := by
  have hsq : ‖polar z a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, polar_inner, sub_self, Real.cos_zero, mul_one,
      ← sq, Real.sq_sqrt (by linarith : 0 ≤ 1 - z ^ 2)]
    ring
  nlinarith [norm_nonneg (polar z a)]

private lemma xyz_north_norm : ‖xyz 0 0 1‖ = 1 := by
  have hsq : ‖xyz 0 0 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_xyz]
    norm_num
  nlinarith [norm_nonneg (xyz 0 0 1)]

private lemma trig_facts :
    Real.cos (Real.pi * (2 / 3)) = -(1 / 2 : ℝ) ∧
    Real.sin (Real.pi * (2 / 3)) = Real.sqrt 3 / 2 ∧
    Real.cos (Real.pi * (4 / 3)) = -(1 / 2 : ℝ) ∧
    Real.sin (Real.pi * (4 / 3)) = -Real.sqrt 3 / 2 ∧
    Real.cos (Real.pi * (5 / 3)) = 1 / 2 ∧
    Real.sin (Real.pi * (5 / 3)) = -Real.sqrt 3 / 2 ∧
    Real.cos (Real.pi * (1 / 3)) = 1 / 2 ∧
    Real.cos (Real.pi * (-1 / 3)) = 1 / 2 ∧
    Real.cos (Real.pi * (-2 / 3)) = -(1 / 2 : ℝ) ∧
    Real.cos (Real.pi * (-4 / 3)) = -(1 / 2 : ℝ) ∧
    Real.cos (Real.pi * (-5 / 3)) = 1 / 2 := by
  have h1 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have h2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have h3 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi + Real.pi / 3 by ring,
      Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have h4 : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi + Real.pi / 3 by ring,
      Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have h5 : Real.cos (Real.pi * (5 / 3)) = 1 / 2 := by
    rw [show Real.pi * (5 / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have h6 : Real.sin (Real.pi * (5 / 3)) = -Real.sqrt 3 / 2 := by
    rw [show Real.pi * (5 / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have h7 : Real.cos (Real.pi * (1 / 3)) = 1 / 2 := by
    rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hn1 : Real.cos (Real.pi * (-1 / 3)) = 1 / 2 := by
    rw [show Real.pi * (-1 / 3 : ℝ) = -(Real.pi / 3) by ring,
      Real.cos_neg, Real.cos_pi_div_three]
  have hn2 : Real.cos (Real.pi * (-2 / 3)) = -(1 / 2 : ℝ) := by
    rw [show Real.pi * (-2 / 3 : ℝ) = -(2 * Real.pi / 3) by ring, Real.cos_neg]
    exact h1
  have hn4 : Real.cos (Real.pi * (-4 / 3)) = -(1 / 2 : ℝ) := by
    rw [show Real.pi * (-4 / 3 : ℝ) = -(4 * Real.pi / 3) by ring, Real.cos_neg]
    exact h3
  have hn5 : Real.cos (Real.pi * (-5 / 3)) = 1 / 2 := by
    rw [show Real.pi * (-5 / 3 : ℝ) = -(Real.pi * (5 / 3)) by ring, Real.cos_neg]
    exact h5
  refine ⟨?_, ?_, ?_, ?_, h5, h6, h7, hn1, hn2, hn4, hn5⟩
  · rw [show Real.pi * (2 / 3 : ℝ) = 2 * Real.pi / 3 by ring]; exact h1
  · rw [show Real.pi * (2 / 3 : ℝ) = 2 * Real.pi / 3 by ring]; exact h2
  · rw [show Real.pi * (4 / 3 : ℝ) = 4 * Real.pi / 3 by ring]; exact h3
  · rw [show Real.pi * (4 / 3 : ℝ) = 4 * Real.pi / 3 by ring]; exact h4

private lemma hparams :
    let x := (-1 + Real.sqrt 7) / 6
    let y := (-1 - Real.sqrt 7) / 6
    x + y = -1 / 3 ∧ x * y = -1 / 6 ∧ x ^ 2 + y ^ 2 = 4 / 9 ∧
      x ^ 2 ≤ 1 ∧ y ^ 2 ≤ 1 := by
  intro x y
  have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hlo : (2 : ℝ) < Real.sqrt 7 := by nlinarith [Real.sqrt_nonneg 7]
  have hhi : Real.sqrt 7 < 3 := by nlinarith [Real.sqrt_nonneg 7]
  dsimp [x, y]
  refine ⟨by ring, by nlinarith [hs], by nlinarith [hs], ?_, ?_⟩
  · nlinarith [sq_nonneg (Real.sqrt 7 + 1)]
  · nlinarith [sq_nonneg (Real.sqrt 7 - 1)]

private lemma ring7_unit : UnitPoints ring7 := by
  intro i
  obtain ⟨_, _, _, hxle, hyle⟩ := hparams
  simp only [ring7, triangles7]
  fin_cases i
  · simpa using xyz_north_norm
  · apply polar_norm; simpa using hxle
  · apply polar_norm; simpa using hxle
  · apply polar_norm; simpa using hxle
  · apply polar_norm; simpa using hyle
  · apply polar_norm; simpa using hyle
  · apply polar_norm; simpa using hyle

private lemma ring7_centered : Centered ring7 := by
  obtain ⟨hc2, hs2, hc4, hs4, hc5, hs5, hc1, hcn1, hcn2, hcn4, hcn5⟩ := trig_facts
  ext a
  fin_cases a <;>
    simp [ring7, triangles7, polar, xyz, Fin.sum_univ_seven,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
  all_goals ring_nf
  all_goals simp [hc2, hs2, hc4, hs4, hc5, hs5, Real.cos_pi, Real.sin_pi]
  all_goals ring

private lemma ring7_design2 : IsDesign2 ring7 := by
  obtain ⟨hc2, hs2, hc4, hs4, hc5, hs5, hc1, hcn1, hcn2, hcn4, hcn5⟩ := trig_facts
  refine ⟨ring7_centered, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [ring7, triangles7, polar, xyz, Fin.sum_univ_seven,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
  all_goals ring_nf
  all_goals simp [hc2, hs2, hc4, hs4, hc5, hs5, Real.cos_pi]
  all_goals ring_nf
  all_goals
    have hA : 0 ≤ (7 : ℝ) / 9 + Real.sqrt 7 * (1 / 18) := by positivity
    have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ (7 : ℝ) / 9 + Real.sqrt 7 * (-1 / 18) := by
      nlinarith [Real.sqrt_nonneg 7, hs7]
    simp only [Real.sq_sqrt hA, Real.sq_sqrt hB,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring

private lemma ring7_design : design7 ring7 := ⟨ring7_unit, ring7_design2⟩

private lemma cubeInvariant {X Y : Points 7} (hs : shape X = shape Y) :
    cubeNorm X = cubeNorm Y := by
  obtain ⟨Q, σ, he⟩ := (shape_eq_iff X Y).mp hs
  unfold cubeNorm
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  refine Fintype.sum_equiv σ _ _ fun j => ?_
  unfold dGram
  rw [he i, he j, Q.inner_map_map]

private noncomputable def topH := (-1 + Real.sqrt 7) / 6
private noncomputable def botH := (-1 - Real.sqrt 7) / 6
private noncomputable def R := Real.sqrt (1-topH^2)
private noncomputable def S := Real.sqrt (1-botH^2)
private noncomputable def axis : E := xyz 0 1 0
private noncomputable def a₀ := 1/2 - Real.sqrt 21 / 12

private lemma axis_norm : ‖axis‖ = 1 := by
  have hh : ‖axis‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, axis, inner_xyz]
    norm_num
  nlinarith [norm_nonneg axis]

private noncomputable def coords : Points 7 :=
  ![xyz 0 0 1, xyz R 0 topH, xyz (-R/2) (R*Real.sqrt 3/2) topH,
    xyz (-R/2) (-R*Real.sqrt 3/2) topH, xyz (S/2) (S*Real.sqrt 3/2) botH,
    xyz (-S) 0 botH, xyz (S/2) (-S*Real.sqrt 3/2) botH]

set_option maxHeartbeats 2000000 in
private lemma ring_coords : ring7 = coords := by
  obtain ⟨hc2, hs2, hc4, hs4, hc5, hs5, _, _, _, _, _⟩ := trig_facts
  funext i
  ext a
  fin_cases i <;> fin_cases a <;>
    norm_num [ring7, triangles7, polar, coords, xyz, topH, botH, R, S,
      Real.cos_pi_div_three, Real.sin_pi_div_three] <;> ring_nf
  all_goals simp [hc2, hs2, hc4, hs4, hc5, hs5, Real.cos_pi, Real.sin_pi]
  all_goals ring

private lemma axis_inner (x y z : ℝ) : ⟪xyz x y z, axis⟫ = y := by
  simp [axis, inner_xyz]

private lemma axis_reflect (x y z : ℝ) :
    reflection axis (xyz x y z) = xyz x (-y) z := by
  rw [reflection, axis_inner]
  ext a
  fin_cases a <;> simp [axis, xyz]
  ring

private lemma preserve_ring : Preserves ring7 (reflection axis) := by
  rw [ring_coords]
  let τ : Fin 7 → Fin 7 := ![0,1,3,2,6,5,4]
  have he : ∀ i, reflection axis (coords i) = coords (τ i) := by
    intro i
    fin_cases i <;> norm_num [coords, axis_reflect, τ, neg_div, neg_mul]
  have hτ : ∀ i, τ (τ i) = i := by decide
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨τ i, (he i).symm⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨coords (τ i), Set.mem_range_self _, by rw [he, hτ]⟩

private lemma ring_achiral : achiral7 ring7 := by
  let Q : O := (ℝ ∙ axis)ᗮ.reflection
  have hn : axis ≠ 0 := norm_ne_zero_iff.mp (by rw [axis_norm]; norm_num)
  have he : ⇑Q = reflection axis := by
    funext x
    unfold Q
    rw [Submodule.reflection_orthogonal]
    change -((ℝ ∙ axis).reflection x) = _
    rw [Submodule.reflection_singleton_apply, axis_norm, reflection]
    rw [real_inner_comm]
    simp [two_smul, two_mul, add_smul]
  refine ⟨Q, ?_, ?_⟩
  · unfold Q
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hn,
        pow_one]
  · rw [he]
    exact preserve_ring

private lemma radii : 0 < R ∧ 0 < S ∧ R^2+S^2 = 14/9 ∧ R*S = Real.sqrt 21 / 6 := by
  obtain ⟨_, hp, hs, _, _⟩ := hparams
  have hx : 0 < 1-topH^2 := by
    unfold topH
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num), Real.sqrt_nonneg 7]
  have hy : 0 < 1-botH^2 := by
    unfold botH
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num), sq_nonneg (Real.sqrt 7 - 1)]
  have hr : R^2 = 1-topH^2 := Real.sq_sqrt hx.le
  have ht : S^2 = 1-botH^2 := Real.sq_sqrt hy.le
  have hrp : 0 < R := Real.sqrt_pos.2 hx
  have hsp : 0 < S := Real.sqrt_pos.2 hy
  change topH*botH = -1/6 at hp
  change topH^2+botH^2 = 4/9 at hs
  refine ⟨hrp, hsp, by linarith, ?_⟩
  have he : (R*S)^2 = 21/36 := by
    rw [mul_pow, hr, ht]
    linear_combination (topH*botH - 1/6) * hp - hs
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num), Real.sqrt_nonneg 21,
    mul_pos hrp hsp]

private lemma fixed_count : (fixed ring7 axis).ncard = 3 := by
  obtain ⟨hr, hs, _, _⟩ := radii
  have hf : ∀ x y z : ℝ, reflection axis (xyz x y z) = xyz x y z ↔ y = 0 := by
    intro x y z
    rw [axis_reflect]
    constructor
    · intro h
      have hy : -y = y := congrArg (fun u : E => u 1) h
      linarith
    · rintro rfl
      simp
  have he : fixed coords axis = {coords 0, coords 1, coords 5} := by
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      fin_cases i <;> norm_num [coords, hf, hr.ne', hs.ne'] at h <;> norm_num [coords]
    · intro h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨Set.mem_range_self _, by simp [coords,hf]⟩
      · exact ⟨Set.mem_range_self _, by simp [coords,hf]⟩
      · exact ⟨Set.mem_range_self _, by simp [coords,hf]⟩
  have h01 : coords 0 ≠ coords 1 := fun h => hr.ne (congrArg (fun u : E => u 0) h)
  have h05 : coords 0 ≠ coords 5 := by
    intro h
    have hx : (0 : ℝ) = -S := congrArg (fun u : E => u 0) h
    linarith
  have h15 : coords 1 ≠ coords 5 := by
    intro h
    have hx : R = -S := congrArg (fun u : E => u 0) h
    linarith
  rw [ring_coords, he, Set.ncard_insert_of_notMem (by simp [h01,h05]), Set.ncard_pair h15]

private lemma ring_parameter : mirrorParameter ring7 a₀ := by
  refine ⟨axis, ⟨axis_norm, preserve_ring⟩, fixed_count, ?_⟩
  obtain ⟨hr, hs, hsum, hprod⟩ := radii
  have hR : 0 < R*Real.sqrt 3/2 := by positivity
  have hS : 0 < S*Real.sqrt 3/2 := by positivity
  have hR' : ¬ 0 < -R*Real.sqrt 3/2 := by linarith
  have hS' : ¬ 0 < -S*Real.sqrt 3/2 := by linarith
  have ht : topH+botH = -1/3 := by unfold topH botH; ring
  have hsumv : (∑ i, if ⟪ring7 i,axis⟫ > 0 then ring7 i - ⟪ring7 i,axis⟫ • axis else 0) =
      xyz ((S-R)/2) 0 (-1/3) := by
    rw [ring_coords, Fin.sum_univ_seven]
    simp only [coords, Matrix.cons_val, axis_inner, gt_iff_lt, lt_self_iff_false, hR, hS,
      hR', hS', ite_false, ite_true, add_zero, zero_add]
    ext a
    fin_cases a <;> simp [axis, xyz] <;> linarith
  rw [hsumv, ← real_inner_self_eq_norm_sq, inner_xyz]
  unfold a₀
  linarith

private noncomputable def minimumValue := 49/18-7*Real.sqrt 21/16

private lemma factor (a : ℝ) :
    -18*a^3+27*a^2-45*a/8+149/144 =
      minimumValue + (a-a₀)^2 * (9+3*Real.sqrt 21-18*a) := by
  unfold minimumValue a₀
  linear_combination -(18*a + Real.sqrt 21 - 9)/48 *
    Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num)

private lemma strict_gap :
    minimumValue < 49/18-343*Real.sqrt 14/648 := by
  unfold minimumValue
  have hu : Real.sqrt 14 < 15/4 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 14 by norm_num)]
  have hl : 457/100 < Real.sqrt 21 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num), Real.sqrt_nonneg 21]
  linarith

private lemma factor_pos (a : ℝ) (ha : a ≤ 1/2+Real.sqrt 14/9) :
    0 < 9+3*Real.sqrt 21-18*a := by
  have hu : Real.sqrt 14 < 4 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 14 by norm_num)]
  have hl : 4 < Real.sqrt 21 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num), Real.sqrt_nonneg 21]
  linarith

end M318Work
open M318Work

theorem verifiedM318 (hM315 : M315) (hM316 : M316) (hM317 : M317) : M318 := by
  have hr : cubeNorm ring7 = minimumValue := by
    rw [(hM317 _ _ ring7_design ring_parameter).2.2.1, factor, sub_self]
    ring
  refine ⟨ring7_design, ring_achiral, hr, ?_⟩
  intro X hX hc
  suffices h : minimumValue ≤ cubeNorm X ∧ (cubeNorm X = minimumValue → shape X = shape ring7) by
    rw [hr]
    exact ⟨h.1, h.2, fun he => (cubeInvariant he).trans hr⟩
  rcases hM316 X hX hc with hsingle | ⟨u, hu, hfix⟩
  · have hh := strict_gap.trans_le (hM315 X hX (.inr hsingle)).1
    exact ⟨hh.le, fun he => (hh.ne' he).elim⟩
  · let a := ‖∑ i, if ⟪X i,u⟫ > 0 then X i - ⟪X i,u⟫ • u else 0‖^2
    have hp : mirrorParameter X a := ⟨u, hu, hfix, rfl⟩
    obtain ⟨_, hi, hval, hunique⟩ := hM317 X a hX hp
    rw [factor] at hval
    have hpos := factor_pos a hi
    constructor
    · rw [hval]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hpos.le)
    · intro he
      have hz : (a-a₀)^2 * (9+3*Real.sqrt 21-18*a) = 0 := by linarith
      have ha : a = a₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hz).resolve_right hpos.ne'))
      exact (hunique ring7 ring7_design (ha.symm ▸ ring_parameter)).symm

end Sphere.Proofs
