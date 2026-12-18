import SphereTasks.Part1B
import SphereTasks.Part6
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import SphereAudit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- Consolidated from SphereWork/M609/Base.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Sphere.Tasks

namespace Sphere.Proofs.M609Aux

/-! ### Basic trigonometry and algebra -/

lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_sum_fin3]
  simp [xyz]

lemma sqrt5_sq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
lemma sqrt2_sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)

lemma sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
lemma sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

lemma pentCos_sub_pentFar : pentCos - pentFar = Real.sqrt 5 / 2 := by
  unfold pentCos pentFar; ring

lemma cos_two_pi_div_five : Real.cos (2*Real.pi/5) = pentCos := by
  have h : 2*Real.pi/5 = 2*(Real.pi/5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  unfold pentCos
  have hs := sqrt5_sq
  nlinarith

lemma cos_four_pi_div_five : Real.cos (4*Real.pi/5) = pentFar := by
  have h : 4*Real.pi/5 = Real.pi - Real.pi/5 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_five]
  unfold pentFar; ring

lemma cos_six_pi_div_five : Real.cos (6*Real.pi/5) = pentFar := by
  have h : 6*Real.pi/5 = 2*Real.pi - 4*Real.pi/5 := by ring
  rw [h, Real.cos_two_pi_sub, cos_four_pi_div_five]

lemma cos_eight_pi_div_five : Real.cos (8*Real.pi/5) = pentCos := by
  have h : 8*Real.pi/5 = 2*Real.pi - 2*Real.pi/5 := by ring
  rw [h, Real.cos_two_pi_sub, cos_two_pi_div_five]

lemma sin_two_pi_div_five_pos : 0 < Real.sin (2*Real.pi/5) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have := Real.pi_pos; nlinarith

lemma sin_four_pi_div_five_pos : 0 < Real.sin (4*Real.pi/5) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have := Real.pi_pos; nlinarith

lemma sin_six_pi_div_five : Real.sin (6*Real.pi/5) = - Real.sin (4*Real.pi/5) := by
  have h : 6*Real.pi/5 = 2*Real.pi - 4*Real.pi/5 := by ring
  rw [h, Real.sin_two_pi_sub]

lemma sin_eight_pi_div_five : Real.sin (8*Real.pi/5) = - Real.sin (2*Real.pi/5) := by
  have h : 8*Real.pi/5 = 2*Real.pi - 2*Real.pi/5 := by ring
  rw [h, Real.sin_two_pi_sub]

lemma sin_sq72 : (Real.sin (2*Real.pi/5))^2 = (5 + Real.sqrt 5)/8 := by
  have h := Real.sin_sq_add_cos_sq (2*Real.pi/5)
  rw [cos_two_pi_div_five] at h
  unfold pentCos at *
  field_simp
  nlinarith [sqrt5_sq]

lemma sin_four_eq : Real.sin (4*Real.pi/5) = ((Real.sqrt 5 - 1)/2) * Real.sin (2*Real.pi/5) := by
  have h2 := Real.sin_two_mul (Real.pi/5)
  have hc : Real.cos (Real.pi/5) = (Real.sqrt 5 + 1)/4 := by rw [Real.cos_pi_div_five]; ring
  have hs72 : 2*(Real.pi/5) = 2*Real.pi/5 := by ring
  have hs36 : Real.pi/5 = Real.pi - 4*Real.pi/5 := by ring
  have hsin36 : Real.sin (Real.pi/5) = Real.sin (4*Real.pi/5) := by
    rw [hs36, Real.sin_pi_sub]
  have h : Real.sin (2*Real.pi/5) = 2 * Real.sin (4*Real.pi/5) * ((Real.sqrt 5 + 1)/4) := by
    rw [← hs72, h2, hc, hsin36]
  have hmul : (Real.sqrt 5 + 1)*(Real.sqrt 5 - 1) = 4 := by nlinarith [sqrt5_sq]
  have h2' : Real.sin (2*Real.pi/5) * ((Real.sqrt 5 - 1)/2) = Real.sin (4*Real.pi/5) := by
    rw [h]
    ring_nf
    rw [sqrt5_sq]
    ring
  linarith [h2']

lemma pentCos_lt_one : pentCos < 1 := by
  unfold pentCos
  have h5 : Real.sqrt 5 < 3 := by
    have hs := sqrt5_sq
    have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith
  linarith

lemma pentFar_lt_one : pentFar < 1 := by
  unfold pentFar
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

lemma pentCos_gt_neg_one : -1 < pentCos := by
  unfold pentCos
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

lemma pentFar_gt_neg_one : -1 < pentFar := by
  unfold pentFar
  have h5 : Real.sqrt 5 < 3 := by
    have hs := sqrt5_sq
    have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith
  linarith

lemma one_sub_pentCos_pos : 0 < 1 - pentCos := by linarith [pentCos_lt_one]

/-! ### Explicit bipyramid coordinates -/

def bipExplicit : Points 7 :=
  ![xyz 0 0 1, xyz 0 0 (-1), xyz 1 0 0,
    xyz pentCos (Real.sin (2*Real.pi/5)) 0,
    xyz pentFar (Real.sin (4*Real.pi/5)) 0,
    xyz pentFar (- Real.sin (4*Real.pi/5)) 0,
    xyz pentCos (- Real.sin (2*Real.pi/5)) 0]

lemma bip_eq_explicit : bipyramid = bipExplicit := by
  funext i
  fin_cases i
  · simp [bipyramid, bipExplicit]
  · simp [bipyramid, bipExplicit]
  · simp [bipyramid, polar, bipExplicit]
  · have h : (1 : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi / 5 := by ring
    simp [bipyramid, polar, bipExplicit, h, cos_two_pi_div_five]
  · have h : (2 : ℝ) * (2 * Real.pi / 5) = 4 * Real.pi / 5 := by ring
    simp [bipyramid, polar, bipExplicit, h, cos_four_pi_div_five]
  · have h : (3 : ℝ) * (2 * Real.pi / 5) = 6 * Real.pi / 5 := by ring
    simp [bipyramid, polar, bipExplicit, h, cos_six_pi_div_five, sin_six_pi_div_five]
  · have h : (4 : ℝ) * (2 * Real.pi / 5) = 8 * Real.pi / 5 := by ring
    simp [bipyramid, polar, bipExplicit, h, cos_eight_pi_div_five, sin_eight_pi_div_five]

/-! ### rieszFamily derivatives -/

lemma rieszFamily_eq_rpow (s t : ℝ) (ht : t < 1) :
    rieszFamily s t = (2 - 2*t) ^ (-s/2) := by
  have hu : 0 < 2 - 2*t := by linarith
  rw [rieszFamily, Real.rpow_def_of_pos hu]
  congr 1
  ring

lemma hasDerivAt_u (t : ℝ) : HasDerivAt (fun t : ℝ => 2 - 2*t) (-2) t := by
  have h0 : HasDerivAt (fun y : ℝ => 2 + (-2) * y) (0 + (-2) * 1) t :=
    (hasDerivAt_const t (2:ℝ)).add ((hasDerivAt_id t).const_mul (-2))
  convert h0 using 1
  · funext y; ring
  · norm_num

lemma hasDerivAt_rieszFamily (s t : ℝ) (ht : t < 1) :
    HasDerivAt (rieszFamily s) (s * (2 - 2*t) ^ (-s/2 - 1)) t := by
  have hu : 0 < 2 - 2*t := by linarith
  have hne : 2 - 2*t ≠ 0 := ne_of_gt hu
  have hrpow : HasDerivAt (fun x : ℝ => x ^ (-s/2)) ((-s/2) * (2-2*t)^((-s/2)-1)) (2-2*t) :=
    Real.hasDerivAt_rpow_const (Or.inl hne)
  have hcomp : HasDerivAt (fun t : ℝ => (2 - 2*t) ^ (-s/2))
      (((-s/2) * (2-2*t)^((-s/2)-1)) * (-2)) t := by
    simpa [Function.comp_def] using hrpow.comp t (hasDerivAt_u t)
  have heq : (fun t => rieszFamily s t) =ᶠ[nhds t] fun t => (2 - 2*t)^(-s/2) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with y hy
    exact rieszFamily_eq_rpow s y hy
  have := hcomp.congr_of_eventuallyEq heq
  convert this using 1
  ring

lemma deriv_rieszFamily (s t : ℝ) (ht : t < 1) :
    deriv (rieszFamily s) t = s * (2 - 2*t) ^ (-s/2 - 1) :=
  (hasDerivAt_rieszFamily s t ht).deriv

lemma deriv_rieszFamily_one (t : ℝ) (ht : t < 1) :
    deriv (rieszFamily 1) t = (2 - 2*t) ^ (-(3:ℝ)/2) := by
  rw [deriv_rieszFamily 1 t ht]
  norm_num

lemma hasDerivAt_deriv_rieszFamily_one (t : ℝ) (ht : t < 1) :
    HasDerivAt (deriv (rieszFamily 1)) (3 * (2 - 2*t) ^ (-(5:ℝ)/2)) t := by
  have heq : deriv (rieszFamily 1) =ᶠ[nhds t] fun y => (2 - 2*y)^(-(3:ℝ)/2) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with y hy
    exact deriv_rieszFamily_one y hy
  have hu : 0 < 2 - 2*t := by linarith
  have hne : 2 - 2*t ≠ 0 := ne_of_gt hu
  have hrpow : HasDerivAt (fun x : ℝ => x ^ (-(3:ℝ)/2))
      ((-(3:ℝ)/2) * (2-2*t)^((-(3:ℝ)/2)-1)) (2-2*t) :=
    Real.hasDerivAt_rpow_const (Or.inl hne)
  have hcomp : HasDerivAt (fun y : ℝ => (2 - 2*y) ^ (-(3:ℝ)/2))
      (((-(3:ℝ)/2) * (2-2*t)^((-(3:ℝ)/2)-1)) * (-2)) t := by
    simpa [Function.comp_def] using hrpow.comp t (hasDerivAt_u t)
  have h2 := hcomp.congr_of_eventuallyEq heq
  refine h2.congr_deriv ?_
  have e : (-(3:ℝ)/2) - 1 = -(5:ℝ)/2 := by norm_num
  rw [e]
  ring

lemma iteratedDeriv2_rieszFamily_one (t : ℝ) (ht : t < 1) :
    iteratedDeriv 2 (rieszFamily 1) t = 3 * (2 - 2*t) ^ (-(5:ℝ)/2) := by
  have h := (hasDerivAt_deriv_rieszFamily_one t ht).deriv
  simpa [show (2:ℕ) = 1+1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one] using h


lemma pair_A : pentCos * pentFar + Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5) = pentCos := by
  have h := Real.cos_sub (4*Real.pi/5) (2*Real.pi/5)
  have hsub : (4*Real.pi/5) - (2*Real.pi/5) = 2*Real.pi/5 := by ring
  rw [hsub, cos_four_pi_div_five, cos_two_pi_div_five] at h
  linarith [h]

lemma pair_B : pentCos * pentFar - Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5) = pentFar := by
  have h := Real.cos_add (4*Real.pi/5) (2*Real.pi/5)
  have hsum : (4*Real.pi/5) + (2*Real.pi/5) = 6*Real.pi/5 := by ring
  rw [hsum, cos_six_pi_div_five, cos_four_pi_div_five, cos_two_pi_div_five] at h
  linarith [h]

lemma pair_C : pentCos * pentCos - Real.sin (2*Real.pi/5) * Real.sin (2*Real.pi/5) = pentFar := by
  have h := Real.cos_two_mul' (2*Real.pi/5)
  have hd : 2 * (2*Real.pi/5) = 4*Real.pi/5 := by ring
  rw [hd, cos_two_pi_div_five, cos_four_pi_div_five] at h
  linarith [h]

lemma pair_D : pentFar * pentFar - Real.sin (4*Real.pi/5) * Real.sin (4*Real.pi/5) = pentCos := by
  have h := Real.cos_two_mul' (4*Real.pi/5)
  have hd : 2 * (4*Real.pi/5) = 8*Real.pi/5 := by ring
  rw [hd, cos_four_pi_div_five, cos_eight_pi_div_five] at h
  linarith [h]

lemma norm_xyz_sq (x y z : ℝ) : ‖xyz x y z‖ ^ 2 = x^2 + y^2 + z^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]
  ring

lemma norm_xyz_eq_one (x y z : ℝ) (h : x^2 + y^2 + z^2 = 1) : ‖xyz x y z‖ = 1 := by
  have hsq : ‖xyz x y z‖ ^ 2 = 1 := by rw [norm_xyz_sq, h]
  nlinarith [norm_nonneg (xyz x y z)]

/-! Concrete trig values on the pentagon -/

def θ (i : Fin 5) : ℝ := (i.val : ℝ) * (2*Real.pi/5)

lemma cos_8pi_div_5 : Real.cos (8*Real.pi/5) = pentCos := by
  rw [show 8*Real.pi/5 = 2*Real.pi - 2*Real.pi/5 by ring, Real.cos_two_pi_sub, cos_two_pi_div_five]

lemma cos_12pi_div_5 : Real.cos (12*Real.pi/5) = pentCos := by
  rw [show 12*Real.pi/5 = 2*Real.pi/5 + 2*Real.pi by ring, Real.cos_add_two_pi, cos_two_pi_div_five]

lemma cos_16pi_div_5 : Real.cos (16*Real.pi/5) = pentFar := by
  rw [show 16*Real.pi/5 = 6*Real.pi/5 + 2*Real.pi by ring, Real.cos_add_two_pi, cos_six_pi_div_five]

lemma sin_8pi_div_5 : Real.sin (8*Real.pi/5) = - Real.sin (2*Real.pi/5) := by
  rw [show 8*Real.pi/5 = 2*Real.pi - 2*Real.pi/5 by ring, Real.sin_two_pi_sub]

lemma sin_12pi_div_5 : Real.sin (12*Real.pi/5) = Real.sin (2*Real.pi/5) := by
  rw [show 12*Real.pi/5 = 2*Real.pi/5 + 2*Real.pi by ring, Real.sin_add_two_pi]

lemma sin_16pi_div_5 : Real.sin (16*Real.pi/5) = - Real.sin (4*Real.pi/5) := by
  rw [show 16*Real.pi/5 = 6*Real.pi/5 + 2*Real.pi by ring, Real.sin_add_two_pi, sin_six_pi_div_five]

lemma theta_zero : θ (0 : Fin 5) = 0 := by simp [θ]
lemma theta_one : θ (1 : Fin 5) = 2*Real.pi/5 := by simp [θ]
lemma theta_two : θ (2 : Fin 5) = 4*Real.pi/5 := by simp [θ]; ring
lemma theta_three : θ (3 : Fin 5) = 6*Real.pi/5 := by simp [θ]; ring
lemma theta_four : θ (4 : Fin 5) = 8*Real.pi/5 := by simp [θ]; ring

lemma cos_theta_0 : Real.cos (θ 0) = 1 := by simp [θ]
lemma cos_theta_1 : Real.cos (θ 1) = pentCos := by rw [theta_one, cos_two_pi_div_five]
lemma cos_theta_2 : Real.cos (θ 2) = pentFar := by rw [theta_two, cos_four_pi_div_five]
lemma cos_theta_3 : Real.cos (θ 3) = pentFar := by rw [theta_three, cos_six_pi_div_five]
lemma cos_theta_4 : Real.cos (θ 4) = pentCos := by rw [theta_four, cos_eight_pi_div_five]

lemma sin_theta_0 : Real.sin (θ 0) = 0 := by simp [θ]
lemma sin_theta_1 : Real.sin (θ 1) = Real.sin (2*Real.pi/5) := by rw [theta_one]
lemma sin_theta_2 : Real.sin (θ 2) = Real.sin (4*Real.pi/5) := by rw [theta_two]
lemma sin_theta_3 : Real.sin (θ 3) = -Real.sin (4*Real.pi/5) := by rw [theta_three, sin_six_pi_div_five]
lemma sin_theta_4 : Real.sin (θ 4) = -Real.sin (2*Real.pi/5) := by rw [theta_four, sin_eight_pi_div_five]

lemma cos_two_theta_0 : Real.cos (2*θ 0) = 1 := by simp [θ]
lemma cos_two_theta_1 : Real.cos (2*θ 1) = pentFar := by
  have h : 2*θ (1:Fin 5) = 4*Real.pi/5 := by rw [theta_one]; ring
  rw [h, cos_four_pi_div_five]
lemma cos_two_theta_2 : Real.cos (2*θ 2) = pentCos := by
  have h : 2*θ (2:Fin 5) = 8*Real.pi/5 := by rw [theta_two]; ring
  rw [h, cos_8pi_div_5]
lemma cos_two_theta_3 : Real.cos (2*θ 3) = pentCos := by
  have h : 2*θ (3:Fin 5) = 12*Real.pi/5 := by rw [theta_three]; ring
  rw [h, cos_12pi_div_5]
lemma cos_two_theta_4 : Real.cos (2*θ 4) = pentFar := by
  have h : 2*θ (4:Fin 5) = 16*Real.pi/5 := by rw [theta_four]; ring
  rw [h, cos_16pi_div_5]

lemma sin_two_theta_0 : Real.sin (2*θ 0) = 0 := by simp [θ]
lemma sin_two_theta_1 : Real.sin (2*θ 1) = Real.sin (4*Real.pi/5) := by
  have h : 2*θ (1:Fin 5) = 4*Real.pi/5 := by rw [theta_one]; ring
  rw [h]
lemma sin_two_theta_2 : Real.sin (2*θ 2) = -Real.sin (2*Real.pi/5) := by
  have h : 2*θ (2:Fin 5) = 8*Real.pi/5 := by rw [theta_two]; ring
  rw [h, sin_8pi_div_5]
lemma sin_two_theta_3 : Real.sin (2*θ 3) = Real.sin (2*Real.pi/5) := by
  have h : 2*θ (3:Fin 5) = 12*Real.pi/5 := by rw [theta_three]; ring
  rw [h, sin_12pi_div_5]
lemma sin_two_theta_4 : Real.sin (2*θ 4) = -Real.sin (4*Real.pi/5) := by
  have h : 2*θ (4:Fin 5) = 16*Real.pi/5 := by rw [theta_four]; ring
  rw [h, sin_16pi_div_5]


lemma rpow2_32 : (2:ℝ)^(-(3/2:ℝ)) = Real.sqrt 2 / 4 := by
  rw [Real.sqrt_eq_rpow]
  have h4 : (4:ℝ) = 2^2 := by norm_num
  rw [h4, ← Real.rpow_two (2:ℝ), ← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  norm_num

lemma rpow2_52 : (2:ℝ)^(-(5/2:ℝ)) = Real.sqrt 2 / 8 := by
  rw [Real.sqrt_eq_rpow]
  have h8 : (8:ℝ) = 2^3 := by norm_num
  rw [h8, ← Real.rpow_natCast (2:ℝ) 3, ← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  norm_num

lemma rpow4_32 : (4:ℝ)^(-(3:ℝ)/2) = (1/8:ℝ) := by norm_num [Real.rpow_def_of_pos]
lemma rpow4_52 : (4:ℝ)^(-(5:ℝ)/2) = (1/32:ℝ) := by norm_num [Real.rpow_def_of_pos]

lemma pair_A' : pentFar * pentCos + - -(Real.sin (4*Real.pi/5) * Real.sin (2*Real.pi/5)) = pentCos := by
  have h : pentFar * pentCos + - -(Real.sin (4*Real.pi/5) * Real.sin (2*Real.pi/5)) =
      pentCos * pentFar + Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5) := by ring
  rw [h, pair_A]

lemma pair_B' : pentCos * pentFar + -(Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5)) = pentFar := by
  have h : pentCos * pentFar + -(Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5)) =
      pentCos * pentFar - Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5) := by ring
  rw [h, pair_B]

lemma pair_B'' : pentFar * pentCos + -(Real.sin (4*Real.pi/5) * Real.sin (2*Real.pi/5)) = pentFar := by
  have h : pentFar * pentCos + -(Real.sin (4*Real.pi/5) * Real.sin (2*Real.pi/5)) =
      pentCos * pentFar - Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5) := by ring
  rw [h, pair_B]

lemma pair_C' : pentCos * pentCos + -(Real.sin (2*Real.pi/5) * Real.sin (2*Real.pi/5)) = pentFar := by
  have h : pentCos * pentCos + -(Real.sin (2*Real.pi/5) * Real.sin (2*Real.pi/5)) =
      pentCos * pentCos - Real.sin (2*Real.pi/5) * Real.sin (2*Real.pi/5) := by ring
  rw [h, pair_C]

lemma pair_D' : pentFar * pentFar + -(Real.sin (4*Real.pi/5) * Real.sin (4*Real.pi/5)) = pentCos := by
  have h : pentFar * pentFar + -(Real.sin (4*Real.pi/5) * Real.sin (4*Real.pi/5)) =
      pentFar * pentFar - Real.sin (4*Real.pi/5) * Real.sin (4*Real.pi/5) := by ring
  rw [h, pair_D]

lemma pair_A_comm : pentFar * pentCos + Real.sin (4*Real.pi/5) * Real.sin (2*Real.pi/5) = pentCos := by
  have h : pentFar * pentCos + Real.sin (4*Real.pi/5) * Real.sin (2*Real.pi/5) =
      pentCos * pentFar + Real.sin (2*Real.pi/5) * Real.sin (4*Real.pi/5) := by ring
  rw [h, pair_A]


lemma r5p3 : (Real.sqrt 5)^3 = 5*Real.sqrt 5 := by
  rw [show (Real.sqrt 5)^3 = (Real.sqrt 5)^2 * Real.sqrt 5 by ring, sqrt5_sq]
lemma r5p4 : (Real.sqrt 5)^4 = 25 := by
  rw [show (Real.sqrt 5)^4 = ((Real.sqrt 5)^2)^2 by ring, sqrt5_sq]; norm_num
lemma r5p5 : (Real.sqrt 5)^5 = 25*Real.sqrt 5 := by
  rw [show (Real.sqrt 5)^5 = ((Real.sqrt 5)^2)^2 * Real.sqrt 5 by ring, sqrt5_sq]; norm_num
lemma r5p6 : (Real.sqrt 5)^6 = 125 := by
  rw [show (Real.sqrt 5)^6 = ((Real.sqrt 5)^2)^3 by ring, sqrt5_sq]; norm_num
lemma r5p7 : (Real.sqrt 5)^7 = 125*Real.sqrt 5 := by
  rw [show (Real.sqrt 5)^7 = ((Real.sqrt 5)^2)^3 * Real.sqrt 5 by ring, sqrt5_sq]; norm_num
lemma r5p8 : (Real.sqrt 5)^8 = 625 := by
  rw [show (Real.sqrt 5)^8 = ((Real.sqrt 5)^2)^4 by ring, sqrt5_sq]; norm_num
lemma r5p9 : (Real.sqrt 5)^9 = 625*Real.sqrt 5 := by
  rw [show (Real.sqrt 5)^9 = ((Real.sqrt 5)^2)^4 * Real.sqrt 5 by ring, sqrt5_sq]; norm_num
lemma r5p10 : (Real.sqrt 5)^10 = 3125 := by
  rw [show (Real.sqrt 5)^10 = ((Real.sqrt 5)^2)^5 by ring, sqrt5_sq]; norm_num


lemma sin72_pow4 : (Real.sin (2*Real.pi/5))^4 = ((5 + Real.sqrt 5)/8)^2 := by
  calc _ = ((Real.sin (2*Real.pi/5))^2)^2 := by ring
    _ = _ := by rw [sin_sq72]
lemma sin72_pow6 : (Real.sin (2*Real.pi/5))^6 = ((5 + Real.sqrt 5)/8)^3 := by
  calc _ = ((Real.sin (2*Real.pi/5))^2)^3 := by ring
    _ = _ := by rw [sin_sq72]
lemma sin72_pow8 : (Real.sin (2*Real.pi/5))^8 = ((5 + Real.sqrt 5)/8)^4 := by
  calc _ = ((Real.sin (2*Real.pi/5))^2)^4 := by ring
    _ = _ := by rw [sin_sq72]
lemma sin72_pow10 : (Real.sin (2*Real.pi/5))^10 = ((5 + Real.sqrt 5)/8)^5 := by
  calc _ = ((Real.sin (2*Real.pi/5))^2)^5 := by ring
    _ = _ := by rw [sin_sq72]
lemma sin72_pow12 : (Real.sin (2*Real.pi/5))^12 = ((5 + Real.sqrt 5)/8)^6 := by
  calc _ = ((Real.sin (2*Real.pi/5))^2)^6 := by ring
    _ = _ := by rw [sin_sq72]


lemma sin72_pow3 : (Real.sin (2*Real.pi/5))^3 = Real.sin (2*Real.pi/5) * ((5 + Real.sqrt 5)/8) := by
  rw [show (Real.sin (2*Real.pi/5))^3 = Real.sin (2*Real.pi/5) * (Real.sin (2*Real.pi/5))^2 by ring, sin_sq72]
lemma sin72_pow5 : (Real.sin (2*Real.pi/5))^5 = Real.sin (2*Real.pi/5) * ((5 + Real.sqrt 5)/8)^2 := by
  rw [show (Real.sin (2*Real.pi/5))^5 = Real.sin (2*Real.pi/5) * ((Real.sin (2*Real.pi/5))^2)^2 by ring, sin_sq72]
lemma sin72_pow7 : (Real.sin (2*Real.pi/5))^7 = Real.sin (2*Real.pi/5) * ((5 + Real.sqrt 5)/8)^3 := by
  rw [show (Real.sin (2*Real.pi/5))^7 = Real.sin (2*Real.pi/5) * ((Real.sin (2*Real.pi/5))^2)^3 by ring, sin_sq72]
lemma sin72_pow9 : (Real.sin (2*Real.pi/5))^9 = Real.sin (2*Real.pi/5) * ((5 + Real.sqrt 5)/8)^4 := by
  rw [show (Real.sin (2*Real.pi/5))^9 = Real.sin (2*Real.pi/5) * ((Real.sin (2*Real.pi/5))^2)^4 by ring, sin_sq72]
lemma sin72_pow11 : (Real.sin (2*Real.pi/5))^11 = Real.sin (2*Real.pi/5) * ((5 + Real.sqrt 5)/8)^5 := by
  rw [show (Real.sin (2*Real.pi/5))^11 = Real.sin (2*Real.pi/5) * ((Real.sin (2*Real.pi/5))^2)^5 by ring, sin_sq72]


lemma sin_norm_eq : Real.sin (Real.pi * (2/5)) = Real.sin (2*Real.pi/5) := by ring_nf
lemma sin4_norm_eq : Real.sin (Real.pi * (4/5)) = ((Real.sqrt 5 - 1)/2) * Real.sin (Real.pi * (2/5)) := by
  rw [show Real.pi * (4/5) = 4*Real.pi/5 by ring, sin_four_eq]
  rw [show Real.pi * (2/5) = 2*Real.pi/5 by ring]
lemma sin_norm_sq : (Real.sin (Real.pi * (2/5)))^2 = (5 + Real.sqrt 5)/8 := by
  rw [sin_norm_eq, sin_sq72]
lemma sin_norm_pow3 : (Real.sin (Real.pi * (2/5)))^3 = Real.sin (Real.pi * (2/5)) * ((5 + Real.sqrt 5)/8) := by
  rw [sin_norm_eq]; exact sin72_pow3
lemma sin_norm_pow4 : (Real.sin (Real.pi * (2/5)))^4 = ((5 + Real.sqrt 5)/8)^2 := by
  rw [sin_norm_eq]; exact sin72_pow4
lemma sin_norm_pow5 : (Real.sin (Real.pi * (2/5)))^5 = Real.sin (Real.pi * (2/5)) * ((5 + Real.sqrt 5)/8)^2 := by
  rw [sin_norm_eq]; exact sin72_pow5
lemma sin_norm_pow6 : (Real.sin (Real.pi * (2/5)))^6 = ((5 + Real.sqrt 5)/8)^3 := by
  rw [sin_norm_eq]; exact sin72_pow6
lemma sin_norm_pow7 : (Real.sin (Real.pi * (2/5)))^7 = Real.sin (Real.pi * (2/5)) * ((5 + Real.sqrt 5)/8)^3 := by
  rw [sin_norm_eq]; exact sin72_pow7
lemma sin_norm_pow8 : (Real.sin (Real.pi * (2/5)))^8 = ((5 + Real.sqrt 5)/8)^4 := by
  rw [sin_norm_eq]; exact sin72_pow8
lemma sin_norm_pow9 : (Real.sin (Real.pi * (2/5)))^9 = Real.sin (Real.pi * (2/5)) * ((5 + Real.sqrt 5)/8)^4 := by
  rw [sin_norm_eq]; exact sin72_pow9
lemma sin_norm_pow10 : (Real.sin (Real.pi * (2/5)))^10 = ((5 + Real.sqrt 5)/8)^5 := by
  rw [sin_norm_eq]; exact sin72_pow10
lemma sin_norm_pow11 : (Real.sin (Real.pi * (2/5)))^11 = Real.sin (Real.pi * (2/5)) * ((5 + Real.sqrt 5)/8)^5 := by
  rw [sin_norm_eq]; exact sin72_pow11
lemma sin_norm_pow12 : (Real.sin (Real.pi * (2/5)))^12 = ((5 + Real.sqrt 5)/8)^6 := by
  rw [sin_norm_eq]; exact sin72_pow12

end Sphere.Proofs.M609Aux






/- Consolidated from SphereWork/M609/Basis.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Sphere
open Sphere.Tasks

namespace Sphere.Proofs.M609Aux

def mkB (p0 p1 : E) (f : Fin 5 → E) : Points 7 :=
  ![p0, p1, f 0, f 1, f 2, f 3, f 4]

def eqDir (i : Fin 5) : E := xyz (Real.cos (θ i)) (Real.sin (θ i)) 0
def eqZ (i : Fin 5) (h : ℝ) : E := xyz 0 0 h
def eqPerp (i : Fin 5) (a : ℝ) : E :=
  xyz (-a * Real.sin (θ i)) (a * Real.cos (θ i)) 0

def B0 : Points 7 := mkB 0 0 fun i => eqZ i (Real.cos (2*θ i))
def B1 : Points 7 := mkB 0 0 fun i => eqZ i (Real.sin (2*θ i))
def B2 : Points 7 := mkB 0 0 fun i => eqZ i 1
def B3 : Points 7 := mkB (xyz (5/4) 0 0) (xyz (-5/4) 0 0) fun i => eqZ i (Real.cos (θ i))
def B4 : Points 7 := mkB (xyz 0 (5/4) 0) (xyz 0 (-5/4) 0) fun i => eqZ i (Real.sin (θ i))
def B5 : Points 7 := mkB 0 0 fun i => eqPerp i (Real.sin (θ i))
def B6 : Points 7 := mkB 0 0 fun i => eqPerp i (Real.sin (2*θ i))
def B7 : Points 7 := mkB 0 0 fun i => eqPerp i (Real.cos (θ i))
def B8 : Points 7 := mkB 0 0 fun i => eqPerp i (Real.cos (2*θ i))
def B9 : Points 7 := mkB (xyz 1 0 0) (xyz 1 0 0) fun _ => 0
def B10 : Points 7 := mkB (xyz 0 1 0) (xyz 0 1 0) fun _ => 0

def Bfun : Fin 11 → Points 7
  | 0 => B0 | 1 => B1 | 2 => B2 | 3 => B3 | 4 => B4 | 5 => B5
  | 6 => B6 | 7 => B7 | 8 => B8 | 9 => B9 | 10 => B10
  | _ => 0

end Sphere.Proofs.M609Aux

/- Consolidated from SphereWork/M609/Derivvals.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Sphere
open Sphere.Tasks
open Sphere.Proofs.M609Aux

namespace Sphere.Proofs.M609Aux

lemma d1_pos : 0 < 2 - 2*pentCos := by linarith [pentCos_lt_one]
lemma d2_pos : 0 < 2 - 2*pentFar := by linarith [pentFar_lt_one]

lemma sqrt5_gt_one : 1 < Real.sqrt 5 := by
  have h := sqrt5_sq
  have hpos := sqrt5_pos
  nlinarith

lemma sqrt_d1 : Real.sqrt (2 - 2*pentCos) = (Real.sqrt 5 - 1) * Real.sin (2*Real.pi/5) := by
  have hs := sin_two_pi_div_five_pos
  have h5 := sqrt5_gt_one
  have hy : 0 ≤ (Real.sqrt 5 - 1) * Real.sin (2*Real.pi/5) := mul_nonneg (by linarith) hs.le
  rw [Real.sqrt_eq_iff_eq_sq (by linarith [pentCos_lt_one]) hy]
  unfold pentCos
  have hsq := sin_sq72
  have h5sq := sqrt5_sq
  nlinarith

lemma sqrt_d2 : Real.sqrt (2 - 2*pentFar) = 2 * Real.sin (2*Real.pi/5) := by
  have hs := sin_two_pi_div_five_pos
  have hy : 0 ≤ 2 * Real.sin (2*Real.pi/5) := by positivity
  rw [Real.sqrt_eq_iff_eq_sq (by linarith [pentFar_lt_one]) hy]
  unfold pentFar
  have hsq := sin_sq72
  nlinarith

lemma rpow_neg_three_halves (d : ℝ) (hd : 0 ≤ d) :
    d ^ (-(3/2:ℝ)) = (Real.sqrt d) ^ (-(3:ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd]
  norm_num

lemma rpow_neg_five_halves (d : ℝ) (hd : 0 ≤ d) :
    d ^ (-(5/2:ℝ)) = (Real.sqrt d) ^ (-(5:ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd]
  norm_num

lemma rpow_neg_half (d : ℝ) (hd : 0 ≤ d) :
    d ^ (-(1/2:ℝ)) = (Real.sqrt d)⁻¹ := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hd]

lemma inv_cube_eq (A : ℝ) (hA : 0 < A) : A ^ (-(3:ℝ)) = A⁻¹ ^ 3 := by
  rw [show (-(3:ℝ)) = -(3:ℝ) by rfl, Real.rpow_neg hA.le]
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp

lemma inv_fifth_eq (A : ℝ) (hA : 0 < A) : A ^ (-(5:ℝ)) = A⁻¹ ^ 5 := by
  rw [show (-(5:ℝ)) = -(5:ℝ) by rfl, Real.rpow_neg hA.le]
  rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp

-- derivative values at the four inner-product values

lemma deriv1_neg1 : deriv (rieszFamily 1) (-1) = (1/8:ℝ) := by
  rw [deriv_rieszFamily_one (-1) (by norm_num)]
  norm_num [Real.rpow_def_of_pos]

lemma deriv1_zero : deriv (rieszFamily 1) 0 = Real.sqrt 2 / 4 := by
  rw [deriv_rieszFamily_one 0 (by norm_num)]
  simpa [show (-(3:ℝ)/2) = -(3/2:ℝ) by norm_num] using rpow2_32

lemma deriv1_c1 : deriv (rieszFamily 1) pentCos =
    (1/5 + (1/5)*Real.sqrt 5) * Real.sin (2*Real.pi/5) := by
  rw [deriv_rieszFamily_one _ (by linarith [pentCos_lt_one])]
  have hd : 2 - 2*pentCos = 2 - 2*pentCos := rfl
  rw [show (-(3:ℝ)/2) = -(3/2:ℝ) by norm_num, rpow_neg_three_halves _ d1_pos.le, sqrt_d1]
  have hs := sin_two_pi_div_five_pos
  have h5 := sqrt5_gt_one
  have hA : 0 < (Real.sqrt 5 - 1) * Real.sin (2*Real.pi/5) := mul_pos (by linarith) hs
  rw [inv_cube_eq _ hA]
  have hsq := sin_sq72
  have h5sq := sqrt5_sq
  have hs4 : (Real.sin (2*Real.pi/5))^4 = ((5 + Real.sqrt 5)/8)^2 := by
    calc (Real.sin (2*Real.pi/5))^4 = ((Real.sin (2*Real.pi/5))^2)^2 := by ring
      _ = _ := by rw [hsq]
  field_simp
  ring_nf
  have harg : Real.pi * (2/5) = 2*Real.pi/5 := by ring
  rw [harg]
  simp only [sin_sq72, sin72_pow4, sin72_pow6, sin72_pow8, sin72_pow10, sin72_pow12]
  ring_nf
  simp only [sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  ring


lemma deriv1_c2 : deriv (rieszFamily 1) pentFar =
    (3/5 - (1/5)*Real.sqrt 5) * Real.sin (2*Real.pi/5) := by
  rw [deriv_rieszFamily_one _ (by linarith [pentFar_lt_one])]
  rw [show (-(3:ℝ)/2) = -(3/2:ℝ) by norm_num, rpow_neg_three_halves _ d2_pos.le, sqrt_d2]
  have hs := sin_two_pi_div_five_pos
  have hA : 0 < 2 * Real.sin (2*Real.pi/5) := by positivity
  rw [inv_cube_eq _ hA]
  have hsq := sin_sq72
  have h5sq := sqrt5_sq
  have hs4 : (Real.sin (2*Real.pi/5))^4 = ((5 + Real.sqrt 5)/8)^2 := by
    calc (Real.sin (2*Real.pi/5))^4 = ((Real.sin (2*Real.pi/5))^2)^2 := by ring
      _ = _ := by rw [hsq]
  field_simp
  ring_nf
  have harg : Real.pi * (2/5) = 2*Real.pi/5 := by ring
  rw [harg]
  simp only [sin_sq72, sin72_pow4, sin72_pow6, sin72_pow8, sin72_pow10, sin72_pow12]
  ring_nf
  simp only [sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  ring

lemma d2_neg1 : iteratedDeriv 2 (rieszFamily 1) (-1) = (3/32:ℝ) := by
  rw [iteratedDeriv2_rieszFamily_one (-1) (by norm_num)]
  norm_num [Real.rpow_def_of_pos]

lemma d2_zero : iteratedDeriv 2 (rieszFamily 1) 0 = 3*Real.sqrt 2 / 8 := by
  rw [iteratedDeriv2_rieszFamily_one 0 (by norm_num)]
  have h2 : (2 - 2*0:ℝ) = 2 := by norm_num
  rw [h2]
  have h : (2:ℝ)^(-(5:ℝ)/2) = Real.sqrt 2 / 8 := by
    simpa [show (-(5:ℝ)/2) = -(5/2:ℝ) by norm_num] using rpow2_52
  rw [h]; ring

lemma d2_c1 : iteratedDeriv 2 (rieszFamily 1) pentCos =
    (3/5 + (9/25)*Real.sqrt 5) * Real.sin (2*Real.pi/5) := by
  rw [iteratedDeriv2_rieszFamily_one _ (by linarith [pentCos_lt_one])]
  rw [show (-(5:ℝ)/2) = -(5/2:ℝ) by norm_num, rpow_neg_five_halves _ d1_pos.le, sqrt_d1]
  have hs := sin_two_pi_div_five_pos
  have h5 := sqrt5_gt_one
  have hA : 0 < (Real.sqrt 5 - 1) * Real.sin (2*Real.pi/5) := mul_pos (by linarith) hs
  rw [inv_fifth_eq _ hA]
  have hsq := sin_sq72
  have h5sq := sqrt5_sq
  field_simp
  ring_nf
  have harg : Real.pi * (2/5) = 2*Real.pi/5 := by ring
  rw [harg]
  simp only [sin_sq72, sin72_pow4, sin72_pow6, sin72_pow8, sin72_pow10, sin72_pow12]
  ring_nf
  simp only [sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  ring

lemma d2_c2 : iteratedDeriv 2 (rieszFamily 1) pentFar =
    (6/5 - (12/25)*Real.sqrt 5) * Real.sin (2*Real.pi/5) := by
  rw [iteratedDeriv2_rieszFamily_one _ (by linarith [pentFar_lt_one])]
  rw [show (-(5:ℝ)/2) = -(5/2:ℝ) by norm_num, rpow_neg_five_halves _ d2_pos.le, sqrt_d2]
  have hs := sin_two_pi_div_five_pos
  have hA : 0 < 2 * Real.sin (2*Real.pi/5) := by positivity
  rw [inv_fifth_eq _ hA]
  have hsq := sin_sq72
  have h5sq := sqrt5_sq
  field_simp
  ring_nf
  have harg : Real.pi * (2/5) = 2*Real.pi/5 := by ring
  rw [harg]
  simp only [sin_sq72, sin72_pow4, sin72_pow6, sin72_pow8, sin72_pow10, sin72_pow12]
  ring_nf
  simp only [sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  ring

end Sphere.Proofs.M609Aux


/- Consolidated from SphereWork/M609/Hess.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Sphere
open Sphere.Tasks

namespace Sphere.Proofs.M609Aux

def hessBilin {n : ℕ} (f : ℝ → ℝ) (X U V : Points n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
    (iteratedDeriv 2 f ⟪X i, X j⟫ * edgeD X U i j * edgeD X V i j +
      deriv f ⟪X i, X j⟫ *
        (⟪U i, V j⟫ + ⟪V i, U j⟫ - ⟪X i, X j⟫ * (⟪U i, V i⟫ + ⟪U j, V j⟫)))

lemma hessBilin_diag {n : ℕ} (f : ℝ → ℝ) (X U : Points n) :
    hessBilin f X U U = secondVar f X U := by
  unfold hessBilin secondVar edgeD
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [real_inner_self_eq_norm_sq]
  ring

lemma hessBilin_zero_left {n : ℕ} (f : ℝ → ℝ) (X V : Points n) :
    hessBilin f X 0 V = 0 := by
  unfold hessBilin edgeD
  simp

lemma hessBilin_zero_right {n : ℕ} (f : ℝ → ℝ) (X U : Points n) :
    hessBilin f X U 0 = 0 := by
  unfold hessBilin edgeD
  simp

lemma hessBilin_add_left {n : ℕ} (f : ℝ → ℝ) (X U1 U2 V : Points n) :
    hessBilin f X (U1 + U2) V = hessBilin f X U1 V + hessBilin f X U2 V := by
  unfold hessBilin edgeD
  simp only [Pi.add_apply, inner_add_left, inner_add_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma hessBilin_add_right {n : ℕ} (f : ℝ → ℝ) (X U V1 V2 : Points n) :
    hessBilin f X U (V1 + V2) = hessBilin f X U V1 + hessBilin f X U V2 := by
  unfold hessBilin edgeD
  simp only [Pi.add_apply, inner_add_left, inner_add_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma hessBilin_smul_left {n : ℕ} (f : ℝ → ℝ) (X U V : Points n) (c : ℝ) :
    hessBilin f X (c • U) V = c * hessBilin f X U V := by
  unfold hessBilin edgeD
  simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma hessBilin_smul_right {n : ℕ} (f : ℝ → ℝ) (X U V : Points n) (c : ℝ) :
    hessBilin f X U (c • V) = c * hessBilin f X U V := by
  unfold hessBilin edgeD
  simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma hessBilin_comm {n : ℕ} (f : ℝ → ℝ) (X U V : Points n) :
    hessBilin f X U V = hessBilin f X V U := by
  unfold hessBilin edgeD
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [real_inner_comm (V i) (U i), real_inner_comm (V j) (U j)]
  ring
end Sphere.Proofs.M609Aux

/- Consolidated from SphereWork/M609/Entries.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Sphere
open Sphere.Tasks

namespace Sphere.Proofs.M609Aux

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

lemma hessB_0_0 : hessBilin (rieszFamily 1) bipyramid B0 B0 = 15/8*Real.sqrt 2 - 5*Real.sin (2*Real.pi/5) + Real.sqrt 5*Real.sin (2*Real.pi/5) := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_0_1 : hessBilin (rieszFamily 1) bipyramid B0 B1 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_0_2 : hessBilin (rieszFamily 1) bipyramid B0 B2 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_0_3 : hessBilin (rieszFamily 1) bipyramid B0 B3 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_0_4 : hessBilin (rieszFamily 1) bipyramid B0 B4 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_0_5 : hessBilin (rieszFamily 1) bipyramid B0 B5 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_0_6 : hessBilin (rieszFamily 1) bipyramid B0 B6 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_0_7 : hessBilin (rieszFamily 1) bipyramid B0 B7 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_0_8 : hessBilin (rieszFamily 1) bipyramid B0 B8 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_0_9 : hessBilin (rieszFamily 1) bipyramid B0 B9 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_0_10 : hessBilin (rieszFamily 1) bipyramid B0 B10 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_1_1 : hessBilin (rieszFamily 1) bipyramid B1 B1 = 15/8*Real.sqrt 2 - 5*Real.sin (2*Real.pi/5) + Real.sqrt 5*Real.sin (2*Real.pi/5) := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_1_2 : hessBilin (rieszFamily 1) bipyramid B1 B2 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_1_3 : hessBilin (rieszFamily 1) bipyramid B1 B3 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_1_4 : hessBilin (rieszFamily 1) bipyramid B1 B4 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_1_5 : hessBilin (rieszFamily 1) bipyramid B1 B5 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_1_6 : hessBilin (rieszFamily 1) bipyramid B1 B6 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_1_7 : hessBilin (rieszFamily 1) bipyramid B1 B7 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_1_8 : hessBilin (rieszFamily 1) bipyramid B1 B8 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_1_9 : hessBilin (rieszFamily 1) bipyramid B1 B9 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_1_10 : hessBilin (rieszFamily 1) bipyramid B1 B10 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_2_2 : hessBilin (rieszFamily 1) bipyramid B2 B2 = 15/4*Real.sqrt 2 + 5*Real.sin (2*Real.pi/5) + Real.sqrt 5*Real.sin (2*Real.pi/5) := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_2_3 : hessBilin (rieszFamily 1) bipyramid B2 B3 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_2_4 : hessBilin (rieszFamily 1) bipyramid B2 B4 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_2_5 : hessBilin (rieszFamily 1) bipyramid B2 B5 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_2_6 : hessBilin (rieszFamily 1) bipyramid B2 B6 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_2_7 : hessBilin (rieszFamily 1) bipyramid B2 B7 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_2_8 : hessBilin (rieszFamily 1) bipyramid B2 B8 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_2_9 : hessBilin (rieszFamily 1) bipyramid B2 B9 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_2_10 : hessBilin (rieszFamily 1) bipyramid B2 B10 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_3_3 : hessBilin (rieszFamily 1) bipyramid B3 B3 = 1215/128*Real.sqrt 2 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_3_4 : hessBilin (rieszFamily 1) bipyramid B3 B4 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_3_5 : hessBilin (rieszFamily 1) bipyramid B3 B5 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_3_6 : hessBilin (rieszFamily 1) bipyramid B3 B6 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_3_7 : hessBilin (rieszFamily 1) bipyramid B3 B7 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_3_8 : hessBilin (rieszFamily 1) bipyramid B3 B8 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_3_9 : hessBilin (rieszFamily 1) bipyramid B3 B9 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_3_10 : hessBilin (rieszFamily 1) bipyramid B3 B10 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_4_4 : hessBilin (rieszFamily 1) bipyramid B4 B4 = 1215/128*Real.sqrt 2 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_4_5 : hessBilin (rieszFamily 1) bipyramid B4 B5 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_4_6 : hessBilin (rieszFamily 1) bipyramid B4 B6 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_4_7 : hessBilin (rieszFamily 1) bipyramid B4 B7 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_4_8 : hessBilin (rieszFamily 1) bipyramid B4 B8 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_4_9 : hessBilin (rieszFamily 1) bipyramid B4 B9 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_4_10 : hessBilin (rieszFamily 1) bipyramid B4 B10 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_5_5 : hessBilin (rieszFamily 1) bipyramid B5 B5 = 35/8*Real.sin (2*Real.pi/5) + 3/8*Real.sqrt 5*Real.sin (2*Real.pi/5) := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_5_6 : hessBilin (rieszFamily 1) bipyramid B5 B6 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_5_7 : hessBilin (rieszFamily 1) bipyramid B5 B7 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_5_8 : hessBilin (rieszFamily 1) bipyramid B5 B8 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_5_9 : hessBilin (rieszFamily 1) bipyramid B5 B9 = -5/4*Real.sqrt 2 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_5_10 : hessBilin (rieszFamily 1) bipyramid B5 B10 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_6_6 : hessBilin (rieszFamily 1) bipyramid B6 B6 = 25/2*Real.sin (2*Real.pi/5) - Real.sqrt 5*Real.sin (2*Real.pi/5) := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_6_7 : hessBilin (rieszFamily 1) bipyramid B6 B7 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_6_8 : hessBilin (rieszFamily 1) bipyramid B6 B8 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_6_9 : hessBilin (rieszFamily 1) bipyramid B6 B9 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_6_10 : hessBilin (rieszFamily 1) bipyramid B6 B10 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_7_7 : hessBilin (rieszFamily 1) bipyramid B7 B7 = 35/8*Real.sin (2*Real.pi/5) + 3/8*Real.sqrt 5*Real.sin (2*Real.pi/5) := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_7_8 : hessBilin (rieszFamily 1) bipyramid B7 B8 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_7_9 : hessBilin (rieszFamily 1) bipyramid B7 B9 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_7_10 : hessBilin (rieszFamily 1) bipyramid B7 B10 = 5/4*Real.sqrt 2 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_8_8 : hessBilin (rieszFamily 1) bipyramid B8 B8 = 25/2*Real.sin (2*Real.pi/5) - Real.sqrt 5*Real.sin (2*Real.pi/5) := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_8_9 : hessBilin (rieszFamily 1) bipyramid B8 B9 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_8_10 : hessBilin (rieszFamily 1) bipyramid B8 B10 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_9_9 : hessBilin (rieszFamily 1) bipyramid B9 B9 = 1/2 + 15/8*Real.sqrt 2 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_9_10 : hessBilin (rieszFamily 1) bipyramid B9 B10 = 0 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

lemma hessB_10_10 : hessBilin (rieszFamily 1) bipyramid B10 B10 = 1/2 + 15/8*Real.sqrt 2 := by
  unfold hessBilin
  simp only [Finset.sum_filter, Fin.sum_univ_seven, Fin.lt_def]
  simp only [bip_eq_explicit, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10,
    mkB, bipExplicit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  try simp only [eqZ, eqPerp, eqDir, cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
    sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
    cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
    sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4]
  simp [inner_xyz, edgeD, norm_xyz_sq, pair_A, pair_A', pair_A_comm, pair_B, pair_B', pair_B'',
    pair_C, pair_C', pair_D, pair_D', sqrt5_sq]
  try simp only [deriv1_neg1, deriv1_zero, deriv1_c1, deriv1_c2,
    d2_neg1, d2_zero, d2_c1, d2_c2]
  try ring_nf
  try rw [sin4_norm_eq]
  try ring_nf
  try simp only [sin_norm_sq, sin_norm_pow3, sin_norm_pow4, sin_norm_pow5, sin_norm_pow6,
    sin_norm_pow7, sin_norm_pow8, sin_norm_pow9, sin_norm_pow10, sin_norm_pow11, sin_norm_pow12]
  try unfold pentCos pentFar
  try ring_nf
  try simp only [sqrt2_sq, sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9, r5p10]
  try ring

end Sphere.Proofs.M609Aux

/- Consolidated from SphereWork/M609/Mat.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Sphere
open Sphere.Tasks
namespace Sphere.Proofs.M609Aux

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def Hmat (i j : Fin 11) : ℝ :=
  if i = j then
    match i.val with
    | 0 => 15/8*Real.sqrt 2 - 5*Real.sin (2*Real.pi/5) + Real.sqrt 5*Real.sin (2*Real.pi/5)
    | 1 => 15/8*Real.sqrt 2 - 5*Real.sin (2*Real.pi/5) + Real.sqrt 5*Real.sin (2*Real.pi/5)
    | 2 => 15/4*Real.sqrt 2 + 5*Real.sin (2*Real.pi/5) + Real.sqrt 5*Real.sin (2*Real.pi/5)
    | 3 => 1215/128*Real.sqrt 2
    | 4 => 1215/128*Real.sqrt 2
    | 5 => 35/8*Real.sin (2*Real.pi/5) + 3/8*Real.sqrt 5*Real.sin (2*Real.pi/5)
    | 6 => 25/2*Real.sin (2*Real.pi/5) - Real.sqrt 5*Real.sin (2*Real.pi/5)
    | 7 => 35/8*Real.sin (2*Real.pi/5) + 3/8*Real.sqrt 5*Real.sin (2*Real.pi/5)
    | 8 => 25/2*Real.sin (2*Real.pi/5) - Real.sqrt 5*Real.sin (2*Real.pi/5)
    | 9 => 1/2 + 15/8*Real.sqrt 2
    | _ => 1/2 + 15/8*Real.sqrt 2
  else if (i.val = 5 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 5) then -5/4*Real.sqrt 2
  else if (i.val = 7 ∧ j.val = 10) ∨ (i.val = 10 ∧ j.val = 7) then 5/4*Real.sqrt 2
  else 0

lemma hessBfun_0_0 : hessBilin (rieszFamily 1) bipyramid (Bfun 0) (Bfun 0) = 15/8*Real.sqrt 2 - 5*Real.sin (2*Real.pi/5) + Real.sqrt 5*Real.sin (2*Real.pi/5) := by simpa [Bfun] using hessB_0_0
lemma hessBfun_0_1 : hessBilin (rieszFamily 1) bipyramid (Bfun 0) (Bfun 1) = 0 := by simpa [Bfun] using hessB_0_1
lemma hessBfun_0_2 : hessBilin (rieszFamily 1) bipyramid (Bfun 0) (Bfun 2) = 0 := by simpa [Bfun] using hessB_0_2
lemma hessBfun_0_3 : hessBilin (rieszFamily 1) bipyramid (Bfun 0) (Bfun 3) = 0 := by simpa [Bfun] using hessB_0_3
lemma hessBfun_0_4 : hessBilin (rieszFamily 1) bipyramid (Bfun 0) (Bfun 4) = 0 := by simpa [Bfun] using hessB_0_4
lemma hessBfun_0_5 : hessBilin (rieszFamily 1) bipyramid (Bfun 0) (Bfun 5) = 0 := by simpa [Bfun] using hessB_0_5
lemma hessBfun_0_6 : hessBilin (rieszFamily 1) bipyramid (Bfun 0) (Bfun 6) = 0 := by simpa [Bfun] using hessB_0_6
lemma hessBfun_0_7 : hessBilin (rieszFamily 1) bipyramid (Bfun 0) (Bfun 7) = 0 := by simpa [Bfun] using hessB_0_7
lemma hessBfun_0_8 : hessBilin (rieszFamily 1) bipyramid (Bfun 0) (Bfun 8) = 0 := by simpa [Bfun] using hessB_0_8
lemma hessBfun_0_9 : hessBilin (rieszFamily 1) bipyramid (Bfun 0) (Bfun 9) = 0 := by simpa [Bfun] using hessB_0_9
lemma hessBfun_0_10 : hessBilin (rieszFamily 1) bipyramid (Bfun 0) (Bfun 10) = 0 := by simpa [Bfun] using hessB_0_10
lemma hessBfun_1_0 : hessBilin (rieszFamily 1) bipyramid (Bfun 1) (Bfun 0) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_0_1
lemma hessBfun_1_1 : hessBilin (rieszFamily 1) bipyramid (Bfun 1) (Bfun 1) = 15/8*Real.sqrt 2 - 5*Real.sin (2*Real.pi/5) + Real.sqrt 5*Real.sin (2*Real.pi/5) := by simpa [Bfun] using hessB_1_1
lemma hessBfun_1_2 : hessBilin (rieszFamily 1) bipyramid (Bfun 1) (Bfun 2) = 0 := by simpa [Bfun] using hessB_1_2
lemma hessBfun_1_3 : hessBilin (rieszFamily 1) bipyramid (Bfun 1) (Bfun 3) = 0 := by simpa [Bfun] using hessB_1_3
lemma hessBfun_1_4 : hessBilin (rieszFamily 1) bipyramid (Bfun 1) (Bfun 4) = 0 := by simpa [Bfun] using hessB_1_4
lemma hessBfun_1_5 : hessBilin (rieszFamily 1) bipyramid (Bfun 1) (Bfun 5) = 0 := by simpa [Bfun] using hessB_1_5
lemma hessBfun_1_6 : hessBilin (rieszFamily 1) bipyramid (Bfun 1) (Bfun 6) = 0 := by simpa [Bfun] using hessB_1_6
lemma hessBfun_1_7 : hessBilin (rieszFamily 1) bipyramid (Bfun 1) (Bfun 7) = 0 := by simpa [Bfun] using hessB_1_7
lemma hessBfun_1_8 : hessBilin (rieszFamily 1) bipyramid (Bfun 1) (Bfun 8) = 0 := by simpa [Bfun] using hessB_1_8
lemma hessBfun_1_9 : hessBilin (rieszFamily 1) bipyramid (Bfun 1) (Bfun 9) = 0 := by simpa [Bfun] using hessB_1_9
lemma hessBfun_1_10 : hessBilin (rieszFamily 1) bipyramid (Bfun 1) (Bfun 10) = 0 := by simpa [Bfun] using hessB_1_10
lemma hessBfun_2_0 : hessBilin (rieszFamily 1) bipyramid (Bfun 2) (Bfun 0) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_0_2
lemma hessBfun_2_1 : hessBilin (rieszFamily 1) bipyramid (Bfun 2) (Bfun 1) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_1_2
lemma hessBfun_2_2 : hessBilin (rieszFamily 1) bipyramid (Bfun 2) (Bfun 2) = 15/4*Real.sqrt 2 + 5*Real.sin (2*Real.pi/5) + Real.sqrt 5*Real.sin (2*Real.pi/5) := by simpa [Bfun] using hessB_2_2
lemma hessBfun_2_3 : hessBilin (rieszFamily 1) bipyramid (Bfun 2) (Bfun 3) = 0 := by simpa [Bfun] using hessB_2_3
lemma hessBfun_2_4 : hessBilin (rieszFamily 1) bipyramid (Bfun 2) (Bfun 4) = 0 := by simpa [Bfun] using hessB_2_4
lemma hessBfun_2_5 : hessBilin (rieszFamily 1) bipyramid (Bfun 2) (Bfun 5) = 0 := by simpa [Bfun] using hessB_2_5
lemma hessBfun_2_6 : hessBilin (rieszFamily 1) bipyramid (Bfun 2) (Bfun 6) = 0 := by simpa [Bfun] using hessB_2_6
lemma hessBfun_2_7 : hessBilin (rieszFamily 1) bipyramid (Bfun 2) (Bfun 7) = 0 := by simpa [Bfun] using hessB_2_7
lemma hessBfun_2_8 : hessBilin (rieszFamily 1) bipyramid (Bfun 2) (Bfun 8) = 0 := by simpa [Bfun] using hessB_2_8
lemma hessBfun_2_9 : hessBilin (rieszFamily 1) bipyramid (Bfun 2) (Bfun 9) = 0 := by simpa [Bfun] using hessB_2_9
lemma hessBfun_2_10 : hessBilin (rieszFamily 1) bipyramid (Bfun 2) (Bfun 10) = 0 := by simpa [Bfun] using hessB_2_10
lemma hessBfun_3_0 : hessBilin (rieszFamily 1) bipyramid (Bfun 3) (Bfun 0) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_0_3
lemma hessBfun_3_1 : hessBilin (rieszFamily 1) bipyramid (Bfun 3) (Bfun 1) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_1_3
lemma hessBfun_3_2 : hessBilin (rieszFamily 1) bipyramid (Bfun 3) (Bfun 2) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_2_3
lemma hessBfun_3_3 : hessBilin (rieszFamily 1) bipyramid (Bfun 3) (Bfun 3) = 1215/128*Real.sqrt 2 := by simpa [Bfun] using hessB_3_3
lemma hessBfun_3_4 : hessBilin (rieszFamily 1) bipyramid (Bfun 3) (Bfun 4) = 0 := by simpa [Bfun] using hessB_3_4
lemma hessBfun_3_5 : hessBilin (rieszFamily 1) bipyramid (Bfun 3) (Bfun 5) = 0 := by simpa [Bfun] using hessB_3_5
lemma hessBfun_3_6 : hessBilin (rieszFamily 1) bipyramid (Bfun 3) (Bfun 6) = 0 := by simpa [Bfun] using hessB_3_6
lemma hessBfun_3_7 : hessBilin (rieszFamily 1) bipyramid (Bfun 3) (Bfun 7) = 0 := by simpa [Bfun] using hessB_3_7
lemma hessBfun_3_8 : hessBilin (rieszFamily 1) bipyramid (Bfun 3) (Bfun 8) = 0 := by simpa [Bfun] using hessB_3_8
lemma hessBfun_3_9 : hessBilin (rieszFamily 1) bipyramid (Bfun 3) (Bfun 9) = 0 := by simpa [Bfun] using hessB_3_9
lemma hessBfun_3_10 : hessBilin (rieszFamily 1) bipyramid (Bfun 3) (Bfun 10) = 0 := by simpa [Bfun] using hessB_3_10
lemma hessBfun_4_0 : hessBilin (rieszFamily 1) bipyramid (Bfun 4) (Bfun 0) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_0_4
lemma hessBfun_4_1 : hessBilin (rieszFamily 1) bipyramid (Bfun 4) (Bfun 1) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_1_4
lemma hessBfun_4_2 : hessBilin (rieszFamily 1) bipyramid (Bfun 4) (Bfun 2) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_2_4
lemma hessBfun_4_3 : hessBilin (rieszFamily 1) bipyramid (Bfun 4) (Bfun 3) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_3_4
lemma hessBfun_4_4 : hessBilin (rieszFamily 1) bipyramid (Bfun 4) (Bfun 4) = 1215/128*Real.sqrt 2 := by simpa [Bfun] using hessB_4_4
lemma hessBfun_4_5 : hessBilin (rieszFamily 1) bipyramid (Bfun 4) (Bfun 5) = 0 := by simpa [Bfun] using hessB_4_5
lemma hessBfun_4_6 : hessBilin (rieszFamily 1) bipyramid (Bfun 4) (Bfun 6) = 0 := by simpa [Bfun] using hessB_4_6
lemma hessBfun_4_7 : hessBilin (rieszFamily 1) bipyramid (Bfun 4) (Bfun 7) = 0 := by simpa [Bfun] using hessB_4_7
lemma hessBfun_4_8 : hessBilin (rieszFamily 1) bipyramid (Bfun 4) (Bfun 8) = 0 := by simpa [Bfun] using hessB_4_8
lemma hessBfun_4_9 : hessBilin (rieszFamily 1) bipyramid (Bfun 4) (Bfun 9) = 0 := by simpa [Bfun] using hessB_4_9
lemma hessBfun_4_10 : hessBilin (rieszFamily 1) bipyramid (Bfun 4) (Bfun 10) = 0 := by simpa [Bfun] using hessB_4_10
lemma hessBfun_5_0 : hessBilin (rieszFamily 1) bipyramid (Bfun 5) (Bfun 0) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_0_5
lemma hessBfun_5_1 : hessBilin (rieszFamily 1) bipyramid (Bfun 5) (Bfun 1) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_1_5
lemma hessBfun_5_2 : hessBilin (rieszFamily 1) bipyramid (Bfun 5) (Bfun 2) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_2_5
lemma hessBfun_5_3 : hessBilin (rieszFamily 1) bipyramid (Bfun 5) (Bfun 3) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_3_5
lemma hessBfun_5_4 : hessBilin (rieszFamily 1) bipyramid (Bfun 5) (Bfun 4) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_4_5
lemma hessBfun_5_5 : hessBilin (rieszFamily 1) bipyramid (Bfun 5) (Bfun 5) = 35/8*Real.sin (2*Real.pi/5) + 3/8*Real.sqrt 5*Real.sin (2*Real.pi/5) := by simpa [Bfun] using hessB_5_5
lemma hessBfun_5_6 : hessBilin (rieszFamily 1) bipyramid (Bfun 5) (Bfun 6) = 0 := by simpa [Bfun] using hessB_5_6
lemma hessBfun_5_7 : hessBilin (rieszFamily 1) bipyramid (Bfun 5) (Bfun 7) = 0 := by simpa [Bfun] using hessB_5_7
lemma hessBfun_5_8 : hessBilin (rieszFamily 1) bipyramid (Bfun 5) (Bfun 8) = 0 := by simpa [Bfun] using hessB_5_8
lemma hessBfun_5_9 : hessBilin (rieszFamily 1) bipyramid (Bfun 5) (Bfun 9) = -5/4*Real.sqrt 2 := by simpa [Bfun] using hessB_5_9
lemma hessBfun_5_10 : hessBilin (rieszFamily 1) bipyramid (Bfun 5) (Bfun 10) = 0 := by simpa [Bfun] using hessB_5_10
lemma hessBfun_6_0 : hessBilin (rieszFamily 1) bipyramid (Bfun 6) (Bfun 0) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_0_6
lemma hessBfun_6_1 : hessBilin (rieszFamily 1) bipyramid (Bfun 6) (Bfun 1) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_1_6
lemma hessBfun_6_2 : hessBilin (rieszFamily 1) bipyramid (Bfun 6) (Bfun 2) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_2_6
lemma hessBfun_6_3 : hessBilin (rieszFamily 1) bipyramid (Bfun 6) (Bfun 3) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_3_6
lemma hessBfun_6_4 : hessBilin (rieszFamily 1) bipyramid (Bfun 6) (Bfun 4) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_4_6
lemma hessBfun_6_5 : hessBilin (rieszFamily 1) bipyramid (Bfun 6) (Bfun 5) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_5_6
lemma hessBfun_6_6 : hessBilin (rieszFamily 1) bipyramid (Bfun 6) (Bfun 6) = 25/2*Real.sin (2*Real.pi/5) - Real.sqrt 5*Real.sin (2*Real.pi/5) := by simpa [Bfun] using hessB_6_6
lemma hessBfun_6_7 : hessBilin (rieszFamily 1) bipyramid (Bfun 6) (Bfun 7) = 0 := by simpa [Bfun] using hessB_6_7
lemma hessBfun_6_8 : hessBilin (rieszFamily 1) bipyramid (Bfun 6) (Bfun 8) = 0 := by simpa [Bfun] using hessB_6_8
lemma hessBfun_6_9 : hessBilin (rieszFamily 1) bipyramid (Bfun 6) (Bfun 9) = 0 := by simpa [Bfun] using hessB_6_9
lemma hessBfun_6_10 : hessBilin (rieszFamily 1) bipyramid (Bfun 6) (Bfun 10) = 0 := by simpa [Bfun] using hessB_6_10
lemma hessBfun_7_0 : hessBilin (rieszFamily 1) bipyramid (Bfun 7) (Bfun 0) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_0_7
lemma hessBfun_7_1 : hessBilin (rieszFamily 1) bipyramid (Bfun 7) (Bfun 1) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_1_7
lemma hessBfun_7_2 : hessBilin (rieszFamily 1) bipyramid (Bfun 7) (Bfun 2) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_2_7
lemma hessBfun_7_3 : hessBilin (rieszFamily 1) bipyramid (Bfun 7) (Bfun 3) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_3_7
lemma hessBfun_7_4 : hessBilin (rieszFamily 1) bipyramid (Bfun 7) (Bfun 4) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_4_7
lemma hessBfun_7_5 : hessBilin (rieszFamily 1) bipyramid (Bfun 7) (Bfun 5) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_5_7
lemma hessBfun_7_6 : hessBilin (rieszFamily 1) bipyramid (Bfun 7) (Bfun 6) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_6_7
lemma hessBfun_7_7 : hessBilin (rieszFamily 1) bipyramid (Bfun 7) (Bfun 7) = 35/8*Real.sin (2*Real.pi/5) + 3/8*Real.sqrt 5*Real.sin (2*Real.pi/5) := by simpa [Bfun] using hessB_7_7
lemma hessBfun_7_8 : hessBilin (rieszFamily 1) bipyramid (Bfun 7) (Bfun 8) = 0 := by simpa [Bfun] using hessB_7_8
lemma hessBfun_7_9 : hessBilin (rieszFamily 1) bipyramid (Bfun 7) (Bfun 9) = 0 := by simpa [Bfun] using hessB_7_9
lemma hessBfun_7_10 : hessBilin (rieszFamily 1) bipyramid (Bfun 7) (Bfun 10) = 5/4*Real.sqrt 2 := by simpa [Bfun] using hessB_7_10
lemma hessBfun_8_0 : hessBilin (rieszFamily 1) bipyramid (Bfun 8) (Bfun 0) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_0_8
lemma hessBfun_8_1 : hessBilin (rieszFamily 1) bipyramid (Bfun 8) (Bfun 1) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_1_8
lemma hessBfun_8_2 : hessBilin (rieszFamily 1) bipyramid (Bfun 8) (Bfun 2) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_2_8
lemma hessBfun_8_3 : hessBilin (rieszFamily 1) bipyramid (Bfun 8) (Bfun 3) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_3_8
lemma hessBfun_8_4 : hessBilin (rieszFamily 1) bipyramid (Bfun 8) (Bfun 4) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_4_8
lemma hessBfun_8_5 : hessBilin (rieszFamily 1) bipyramid (Bfun 8) (Bfun 5) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_5_8
lemma hessBfun_8_6 : hessBilin (rieszFamily 1) bipyramid (Bfun 8) (Bfun 6) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_6_8
lemma hessBfun_8_7 : hessBilin (rieszFamily 1) bipyramid (Bfun 8) (Bfun 7) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_7_8
lemma hessBfun_8_8 : hessBilin (rieszFamily 1) bipyramid (Bfun 8) (Bfun 8) = 25/2*Real.sin (2*Real.pi/5) - Real.sqrt 5*Real.sin (2*Real.pi/5) := by simpa [Bfun] using hessB_8_8
lemma hessBfun_8_9 : hessBilin (rieszFamily 1) bipyramid (Bfun 8) (Bfun 9) = 0 := by simpa [Bfun] using hessB_8_9
lemma hessBfun_8_10 : hessBilin (rieszFamily 1) bipyramid (Bfun 8) (Bfun 10) = 0 := by simpa [Bfun] using hessB_8_10
lemma hessBfun_9_0 : hessBilin (rieszFamily 1) bipyramid (Bfun 9) (Bfun 0) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_0_9
lemma hessBfun_9_1 : hessBilin (rieszFamily 1) bipyramid (Bfun 9) (Bfun 1) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_1_9
lemma hessBfun_9_2 : hessBilin (rieszFamily 1) bipyramid (Bfun 9) (Bfun 2) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_2_9
lemma hessBfun_9_3 : hessBilin (rieszFamily 1) bipyramid (Bfun 9) (Bfun 3) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_3_9
lemma hessBfun_9_4 : hessBilin (rieszFamily 1) bipyramid (Bfun 9) (Bfun 4) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_4_9
lemma hessBfun_9_5 : hessBilin (rieszFamily 1) bipyramid (Bfun 9) (Bfun 5) = -5/4*Real.sqrt 2 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_5_9
lemma hessBfun_9_6 : hessBilin (rieszFamily 1) bipyramid (Bfun 9) (Bfun 6) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_6_9
lemma hessBfun_9_7 : hessBilin (rieszFamily 1) bipyramid (Bfun 9) (Bfun 7) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_7_9
lemma hessBfun_9_8 : hessBilin (rieszFamily 1) bipyramid (Bfun 9) (Bfun 8) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_8_9
lemma hessBfun_9_9 : hessBilin (rieszFamily 1) bipyramid (Bfun 9) (Bfun 9) = 1/2 + 15/8*Real.sqrt 2 := by simpa [Bfun] using hessB_9_9
lemma hessBfun_9_10 : hessBilin (rieszFamily 1) bipyramid (Bfun 9) (Bfun 10) = 0 := by simpa [Bfun] using hessB_9_10
lemma hessBfun_10_0 : hessBilin (rieszFamily 1) bipyramid (Bfun 10) (Bfun 0) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_0_10
lemma hessBfun_10_1 : hessBilin (rieszFamily 1) bipyramid (Bfun 10) (Bfun 1) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_1_10
lemma hessBfun_10_2 : hessBilin (rieszFamily 1) bipyramid (Bfun 10) (Bfun 2) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_2_10
lemma hessBfun_10_3 : hessBilin (rieszFamily 1) bipyramid (Bfun 10) (Bfun 3) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_3_10
lemma hessBfun_10_4 : hessBilin (rieszFamily 1) bipyramid (Bfun 10) (Bfun 4) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_4_10
lemma hessBfun_10_5 : hessBilin (rieszFamily 1) bipyramid (Bfun 10) (Bfun 5) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_5_10
lemma hessBfun_10_6 : hessBilin (rieszFamily 1) bipyramid (Bfun 10) (Bfun 6) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_6_10
lemma hessBfun_10_7 : hessBilin (rieszFamily 1) bipyramid (Bfun 10) (Bfun 7) = 5/4*Real.sqrt 2 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_7_10
lemma hessBfun_10_8 : hessBilin (rieszFamily 1) bipyramid (Bfun 10) (Bfun 8) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_8_10
lemma hessBfun_10_9 : hessBilin (rieszFamily 1) bipyramid (Bfun 10) (Bfun 9) = 0 := by rw [hessBilin_comm]; simpa [Bfun] using hessB_9_10
lemma hessBfun_10_10 : hessBilin (rieszFamily 1) bipyramid (Bfun 10) (Bfun 10) = 1/2 + 15/8*Real.sqrt 2 := by simpa [Bfun] using hessB_10_10

attribute [simp] hessBfun_0_0 hessBfun_0_1 hessBfun_0_2 hessBfun_0_3 hessBfun_0_4 hessBfun_0_5 hessBfun_0_6 hessBfun_0_7 hessBfun_0_8 hessBfun_0_9 hessBfun_0_10 hessBfun_1_0 hessBfun_1_1 hessBfun_1_2 hessBfun_1_3 hessBfun_1_4 hessBfun_1_5 hessBfun_1_6 hessBfun_1_7 hessBfun_1_8 hessBfun_1_9 hessBfun_1_10 hessBfun_2_0 hessBfun_2_1 hessBfun_2_2 hessBfun_2_3 hessBfun_2_4 hessBfun_2_5 hessBfun_2_6 hessBfun_2_7 hessBfun_2_8 hessBfun_2_9 hessBfun_2_10 hessBfun_3_0 hessBfun_3_1 hessBfun_3_2 hessBfun_3_3 hessBfun_3_4 hessBfun_3_5 hessBfun_3_6 hessBfun_3_7 hessBfun_3_8 hessBfun_3_9 hessBfun_3_10 hessBfun_4_0 hessBfun_4_1 hessBfun_4_2 hessBfun_4_3 hessBfun_4_4 hessBfun_4_5 hessBfun_4_6 hessBfun_4_7 hessBfun_4_8 hessBfun_4_9 hessBfun_4_10 hessBfun_5_0 hessBfun_5_1 hessBfun_5_2 hessBfun_5_3 hessBfun_5_4 hessBfun_5_5 hessBfun_5_6 hessBfun_5_7 hessBfun_5_8 hessBfun_5_9 hessBfun_5_10 hessBfun_6_0 hessBfun_6_1 hessBfun_6_2 hessBfun_6_3 hessBfun_6_4 hessBfun_6_5 hessBfun_6_6 hessBfun_6_7 hessBfun_6_8 hessBfun_6_9 hessBfun_6_10 hessBfun_7_0 hessBfun_7_1 hessBfun_7_2 hessBfun_7_3 hessBfun_7_4 hessBfun_7_5 hessBfun_7_6 hessBfun_7_7 hessBfun_7_8 hessBfun_7_9 hessBfun_7_10 hessBfun_8_0 hessBfun_8_1 hessBfun_8_2 hessBfun_8_3 hessBfun_8_4 hessBfun_8_5 hessBfun_8_6 hessBfun_8_7 hessBfun_8_8 hessBfun_8_9 hessBfun_8_10 hessBfun_9_0 hessBfun_9_1 hessBfun_9_2 hessBfun_9_3 hessBfun_9_4 hessBfun_9_5 hessBfun_9_6 hessBfun_9_7 hessBfun_9_8 hessBfun_9_9 hessBfun_9_10 hessBfun_10_0 hessBfun_10_1 hessBfun_10_2 hessBfun_10_3 hessBfun_10_4 hessBfun_10_5 hessBfun_10_6 hessBfun_10_7 hessBfun_10_8 hessBfun_10_9 hessBfun_10_10

lemma hess_entry_all (i j : Fin 11) :
    hessBilin (rieszFamily 1) bipyramid (Bfun i) (Bfun j) = Hmat i j := by
  fin_cases i <;> fin_cases j <;> simp [Hmat]

end Sphere.Proofs.M609Aux

/- Consolidated from SphereWork/M609/Quad.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Sphere
open Sphere.Tasks

namespace Sphere.Proofs.M609Aux

lemma hessBilin_sum_smul_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ℝ → ℝ) (X : Points n) (c : ι → ℝ) (g : ι → Points n) (V : Points n) :
    hessBilin f X (∑ i ∈ s, c i • g i) V =
      ∑ i ∈ s, c i * hessBilin f X (g i) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hessBilin_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hessBilin_add_left, hessBilin_smul_left, ih]

lemma hessBilin_sum_smul_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ℝ → ℝ) (X : Points n) (c : ι → ℝ) (g : ι → Points n) (U : Points n) :
    hessBilin f X U (∑ i ∈ s, c i • g i) =
      ∑ i ∈ s, c i * hessBilin f X U (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hessBilin_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hessBilin_add_right, hessBilin_smul_right, ih]

lemma secondVar_riesz1_sum (c : Fin 11 → ℝ) :
    secondVar (rieszFamily 1) bipyramid (∑ i, c i • Bfun i) =
      ∑ i, ∑ j, c i * c j * Hmat i j := by
  rw [← hessBilin_diag]
  rw [hessBilin_sum_smul_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hessBilin_sum_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hess_entry_all]
  ring

lemma quad_Hmat (c : Fin 11 → ℝ) :
    (∑ i, ∑ j, c i * c j * Hmat i j) =
      (15/8*Real.sqrt 2 - 5*Real.sin (2*Real.pi/5) + Real.sqrt 5 * Real.sin (2*Real.pi/5)) *
          (c 0 ^ 2 + c 1 ^ 2)
      + (15/4*Real.sqrt 2 + 5*Real.sin (2*Real.pi/5) + Real.sqrt 5 * Real.sin (2*Real.pi/5)) * c 2 ^ 2
      + (1215/128*Real.sqrt 2) * (c 3 ^ 2 + c 4 ^ 2)
      + (35/8*Real.sin (2*Real.pi/5) + 3/8*Real.sqrt 5 * Real.sin (2*Real.pi/5)) *
          (c 5 ^ 2 + c 7 ^ 2)
      + (25/2*Real.sin (2*Real.pi/5) - Real.sqrt 5 * Real.sin (2*Real.pi/5)) *
          (c 6 ^ 2 + c 8 ^ 2)
      + (1/2 + 15/8*Real.sqrt 2) * (c 9 ^ 2 + c 10 ^ 2)
      - (5/2*Real.sqrt 2) * (c 5 * c 9)
      + (5/2*Real.sqrt 2) * (c 7 * c 10) := by
  simp only [Finset.sum_fin_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  simp [Hmat]
  ring

end Sphere.Proofs.M609Aux

/- Consolidated from SphereWork/M609/Posdef.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Sphere
open Sphere.Tasks
namespace Sphere.Proofs.M609Aux

abbrev HA0 : ℝ := 15/8*Real.sqrt 2 - 5*Real.sin (2*Real.pi/5) + Real.sqrt 5 * Real.sin (2*Real.pi/5)
abbrev HA2 : ℝ := 15/4*Real.sqrt 2 + 5*Real.sin (2*Real.pi/5) + Real.sqrt 5 * Real.sin (2*Real.pi/5)
abbrev HA3 : ℝ := 1215/128*Real.sqrt 2
abbrev HA55 : ℝ := 35/8*Real.sin (2*Real.pi/5) + 3/8*Real.sqrt 5 * Real.sin (2*Real.pi/5)
abbrev HA66 : ℝ := 25/2*Real.sin (2*Real.pi/5) - Real.sqrt 5 * Real.sin (2*Real.pi/5)
abbrev HA99 : ℝ := 1/2 + 15/8*Real.sqrt 2
abbrev HB : ℝ := 5/4*Real.sqrt 2

lemma S_pos : 0 < Real.sin (2*Real.pi/5) := sin_two_pi_div_five_pos

lemma A0_pos : 0 < 15/8*Real.sqrt 2 - 5*Real.sin (2*Real.pi/5) + Real.sqrt 5 * Real.sin (2*Real.pi/5) := by
  let S := Real.sin (2*Real.pi/5)
  let x := Real.sqrt 2
  let y := Real.sqrt 5
  have hx2 : x^2 = 2 := sqrt2_sq
  have hy2 : y^2 = 5 := sqrt5_sq
  have hS2 : S^2 = (5 + y)/8 := sin_sq72
  have hSpos : 0 < S := S_pos
  have hxpos : 0 < x := sqrt2_pos
  have hx1 : 1 < x := by nlinarith [hx2, hxpos]
  have hygt : 35/16 < y := by
    have hsq5 : (35/16:ℝ)^2 < 5 := by norm_num
    have hypos : 0 < y := sqrt5_pos
    have hfac : 0 < (y - 35/16) * (y + 35/16) := by
      have : (y - 35/16) * (y + 35/16) = y^2 - (35/16)^2 := by ring
      rw [this, hy2]
      linarith
    have hsum : 0 < y + 35/16 := by linarith
    by_contra hle
    have hnonpos : y - 35/16 ≤ 0 := by linarith
    have : (y - 35/16) * (y + 35/16) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnonpos hsum.le
    linarith
  have hpre : 0 < (35/16 : ℝ) := by norm_num
  have hdiff : 0 < 5 - y := by nlinarith [hy2, sqrt5_pos]
  have hsq : ((5 - y) * S)^2 < (15/8 * x)^2 := by
    have : ((5 - y) * S)^2 = (25 - 5*y)/2 := by
      calc ((5 - y) * S)^2 = (5 - y)^2 * S^2 := by ring
        _ = (5 - y)^2 * ((5 + y)/8) := by rw [hS2]
        _ = (25 - 5*y)/2 := by nlinarith [hy2]
    rw [this]
    have hx2' : (15/8 * x)^2 = 225/32 := by
      rw [mul_pow, hx2]; norm_num
    rw [hx2']
    nlinarith [hy2, hygt]
  have hleftpos : 0 < 15/8 * x := by positivity
  have hrightpos : 0 < (5 - y) * S := mul_pos hdiff hSpos
  have hlt := (sq_lt_sq₀ hrightpos.le hleftpos.le).mp hsq
  have hgoal : 0 < 15/8 * x - (5 - y) * S := by linarith
  dsimp only [S, x, y] at hgoal
  linarith


lemma A2_pos : 0 < 15/4*Real.sqrt 2 + 5*Real.sin (2*Real.pi/5) + Real.sqrt 5 * Real.sin (2*Real.pi/5) := by
  have h1 := sqrt2_pos; have h2 := sqrt5_pos; have h3 := S_pos
  positivity

lemma A3_pos : 0 < 1215/128*Real.sqrt 2 := by positivity

lemma A55_pos : 0 < 35/8*Real.sin (2*Real.pi/5) + 3/8*Real.sqrt 5 * Real.sin (2*Real.pi/5) := by
  have h1 := sqrt5_pos; have h2 := S_pos
  positivity

lemma A66_pos : 0 < 25/2*Real.sin (2*Real.pi/5) - Real.sqrt 5 * Real.sin (2*Real.pi/5) := by
  have h2 := S_pos
  have h5 : Real.sqrt 5 < 25/2 := by
    have := sqrt5_sq; have := sqrt5_pos
    nlinarith
  have : (25/2 - Real.sqrt 5) * Real.sin (2*Real.pi/5) > 0 :=
    mul_pos (by linarith) h2
  linarith

lemma A99_pos : 0 < 1/2 + 15/8*Real.sqrt 2 := by positivity

lemma det_pos :
    0 < (35/8*Real.sin (2*Real.pi/5) + 3/8*Real.sqrt 5 * Real.sin (2*Real.pi/5)) *
          (1/2 + 15/8*Real.sqrt 2) - (5/4*Real.sqrt 2)^2 := by
  let S := Real.sin (2*Real.pi/5)
  let x := Real.sqrt 2
  let y := Real.sqrt 5
  have hSpos : 0 < S := S_pos
  have hy2 : y^2 = 5 := sqrt5_sq
  have hypos : 0 < y := sqrt5_pos
  have hx2 : x^2 = 2 := sqrt2_sq
  have hxpos : 0 < x := sqrt2_pos
  have hygt2 : 2 < y := by
    have : (2:ℝ)^2 < y^2 := by rw [hy2]; norm_num
    by_contra h
    have hle : y ≤ 2 := le_of_not_gt h
    have hsq : y^2 ≤ 2^2 := pow_le_pow_left₀ hypos.le hle 2
    nlinarith
  have hxgt1 : 1 < x := by
    have : (1:ℝ)^2 < x^2 := by rw [hx2]; norm_num
    by_contra h
    have hle : x ≤ 1 := le_of_not_gt h
    have hsq : x^2 ≤ 1^2 := pow_le_pow_left₀ hxpos.le hle 2
    nlinarith
  have hSgt : 1/2 < S := by
    have hsq : S^2 = (5 + y)/8 := sin_sq72
    have hgt : (1/2:ℝ)^2 < S^2 := by rw [hsq]; nlinarith
    by_contra h
    have hle : S ≤ 1/2 := le_of_not_gt h
    have hsqle : S^2 ≤ (1/2)^2 := pow_le_pow_left₀ hSpos.le hle 2
    nlinarith
  have hA55gt : 35/16 < (35/8*S + 3/8*y*S) := by
    have h1 : 35/16 < 35/8 * S := by nlinarith
    have h2 : 0 < 3/8*y*S := by positivity
    linarith
  have hA99gt : 19/8 < 1/2 + 15/8*x := by nlinarith
  have hmul : (35/16)*(19/8) < (35/8*S + 3/8*y*S) * (1/2 + 15/8*x) := by
    have h1 : (35/16)*(19/8) < (35/8*S + 3/8*y*S) * (19/8) :=
      mul_lt_mul_of_pos_right hA55gt (by norm_num)
    have h2 : (35/8*S + 3/8*y*S) * (19/8) < (35/8*S + 3/8*y*S) * (1/2 + 15/8*x) :=
      mul_lt_mul_of_pos_left hA99gt (by linarith)
    linarith
  have hB2 : (5/4*x)^2 = 25/8 := by rw [mul_pow, hx2]; norm_num
  have hleft : (35/16:ℝ)*(19/8) = (665/128:ℝ) := by norm_num
  have hgoal : 0 < (35/8*S + 3/8*y*S) * (1/2 + 15/8*x) - (5/4*x)^2 := by
    rw [hB2]; linarith
  dsimp only [S,x,y] at hgoal
  exact hgoal


lemma HA55_HA99_det_pos : 0 < HA55 * HA99 - HB^2 := by
  have h := det_pos
  have hB : HB^2 = (5/4*Real.sqrt 2)^2 := by rfl
  simpa [HA55, HA99, HB, hB] using h

lemma HA0_pos' : 0 < HA0 := A0_pos
lemma HA2_pos' : 0 < HA2 := A2_pos
lemma HA3_pos' : 0 < HA3 := A3_pos
lemma HA55_pos' : 0 < HA55 := A55_pos
lemma HA66_pos' : 0 < HA66 := A66_pos
lemma HA99_pos' : 0 < HA99 := A99_pos

lemma block_minus_nonneg (x y : ℝ) :
    0 ≤ HA55 * x^2 - 2*HB*x*y + HA99 * y^2 := by
  have hA := HA55_pos'
  have hdet := HA55_HA99_det_pos
  have h : 4*HA55*(HA55 * x^2 - 2*HB*x*y + HA99 * y^2) =
      (2*HA55*x - 2*HB*y)^2 + 4*(HA55*HA99 - HB^2)*y^2 := by ring
  have hpos : 0 ≤ (2*HA55*x - 2*HB*y)^2 + 4*(HA55*HA99 - HB^2)*y^2 := by
    positivity
  have h4 : 0 ≤ 4*HA55*(HA55 * x^2 - 2*HB*x*y + HA99 * y^2) := by linarith
  nlinarith

lemma block_plus_nonneg (x y : ℝ) :
    0 ≤ HA55 * x^2 + 2*HB*x*y + HA99 * y^2 := by
  have hA := HA55_pos'
  have hdet := HA55_HA99_det_pos
  have h : 4*HA55*(HA55 * x^2 + 2*HB*x*y + HA99 * y^2) =
      (2*HA55*x + 2*HB*y)^2 + 4*(HA55*HA99 - HB^2)*y^2 := by ring
  have hpos : 0 ≤ (2*HA55*x + 2*HB*y)^2 + 4*(HA55*HA99 - HB^2)*y^2 := by
    positivity
  have h4 : 0 ≤ 4*HA55*(HA55 * x^2 + 2*HB*x*y + HA99 * y^2) := by linarith
  nlinarith

lemma block_minus_eq_zero {x y : ℝ}
    (h : HA55 * x^2 - 2*HB*x*y + HA99 * y^2 = 0) : x = 0 ∧ y = 0 := by
  have hA := HA55_pos'
  have hdet := HA55_HA99_det_pos
  have hid : 4*HA55*(HA55 * x^2 - 2*HB*x*y + HA99 * y^2) =
      (2*HA55*x - 2*HB*y)^2 + 4*(HA55*HA99 - HB^2)*y^2 := by ring
  rw [h, mul_zero] at hid
  have hsq1 : 0 ≤ (2*HA55*x - 2*HB*y)^2 := sq_nonneg _
  have hsq2 : 0 ≤ 4*(HA55*HA99 - HB^2)*y^2 := by positivity
  have hy2 : y^2 = 0 := by nlinarith
  have hy : y = 0 := by nlinarith [sq_nonneg y]
  subst hy
  have hx : (2*HA55*x)^2 = 0 := by
    have := hid
    ring_nf at this ⊢
    linarith
  have hx' : 2*HA55*x = 0 := by nlinarith [sq_nonneg (2*HA55*x)]
  exact ⟨by nlinarith, rfl⟩

lemma block_plus_eq_zero {x y : ℝ}
    (h : HA55 * x^2 + 2*HB*x*y + HA99 * y^2 = 0) : x = 0 ∧ y = 0 := by
  have hA := HA55_pos'
  have hdet := HA55_HA99_det_pos
  have hid : 4*HA55*(HA55 * x^2 + 2*HB*x*y + HA99 * y^2) =
      (2*HA55*x + 2*HB*y)^2 + 4*(HA55*HA99 - HB^2)*y^2 := by ring
  rw [h, mul_zero] at hid
  have hsq1 : 0 ≤ (2*HA55*x + 2*HB*y)^2 := sq_nonneg _
  have hsq2 : 0 ≤ 4*(HA55*HA99 - HB^2)*y^2 := by positivity
  have hy2 : y^2 = 0 := by nlinarith
  have hy : y = 0 := by nlinarith [sq_nonneg y]
  subst hy
  have hx : (2*HA55*x)^2 = 0 := by
    have := hid
    ring_nf at this ⊢
    linarith
  have hx' : 2*HA55*x = 0 := by nlinarith [sq_nonneg (2*HA55*x)]
  exact ⟨by nlinarith, rfl⟩

lemma quad_expression_decomp (c : Fin 11 → ℝ) :
    HA0 * (c 0 ^ 2 + c 1 ^ 2)
      + HA2 * c 2 ^ 2
      + HA3 * (c 3 ^ 2 + c 4 ^ 2)
      + HA55 * (c 5 ^ 2 + c 7 ^ 2)
      + HA66 * (c 6 ^ 2 + c 8 ^ 2)
      + HA99 * (c 9 ^ 2 + c 10 ^ 2)
      - (5/2*Real.sqrt 2) * (c 5 * c 9)
      + (5/2*Real.sqrt 2) * (c 7 * c 10) =
    HA0 * (c 0 ^ 2 + c 1 ^ 2) + HA2 * c 2 ^ 2 + HA3 * (c 3 ^ 2 + c 4 ^ 2)
      + HA66 * (c 6 ^ 2 + c 8 ^ 2)
      + (HA55 * c 5 ^ 2 - 2*HB*c 5*c 9 + HA99 * c 9 ^ 2)
      + (HA55 * c 7 ^ 2 + 2*HB*c 7*c 10 + HA99 * c 10 ^ 2) := by
  simp [HB]; ring

lemma quad_nonneg (c : Fin 11 → ℝ) :
    0 ≤ HA0 * (c 0 ^ 2 + c 1 ^ 2)
      + HA2 * c 2 ^ 2
      + HA3 * (c 3 ^ 2 + c 4 ^ 2)
      + HA55 * (c 5 ^ 2 + c 7 ^ 2)
      + HA66 * (c 6 ^ 2 + c 8 ^ 2)
      + HA99 * (c 9 ^ 2 + c 10 ^ 2)
      - (5/2*Real.sqrt 2) * (c 5 * c 9)
      + (5/2*Real.sqrt 2) * (c 7 * c 10) := by
  rw [quad_expression_decomp c]
  have h0 : 0 ≤ HA0 * (c 0 ^ 2 + c 1 ^ 2) :=
    mul_nonneg HA0_pos'.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h2 : 0 ≤ HA2 * c 2 ^ 2 := mul_nonneg HA2_pos'.le (sq_nonneg _)
  have h3 : 0 ≤ HA3 * (c 3 ^ 2 + c 4 ^ 2) :=
    mul_nonneg HA3_pos'.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h6 : 0 ≤ HA66 * (c 6 ^ 2 + c 8 ^ 2) :=
    mul_nonneg HA66_pos'.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hb1 := block_minus_nonneg (c 5) (c 9)
  have hb2 := block_plus_nonneg (c 7) (c 10)
  linarith only [h0,h2,h3,h6,hb1,hb2]

lemma quad_eq_zero_implies_zero (c : Fin 11 → ℝ)
    (h : HA0 * (c 0 ^ 2 + c 1 ^ 2)
      + HA2 * c 2 ^ 2
      + HA3 * (c 3 ^ 2 + c 4 ^ 2)
      + HA55 * (c 5 ^ 2 + c 7 ^ 2)
      + HA66 * (c 6 ^ 2 + c 8 ^ 2)
      + HA99 * (c 9 ^ 2 + c 10 ^ 2)
      - (5/2*Real.sqrt 2) * (c 5 * c 9)
      + (5/2*Real.sqrt 2) * (c 7 * c 10) = 0) : c = 0 := by
  rw [quad_expression_decomp c] at h
  have h0 : 0 ≤ HA0 * (c 0 ^ 2 + c 1 ^ 2) :=
    mul_nonneg HA0_pos'.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h2 : 0 ≤ HA2 * c 2 ^ 2 := mul_nonneg HA2_pos'.le (sq_nonneg _)
  have h3 : 0 ≤ HA3 * (c 3 ^ 2 + c 4 ^ 2) :=
    mul_nonneg HA3_pos'.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h6 : 0 ≤ HA66 * (c 6 ^ 2 + c 8 ^ 2) :=
    mul_nonneg HA66_pos'.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hb1 := block_minus_nonneg (c 5) (c 9)
  have hb2 := block_plus_nonneg (c 7) (c 10)
  have e0 : HA0 * (c 0 ^ 2 + c 1 ^ 2) = 0 := by linarith only [h,h0,h2,h3,h6,hb1,hb2]
  have e2 : HA2 * c 2 ^ 2 = 0 := by linarith only [h,h0,h2,h3,h6,hb1,hb2]
  have e3 : HA3 * (c 3 ^ 2 + c 4 ^ 2) = 0 := by linarith only [h,h0,h2,h3,h6,hb1,hb2]
  have e6 : HA66 * (c 6 ^ 2 + c 8 ^ 2) = 0 := by linarith only [h,h0,h2,h3,h6,hb1,hb2]
  have eb1 : HA55 * c 5 ^ 2 - 2*HB*c 5*c 9 + HA99 * c 9 ^ 2 = 0 := by
    linarith only [h,h0,h2,h3,h6,hb1,hb2]
  have eb2 : HA55 * c 7 ^ 2 + 2*HB*c 7*c 10 + HA99 * c 10 ^ 2 = 0 := by
    linarith only [h,h0,h2,h3,h6,hb1,hb2]
  obtain ⟨e5, e9⟩ := block_minus_eq_zero eb1
  obtain ⟨e7, e10⟩ := block_plus_eq_zero eb2
  have e01 : c 0 ^ 2 + c 1 ^ 2 = 0 := (mul_eq_zero.mp e0).resolve_left HA0_pos'.ne'
  have e2' : c 2 ^ 2 = 0 := (mul_eq_zero.mp e2).resolve_left HA2_pos'.ne'
  have e34 : c 3 ^ 2 + c 4 ^ 2 = 0 := (mul_eq_zero.mp e3).resolve_left HA3_pos'.ne'
  have e68 : c 6 ^ 2 + c 8 ^ 2 = 0 := (mul_eq_zero.mp e6).resolve_left HA66_pos'.ne'
  have c0 : c 0 = 0 := by
    have := sq_nonneg (c 0); have := sq_nonneg (c 1); nlinarith only [e01, this, ‹0 ≤ c 0 ^ 2›]
  have c1 : c 1 = 0 := by
    have h1 := sq_nonneg (c 0); have h2 := sq_nonneg (c 1); nlinarith only [e01, h1, h2]
  have c2 : c 2 = 0 := by nlinarith [sq_nonneg (c 2), e2']
  have c3 : c 3 = 0 := by
    have h1 := sq_nonneg (c 3); have h2 := sq_nonneg (c 4); nlinarith only [e34, h1, h2]
  have c4 : c 4 = 0 := by
    have h1 := sq_nonneg (c 3); have h2 := sq_nonneg (c 4); nlinarith only [e34, h1, h2]
  have c6 : c 6 = 0 := by
    have h1 := sq_nonneg (c 6); have h2 := sq_nonneg (c 8); nlinarith only [e68, h1, h2]
  have c8 : c 8 = 0 := by
    have h1 := sq_nonneg (c 6); have h2 := sq_nonneg (c 8); nlinarith only [e68, h1, h2]
  funext i
  fin_cases i <;> simp [c0,c1,c2,c3,c4,e5,c6,e7,c8,e9,e10]

lemma secondVar_riesz1_sum_pos (c : Fin 11 → ℝ) (hc : c ≠ 0) :
    0 < secondVar (rieszFamily 1) bipyramid (∑ i, c i • Bfun i) := by
  rw [secondVar_riesz1_sum, quad_Hmat]
  have hq := quad_nonneg c
  have hne : (HA0 * (c 0 ^ 2 + c 1 ^ 2)
      + HA2 * c 2 ^ 2
      + HA3 * (c 3 ^ 2 + c 4 ^ 2)
      + HA55 * (c 5 ^ 2 + c 7 ^ 2)
      + HA66 * (c 6 ^ 2 + c 8 ^ 2)
      + HA99 * (c 9 ^ 2 + c 10 ^ 2)
      - (5/2*Real.sqrt 2) * (c 5 * c 9)
      + (5/2*Real.sqrt 2) * (c 7 * c 10)) ≠ 0 := by
    intro hz
    exact hc (quad_eq_zero_implies_zero c hz)
  have := lt_of_le_of_ne hq (Ne.symm hne)
  simpa [HA0,HA2,HA3,HA55,HA66,HA99] using this

end Sphere.Proofs.M609Aux

/- Consolidated from SphereWork/M609/Slice.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Sphere
open Sphere.Tasks

namespace Sphere.Proofs.M609Aux

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

lemma Bfun_tangent (k : Fin 11) : Tangent bipyramid (Bfun k) := by
  intro i
  fin_cases k <;> fin_cases i <;>
    simp [Bfun, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, mkB,
      bip_eq_explicit, bipExplicit, eqZ, eqPerp, eqDir,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
      sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
      cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
      sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4,
      inner_xyz] <;>
    ring


/-! Representing rotational tangent fields as spin fields. -/

def spin (w : E) : E →ₗ[ℝ] E where
  toFun x := xyz (w 1*x 2 - w 2*x 1) (w 2*x 0 - w 0*x 2) (w 0*x 1 - w 1*x 0)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring
  map_smul' a x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring

lemma skew_spin (w x y : E) : ⟪spin w x,y⟫ + ⟪x,spin w y⟫ = 0 := by
  simp [spin,xyz,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

def extract (A : E →ₗ[ℝ] E) : E :=
  xyz (A (xyz 0 1 0) 2) (A (xyz 0 0 1) 0) (A (xyz 1 0 0) 1)

lemma extract_spin (w : E) : extract (spin w) = w := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [extract,spin,xyz]

lemma spin_extract {A : E →ₗ[ℝ] E} (ha : ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0) :
    spin (extract A) = A := by
  let e₀ := xyz 1 0 0
  let e₁ := xyz 0 1 0
  let e₂ := xyz 0 0 1
  have diag0 := ha e₀ e₀
  have diag1 := ha e₁ e₁
  have diag2 := ha e₂ e₂
  have h01 := ha e₀ e₁
  have h12 := ha e₁ e₂
  have h20 := ha e₂ e₀
  simp [e₀,e₁,e₂,xyz,PiLp.inner_apply,Fin.sum_univ_succ] at diag0 diag1 diag2 h01 h12 h20
  apply LinearMap.ext
  intro x
  have h0 := ha e₀ x
  have h1 := ha e₁ x
  have h2 := ha e₂ x
  simp [e₀,e₁,e₂,xyz,PiLp.inner_apply,Fin.sum_univ_succ] at h0 h1 h2
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spin,extract,xyz]
  · linear_combination -h0 + x 0*diag0 + x 2*h20
  · linear_combination -h1 + x 1*diag1 + x 0*h01
  · linear_combination -h2 + x 2*diag2 + x 1*h12

lemma rotational_iff_spin {w : Points 7} :
    Rotational bipyramid w ↔ ∃ u : E, w = fun i => spin u (bipyramid i) := by
  constructor
  · rintro ⟨A,ha,hw⟩
    refine ⟨extract A, ?_⟩
    funext i
    rw [hw i]
    have := congrArg (fun L : E →ₗ[ℝ] E => L (bipyramid i)) (spin_extract ha)
    simpa using this.symm
  · rintro ⟨u, rfl⟩
    exact ⟨spin u, skew_spin u, fun _ => rfl⟩


lemma pentCos_mul_pentFar : pentCos * pentFar = (-1/4 : ℝ) := by
  unfold pentCos pentFar
  nlinarith [sqrt5_sq]

lemma pentCos_add_pentFar : pentCos + pentFar = (-1/2 : ℝ) := by
  unfold pentCos pentFar; ring

lemma Bfun_rot_orth_spin (k : Fin 11) (u : E) :
    ∑ i, ⟪Bfun k i, spin u (bipyramid i)⟫ = 0 := by
  fin_cases k <;>
    simp [Bfun, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, mkB,
      bip_eq_explicit, bipExplicit, eqZ, eqPerp, eqDir, spin, xyz,
      inner_xyz, Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      cos_theta_0, cos_theta_1, cos_theta_2, cos_theta_3, cos_theta_4,
      sin_theta_0, sin_theta_1, sin_theta_2, sin_theta_3, sin_theta_4,
      cos_two_theta_0, cos_two_theta_1, cos_two_theta_2, cos_two_theta_3, cos_two_theta_4,
      sin_two_theta_0, sin_two_theta_1, sin_two_theta_2, sin_two_theta_3, sin_two_theta_4,
      sin_norm_eq, sin4_norm_eq, sin_four_eq, sin_sq72, pair_A, pair_A', pair_A_comm,
      pair_B, pair_B', pair_B'', pair_C, pair_C', pair_D, pair_D', sqrt5_sq,
      pentCos_mul_pentFar, pentCos_add_pentFar, sin_norm_sq, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  all_goals
    try ring
    try (
      simp only [sin_norm_sq, pentCos, pentFar] at *
      ring_nf at *
      simp only [sqrt5_sq, r5p3, r5p4, r5p5, r5p6, r5p7, r5p8, r5p9] at *
      ring)
    try nlinarith [pentCos_add_pentFar, pentCos_mul_pentFar, sqrt5_sq]
    try (linear_combination (-2 * u.ofLp 1) * pentCos_add_pentFar)

lemma Bfun_normalSlice (k : Fin 11) : normalSlice bipyramid (Bfun k) := by
  refine ⟨Bfun_tangent k, ?_⟩
  intro w hw
  rw [rotational_iff_spin] at hw
  obtain ⟨u, rfl⟩ := hw
  exact Bfun_rot_orth_spin k u

end Sphere.Proofs.M609Aux

/- Consolidated from SphereWork/M609/Param.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Set Filter

namespace Sphere.Proofs
namespace M609Param
open Sphere.Tasks

lemma two_sub_two_pos {t : ℝ} (ht : t < 1) : 0 < 2 - 2 * t := by linarith

lemma affine_deriv (t : ℝ) : HasDerivAt (fun u : ℝ => 2 - 2 * u) (-2) t := by
  have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have h := (hasDerivAt_const t (2:ℝ)).sub h2
  convert h using 1 <;> ring

lemma rieszFamily_eq_rpow (s t : ℝ) (ht : t < 1) :
    rieszFamily s t = (2 - 2 * t) ^ (-s/2) := by
  unfold rieszFamily
  rw [Real.rpow_def_of_pos (two_sub_two_pos ht)]
  ring_nf

lemma contDiffOn_rieszFamily (s : ℝ) :
    ContDiffOn ℝ 2 (rieszFamily s) (Set.Iio 1) := by
  have hbase : ContDiffOn ℝ 2 (fun t : ℝ => 2 - 2 * t) (Set.Iio 1) := by
    fun_prop
  have hne : ∀ t ∈ Set.Iio (1:ℝ), (fun t : ℝ => 2 - 2 * t) t ≠ 0 := by
    intro t ht; exact ne_of_gt (two_sub_two_pos ht)
  have hpow : ContDiffOn ℝ 2 (fun t : ℝ => (2 - 2 * t) ^ (-s/2)) (Set.Iio 1) :=
    hbase.rpow_const_of_ne hne
  exact hpow.congr (fun t ht => rieszFamily_eq_rpow s t ht)

lemma hasDerivAt_rieszFamily (s : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (rieszFamily s) (s * (2 - 2 * t) ^ (-s/2 - 1)) t := by
  have hd : HasDerivAt (fun u : ℝ => 2 - 2 * u) (-2) t := affine_deriv t
  have hpos : 0 < 2 - 2 * t := two_sub_two_pos ht
  have hlog : HasDerivAt (fun u : ℝ => Real.log (2 - 2 * u)) ((-2) / (2 - 2 * t)) t :=
    hd.log (ne_of_gt hpos)
  have hmul : HasDerivAt (fun u : ℝ => (-s/2) * Real.log (2 - 2 * u))
      ((-s/2) * ((-2) / (2 - 2 * t))) t := hlog.const_mul (-s/2)
  have hexp := hmul.exp
  have hfun : rieszFamily s = fun u : ℝ => Real.exp ((-s/2) * Real.log (2 - 2 * u)) := rfl
  rw [hfun]
  convert hexp using 1
  have hd_eq : (2 - 2 * t) ^ (-s/2) = Real.exp ((-s/2) * Real.log (2 - 2 * t)) := by
    rw [Real.rpow_def_of_pos hpos]; ring_nf
  rw [← hd_eq]
  have hdiv : (2 - 2 * t) ^ (-s/2) * ((-s/2) * ((-2) / (2 - 2 * t))) =
      (2 - 2 * t) ^ (-s/2) * (s / (2 - 2 * t)) := by
    congr 1
    field_simp [ne_of_gt hpos]
  rw [hdiv]
  have hsub := Real.rpow_sub hpos (-s/2) 1
  have hone : (2 - 2 * t) ^ (1:ℝ) = 2 - 2 * t := by
    rw [Real.rpow_one]
  rw [hone] at hsub
  rw [show -s/2 - 1 = -s/2 - 1 by ring, hsub]
  ring

lemma deriv_rieszFamily (s : ℝ) {t : ℝ} (ht : t < 1) :
    deriv (rieszFamily s) t = s * (2 - 2 * t) ^ (-s/2 - 1) :=
  (hasDerivAt_rieszFamily s ht).deriv

lemma eventually_deriv_rieszFamily (s : ℝ) {t : ℝ} (ht : t < 1) :
    deriv (rieszFamily s) =ᶠ[𝓝 t] fun u => s * (2 - 2 * u) ^ (-s/2 - 1) := by
  filter_upwards [Iio_mem_nhds ht] with u hu
  exact deriv_rieszFamily s hu

lemma hasDerivAt_deriv_rieszFamily (s : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun u => s * (2 - 2 * u) ^ (-s/2 - 1))
      (s * (s + 2) * (2 - 2 * t) ^ (-s/2 - 2)) t := by
  have hd : HasDerivAt (fun u : ℝ => 2 - 2 * u) (-2) t := affine_deriv t
  have hpos : 0 < 2 - 2 * t := two_sub_two_pos ht
  have hp : HasDerivAt (fun u : ℝ => (2 - 2 * u) ^ (-s/2 - 1))
      ((-2) * (-s/2 - 1) * (2 - 2 * t) ^ (-s/2 - 1 - 1)) t :=
    hd.rpow_const (Or.inl (ne_of_gt hpos))
  have hm := hp.const_mul s
  convert hm using 1
  ring

lemma iteratedDeriv_two_rieszFamily (s : ℝ) {t : ℝ} (ht : t < 1) :
    iteratedDeriv 2 (rieszFamily s) t = s * (s + 2) * (2 - 2 * t) ^ (-s/2 - 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv : deriv (rieszFamily s) =ᶠ[𝓝 t] fun u => s * (2 - 2 * u) ^ (-s/2 - 1) :=
    eventually_deriv_rieszFamily s ht
  rw [hderiv.deriv_eq]
  exact (hasDerivAt_deriv_rieszFamily s ht).deriv

lemma rieszFamily_pos (s : ℝ) (t : ℝ) : 0 < rieszFamily s t := by
  unfold rieszFamily; positivity

lemma deriv_rieszFamily_pos {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : t < 1) :
    0 < deriv (rieszFamily s) t := by
  rw [deriv_rieszFamily s ht]
  have hp : 0 < (2 - 2 * t) ^ (-s/2 - 1) := Real.rpow_pos_of_pos (two_sub_two_pos ht) _
  positivity

lemma iteratedDeriv_two_rieszFamily_pos {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : t < 1) :
    0 < iteratedDeriv 2 (rieszFamily s) t := by
  rw [iteratedDeriv_two_rieszFamily s ht]
  have hp : 0 < (2 - 2 * t) ^ (-s/2 - 2) := Real.rpow_pos_of_pos (two_sub_two_pos ht) _
  have hs2 : 0 < s * (s + 2) := by positivity
  positivity

lemma continuousOn_rieszFamily_param :
    ContinuousOn (fun p : ℝ × ℝ => rieszFamily p.1 p.2) {p | p.2 < 1} := by
  have hbase : ContinuousOn (fun p : ℝ × ℝ => 2 - 2 * p.2) {p | p.2 < 1} := by fun_prop
  have hexp : ContinuousOn (fun p : ℝ × ℝ => -p.1 / 2) {p | p.2 < 1} := by fun_prop
  have hrpow : ContinuousOn (fun p : ℝ × ℝ => (2 - 2 * p.2) ^ (-p.1 / 2)) {p | p.2 < 1} :=
    hbase.rpow hexp (fun p hp => Or.inl (ne_of_gt (two_sub_two_pos hp)))
  exact hrpow.congr (fun p hp => rieszFamily_eq_rpow p.1 p.2 hp)

lemma continuousOn_deriv_rieszFamily_param :
    ContinuousOn (fun p : ℝ × ℝ => deriv (rieszFamily p.1) p.2) {p | p.2 < 1} := by
  have hbase : ContinuousOn (fun p : ℝ × ℝ => 2 - 2 * p.2) {p | p.2 < 1} := by fun_prop
  have hexp : ContinuousOn (fun p : ℝ × ℝ => -p.1 / 2 - 1) {p | p.2 < 1} := by fun_prop
  have hfirst : ContinuousOn (fun p : ℝ × ℝ => p.1) {p | p.2 < 1} := by fun_prop
  have hrpow : ContinuousOn (fun p : ℝ × ℝ => (2 - 2 * p.2) ^ (-p.1 / 2 - 1)) {p | p.2 < 1} :=
    hbase.rpow hexp (fun p hp => Or.inl (ne_of_gt (two_sub_two_pos hp)))
  have h := hfirst.mul hrpow
  exact h.congr (fun p hp => deriv_rieszFamily p.1 hp)

lemma continuousOn_iteratedDeriv_two_rieszFamily_param :
    ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv 2 (rieszFamily p.1) p.2) {p | p.2 < 1} := by
  have hbase : ContinuousOn (fun p : ℝ × ℝ => 2 - 2 * p.2) {p | p.2 < 1} := by fun_prop
  have hexp : ContinuousOn (fun p : ℝ × ℝ => -p.1 / 2 - 2) {p | p.2 < 1} := by fun_prop
  have hcoef : ContinuousOn (fun p : ℝ × ℝ => p.1 * (p.1 + 2)) {p | p.2 < 1} := by fun_prop
  have hrpow : ContinuousOn (fun p : ℝ × ℝ => (2 - 2 * p.2) ^ (-p.1 / 2 - 2)) {p | p.2 < 1} :=
    hbase.rpow hexp (fun p hp => Or.inl (ne_of_gt (two_sub_two_pos hp)))
  have h := hcoef.mul hrpow
  exact h.congr (fun p hp => iteratedDeriv_two_rieszFamily p.1 hp)

lemma tendsto_deriv_rieszFamily (t : ℝ) (ht : t < 1) :
    Tendsto (fun s : ℝ => deriv (rieszFamily s) t) (𝓝 1)
      (𝓝 (deriv (rieszFamily 1) t)) := by
  have hpos : 0 < 2 - 2 * t := two_sub_two_pos ht
  have heq : (fun s : ℝ => deriv (rieszFamily s) t) =
      fun s : ℝ => s * (2 - 2 * t) ^ (-s/2 - 1) := by
    funext s; exact deriv_rieszFamily s ht
  rw [heq, deriv_rieszFamily 1 ht]
  have hcont : Continuous (fun s : ℝ => (2 - 2 * t) ^ (-s/2 - 1)) := by
    exact (Real.continuous_const_rpow (a := 2 - 2 * t) (ne_of_gt hpos)).comp
      (by fun_prop : Continuous fun s : ℝ => -s/2 - 1)
  have hcont2 : Continuous (fun s : ℝ => s * (2 - 2 * t) ^ (-s/2 - 1)) :=
    continuous_id.mul hcont
  exact hcont2.continuousAt

lemma tendsto_iteratedDeriv_two_rieszFamily (t : ℝ) (ht : t < 1) :
    Tendsto (fun s : ℝ => iteratedDeriv 2 (rieszFamily s) t) (𝓝 1)
      (𝓝 (iteratedDeriv 2 (rieszFamily 1) t)) := by
  have hpos : 0 < 2 - 2 * t := two_sub_two_pos ht
  have heq : (fun s : ℝ => iteratedDeriv 2 (rieszFamily s) t) =
      fun s : ℝ => s * (s + 2) * (2 - 2 * t) ^ (-s/2 - 2) := by
    funext s; exact iteratedDeriv_two_rieszFamily s ht
  rw [heq, iteratedDeriv_two_rieszFamily 1 ht]
  have hcont : Continuous (fun s : ℝ => (2 - 2 * t) ^ (-s/2 - 2)) := by
    exact (Real.continuous_const_rpow (a := 2 - 2 * t) (ne_of_gt hpos)).comp
      (by fun_prop : Continuous fun s : ℝ => -s/2 - 2)
  have hcont2 : Continuous (fun s : ℝ => s * (s + 2) * (2 - 2 * t) ^ (-s/2 - 2)) :=
    (continuous_id.mul (continuous_id.add continuous_const)).mul hcont
  exact hcont2.continuousAt

lemma secondVar_eq_sum_rieszFamily (s : ℝ) (X v : Points 7) :
    secondVar (rieszFamily s) X v =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (iteratedDeriv 2 (rieszFamily s) ⟪X i, X j⟫ * (edgeD X v i j)^2 +
         deriv (rieszFamily s) ⟪X i, X j⟫ *
           (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖^2 + ‖v j‖^2))) := rfl

lemma secondVar_sub_rieszFamily_bound (X : Points 7) (hunit : UnitPoints X) (v : Points 7)
    {s : ℝ} {ε : ℝ} (hε : ∀ i j : Fin 7, i < j →
      |deriv (rieszFamily s) ⟪X i, X j⟫ - deriv (rieszFamily 1) ⟪X i, X j⟫| ≤ ε ∧
      |iteratedDeriv 2 (rieszFamily s) ⟪X i, X j⟫ -
        iteratedDeriv 2 (rieszFamily 1) ⟪X i, X j⟫| ≤ ε) :
    |secondVar (rieszFamily s) X v - secondVar (rieszFamily 1) X v| ≤
      392 * ε * ‖v‖ ^ 2 := by
  have hEq : secondVar (rieszFamily s) X v - secondVar (rieszFamily 1) X v =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        (((iteratedDeriv 2 (rieszFamily s) ⟪X i, X j⟫ -
            iteratedDeriv 2 (rieszFamily 1) ⟪X i, X j⟫) * (edgeD X v i j)^2) +
         ((deriv (rieszFamily s) ⟪X i, X j⟫ - deriv (rieszFamily 1) ⟪X i, X j⟫) *
           (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖^2 + ‖v j‖^2)))) := by
    rw [secondVar, secondVar, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hEq]
  have hterm : ∀ i j : Fin 7, i < j →
      |((iteratedDeriv 2 (rieszFamily s) ⟪X i, X j⟫ -
            iteratedDeriv 2 (rieszFamily 1) ⟪X i, X j⟫) * (edgeD X v i j)^2) +
         ((deriv (rieszFamily s) ⟪X i, X j⟫ - deriv (rieszFamily 1) ⟪X i, X j⟫) *
           (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖^2 + ‖v j‖^2)))| ≤
      8 * ε * ‖v‖ ^ 2 := by
    intro i j hij
    have h1 := (hε i j hij).1
    have h2 := (hε i j hij).2
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) h1
    have hvi : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
    have hvj : ‖v j‖ ≤ ‖v‖ := norm_le_pi_norm v j
    have hXi : ‖X i‖ = 1 := hunit i
    have hXj : ‖X j‖ = 1 := hunit j
    have hdotX : |⟪X i, X j⟫| ≤ 1 := by
      have := abs_real_inner_le_norm (X i) (X j)
      simpa [hXi, hXj] using this
    have hvi0 : 0 ≤ ‖v i‖ := norm_nonneg _
    have hvj0 : 0 ≤ ‖v j‖ := norm_nonneg _
    have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
    have hedge : |edgeD X v i j| ≤ 2 * ‖v‖ := by
      unfold edgeD
      have hA : |⟪v i, X j⟫| ≤ ‖v‖ := by
        have h := abs_real_inner_le_norm (v i) (X j)
        calc |⟪v i, X j⟫| ≤ ‖v i‖ * ‖X j‖ := h
          _ = ‖v i‖ := by rw [hXj, mul_one]
          _ ≤ ‖v‖ := hvi
      have hB : |⟪X i, v j⟫| ≤ ‖v‖ := by
        have h := abs_real_inner_le_norm (X i) (v j)
        calc |⟪X i, v j⟫| ≤ ‖X i‖ * ‖v j‖ := h
          _ = ‖v j‖ := by rw [hXi, one_mul]
          _ ≤ ‖v‖ := hvj
      calc |⟪v i, X j⟫ + ⟪X i, v j⟫| ≤ |⟪v i, X j⟫| + |⟪X i, v j⟫| := abs_add_le _ _
        _ ≤ ‖v‖ + ‖v‖ := add_le_add hA hB
        _ = 2 * ‖v‖ := by ring
    have hedge2 : (edgeD X v i j)^2 ≤ 4 * ‖v‖^2 := by
      have hsq : |edgeD X v i j|^2 ≤ (2*‖v‖)^2 :=
        pow_le_pow_left₀ (abs_nonneg _) hedge 2
      have hsq2 : (edgeD X v i j)^2 ≤ (2*‖v‖)^2 := by simpa [sq_abs] using hsq
      nlinarith [hsq2]
    have hB : |2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖^2 + ‖v j‖^2)| ≤
        4 * ‖v‖^2 := by
      have hA1 : |2 * ⟪v i, v j⟫| ≤ 2 * ‖v‖^2 := by
        have hvv : |⟪v i, v j⟫| ≤ ‖v‖^2 := by
          have h := abs_real_inner_le_norm (v i) (v j)
          have hsq : ‖v i‖ * ‖v j‖ ≤ ‖v‖ * ‖v‖ :=
            mul_le_mul hvi hvj hvj0 hv0
          calc |⟪v i, v j⟫| ≤ ‖v i‖ * ‖v j‖ := h
            _ ≤ ‖v‖ * ‖v‖ := hsq
            _ = ‖v‖^2 := by ring
        rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        nlinarith [abs_nonneg ⟪v i, v j⟫]
      have hA2 : |⟪X i, X j⟫ * (‖v i‖^2 + ‖v j‖^2)| ≤ 2 * ‖v‖^2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v i‖^2 + ‖v j‖^2)]
        have hsum : ‖v i‖^2 + ‖v j‖^2 ≤ 2 * ‖v‖^2 := by
          nlinarith [sq_nonneg (‖v i‖), sq_nonneg (‖v j‖), hvi, hvj, hvi0, hvj0]
        have hle := mul_le_mul hdotX hsum (by positivity) (by norm_num)
        calc |⟪X i, X j⟫| * (‖v i‖^2 + ‖v j‖^2) ≤ 1 * (2 * ‖v‖^2) := hle
          _ = 2 * ‖v‖^2 := by ring
      calc |2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖^2 + ‖v j‖^2)|
          ≤ |2 * ⟪v i, v j⟫| + |⟪X i, X j⟫ * (‖v i‖^2 + ‖v j‖^2)| := abs_sub _ _
        _ ≤ 2 * ‖v‖^2 + 2 * ‖v‖^2 := add_le_add hA1 hA2
        _ = 4 * ‖v‖^2 := by ring
    have hA' : |(iteratedDeriv 2 (rieszFamily s) ⟪X i, X j⟫ -
            iteratedDeriv 2 (rieszFamily 1) ⟪X i, X j⟫) * (edgeD X v i j)^2| ≤
        4 * ε * ‖v‖^2 := by
      rw [abs_mul, abs_pow]
      calc |iteratedDeriv 2 (rieszFamily s) ⟪X i, X j⟫ -
            iteratedDeriv 2 (rieszFamily 1) ⟪X i, X j⟫| * |edgeD X v i j|^2
          ≤ ε * (2 * ‖v‖)^2 :=
            mul_le_mul h2 (pow_le_pow_left₀ (abs_nonneg _) hedge 2) (sq_nonneg _) hε0
        _ = 4 * ε * ‖v‖^2 := by ring
    have hB' : |(deriv (rieszFamily s) ⟪X i, X j⟫ - deriv (rieszFamily 1) ⟪X i, X j⟫) *
           (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖^2 + ‖v j‖^2))| ≤
        4 * ε * ‖v‖^2 := by
      rw [abs_mul]
      have := mul_le_mul h1 hB (abs_nonneg _) hε0
      nlinarith [abs_nonneg (deriv (rieszFamily s) ⟪X i, X j⟫ - deriv (rieszFamily 1) ⟪X i, X j⟫)]
    calc |((iteratedDeriv 2 (rieszFamily s) ⟪X i, X j⟫ -
            iteratedDeriv 2 (rieszFamily 1) ⟪X i, X j⟫) * (edgeD X v i j)^2) +
         ((deriv (rieszFamily s) ⟪X i, X j⟫ - deriv (rieszFamily 1) ⟪X i, X j⟫) *
           (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖^2 + ‖v j‖^2)))|
        ≤ |(iteratedDeriv 2 (rieszFamily s) ⟪X i, X j⟫ -
            iteratedDeriv 2 (rieszFamily 1) ⟪X i, X j⟫) * (edgeD X v i j)^2| +
          |(deriv (rieszFamily s) ⟪X i, X j⟫ - deriv (rieszFamily 1) ⟪X i, X j⟫) *
           (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖^2 + ‖v j‖^2))| := abs_add_le _ _
      _ ≤ 4 * ε * ‖v‖^2 + 4 * ε * ‖v‖^2 := add_le_add hA' hB'
      _ = 8 * ε * ‖v‖^2 := by ring
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε 0 1 (by norm_num)).1
  have hcard : ∀ i : Fin 7, (Finset.univ.filter (fun j : Fin 7 => i < j)).card ≤ 7 := by
    intro i
    exact (Finset.card_filter_le _ _).trans (by simp)
  calc |∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        (((iteratedDeriv 2 (rieszFamily s) ⟪X i, X j⟫ -
            iteratedDeriv 2 (rieszFamily 1) ⟪X i, X j⟫) * (edgeD X v i j)^2) +
         ((deriv (rieszFamily s) ⟪X i, X j⟫ - deriv (rieszFamily 1) ⟪X i, X j⟫) *
           (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖^2 + ‖v j‖^2))))|
      ≤ ∑ i : Fin 7, |∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          (((iteratedDeriv 2 (rieszFamily s) ⟪X i, X j⟫ -
            iteratedDeriv 2 (rieszFamily 1) ⟪X i, X j⟫) * (edgeD X v i j)^2) +
         ((deriv (rieszFamily s) ⟪X i, X j⟫ - deriv (rieszFamily 1) ⟪X i, X j⟫) *
           (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖^2 + ‖v j‖^2))))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          |(((iteratedDeriv 2 (rieszFamily s) ⟪X i, X j⟫ -
            iteratedDeriv 2 (rieszFamily 1) ⟪X i, X j⟫) * (edgeD X v i j)^2) +
         ((deriv (rieszFamily s) ⟪X i, X j⟫ - deriv (rieszFamily 1) ⟪X i, X j⟫) *
           (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖^2 + ‖v j‖^2))))| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), 8 * ε * ‖v‖^2 := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j hj
      exact hterm i j (Finset.mem_filter.mp hj).2
    _ = ∑ i : Fin 7, ((Finset.univ.filter (fun j : Fin 7 => i < j)).card : ℝ) * (8 * ε * ‖v‖^2) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i : Fin 7, (7 : ℝ) * (8 * ε * ‖v‖^2) := by
      apply Finset.sum_le_sum; intro i _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i) (by positivity)
    _ = 392 * ε * ‖v‖^2 := by
      simp; ring


lemma continuous_secondVar (f : ℝ → ℝ) (X : Points 7) :
    Continuous (fun v : Points 7 => secondVar f X v) := by
  unfold secondVar edgeD
  fun_prop

lemma secondVar_smul (f : ℝ → ℝ) (X v : Points 7) (c : ℝ) :
    secondVar f X (c • v) = c^2 * secondVar f X v := by
  unfold secondVar edgeD
  simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  ring

lemma secondVar_pos_persists
    (X : Points 7) (hunit : UnitPoints X)
    (hinner : ∀ i j : Fin 7, i < j → ⟪X i, X j⟫ < 1)
    (L : Vec 11 →ₗ[ℝ] Points 7)
    (hpos : ∀ z : Vec 11, z ≠ 0 → 0 < secondVar (rieszFamily 1) X (L z)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ s : ℝ, |s - 1| < δ →
      ∀ z : Vec 11, lam * ‖z‖ ^ 2 ≤ secondVar (rieszFamily s) X (L z) := by
  classical
  let Lc : Vec 11 →L[ℝ] Points 7 := LinearMap.toContinuousLinearMap L
  have hLc : ∀ z, Lc z = L z := by intro z; rfl
  let Q1 : Vec 11 → ℝ := fun z => secondVar (rieszFamily 1) X (L z)
  have hQ1cont : Continuous Q1 := by
    have := (continuous_secondVar (rieszFamily 1) X).comp Lc.continuous
    simpa [Q1, hLc, Function.comp_def] using this
  let S : Set (Vec 11) := Metric.sphere (0 : Vec 11) 1
  have hScomp : IsCompact S := isCompact_sphere 0 1
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨z0, hz0S, hz0min⟩ := hScomp.exists_isMinOn hSne hQ1cont.continuousOn
  have hz0norm : ‖z0‖ = 1 := by simpa [S, Metric.mem_sphere] using hz0S
  have hz0ne : z0 ≠ 0 := by intro h; simp [h] at hz0norm
  have hmpos : 0 < Q1 z0 := hpos z0 hz0ne
  have hQ1_zero : Q1 0 = 0 := by
    simp [Q1, secondVar, edgeD]
  have hQ1_lower : ∀ z : Vec 11, Q1 z0 * ‖z‖ ^ 2 ≤ Q1 z := by
    intro z
    by_cases hz : z = 0
    · subst z; simp [hQ1_zero]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hmem : (‖z‖⁻¹ • z) ∈ S := by
        simp [S, norm_smul, abs_of_pos hzn, inv_mul_cancel₀ hzn.ne']
      have hle : Q1 z0 ≤ Q1 (‖z‖⁻¹ • z) := hz0min hmem
      have hhom : Q1 (‖z‖⁻¹ • z) = (‖z‖⁻¹)^2 * Q1 z := by
        simp only [Q1, map_smul]
        rw [secondVar_smul]
      rw [hhom] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖z‖)
      have hcancel : (‖z‖⁻¹)^2 * Q1 z * ‖z‖^2 = Q1 z := by
        have hsq : ‖z‖^2 ≠ 0 := by positivity
        field_simp [hzn.ne']
      linarith [hmul, hcancel]
  let eps : ℝ := Q1 z0 / (784 * (‖Lc‖ ^ 2 + 1))
  have hepspos : 0 < eps := by
    apply div_pos hmpos
    positivity
  have hevent : ∀ᶠ s in 𝓝 (1 : ℝ),
      ∀ i j : Fin 7, i < j →
        |deriv (rieszFamily s) ⟪X i, X j⟫ - deriv (rieszFamily 1) ⟪X i, X j⟫| ≤ eps ∧
        |iteratedDeriv 2 (rieszFamily s) ⟪X i, X j⟫ -
          iteratedDeriv 2 (rieszFamily 1) ⟪X i, X j⟫| ≤ eps := by
    have hpair : ∀ p ∈ Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2),
        ∀ᶠ s in 𝓝 (1 : ℝ),
          |deriv (rieszFamily s) ⟪X p.1, X p.2⟫ -
              deriv (rieszFamily 1) ⟪X p.1, X p.2⟫| ≤ eps ∧
          |iteratedDeriv 2 (rieszFamily s) ⟪X p.1, X p.2⟫ -
              iteratedDeriv 2 (rieszFamily 1) ⟪X p.1, X p.2⟫| ≤ eps := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have ht : ⟪X p.1, X p.2⟫ < 1 := hinner p.1 p.2 hlt
      have hA := (Metric.tendsto_nhds.mp (tendsto_deriv_rieszFamily _ ht)) eps hepspos
      have hB := (Metric.tendsto_nhds.mp (tendsto_iteratedDeriv_two_rieszFamily _ ht)) eps hepspos
      filter_upwards [hA, hB] with s hsA hsB
      rw [Real.dist_eq] at hsA hsB
      exact ⟨le_of_lt hsA, le_of_lt hsB⟩
    have hall := (Filter.eventually_all_finset _).mpr hpair
    filter_upwards [hall] with s hs i j hij
    exact hs (i, j) (by simp [hij])
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨δ, hδpos, Q1 z0 / 2, by positivity, ?_⟩
  intro s hs z
  have hdist : dist s (1 : ℝ) < δ := by
    rw [Real.dist_eq]; simpa [abs_sub_comm] using hs
  have hprop := hδ hdist
  have hdiff := secondVar_sub_rieszFamily_bound X hunit (L z) (s := s) (ε := eps)
    (fun i j hij => hprop i j hij)
  have hLzbound : ‖L z‖ ≤ ‖Lc‖ * ‖z‖ := by
    simpa [hLc] using ContinuousLinearMap.le_opNorm Lc z
  have hLzsq : ‖L z‖ ^ 2 ≤ ‖Lc‖ ^ 2 * ‖z‖ ^ 2 := by
    have h1 : ‖L z‖ ^ 2 ≤ (‖Lc‖ * ‖z‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hLzbound 2
    nlinarith [h1]
  have hdiff' : |secondVar (rieszFamily s) X (L z) - Q1 z| ≤
      392 * eps * (‖Lc‖ ^ 2 * ‖z‖ ^ 2) := by
    refine hdiff.trans ?_
    have h392 : 0 ≤ 392 * eps := by positivity
    exact mul_le_mul_of_nonneg_left hLzsq h392
  have hneg : Q1 z - |secondVar (rieszFamily s) X (L z) - Q1 z| ≤
      secondVar (rieszFamily s) X (L z) := by
    have := neg_abs_le (secondVar (rieszFamily s) X (L z) - Q1 z)
    linarith
  have hcoef : 392 * eps * (‖Lc‖ ^ 2) ≤ Q1 z0 / 2 := by
    have hCpos : 0 < ‖Lc‖ ^ 2 + 1 := by positivity
    have heq : 392 * eps * (‖Lc‖ ^ 2) =
        (Q1 z0 / 2) * (‖Lc‖ ^ 2 / (‖Lc‖ ^ 2 + 1)) := by
      dsimp [eps]
      field_simp [hCpos.ne']
      ring
    rw [heq]
    have hfrac : ‖Lc‖ ^ 2 / (‖Lc‖ ^ 2 + 1) ≤ 1 := by
      rw [div_le_one hCpos]
      linarith
    have hqpos : 0 ≤ Q1 z0 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hfrac hqpos]
  calc Q1 z0 / 2 * ‖z‖ ^ 2
      ≤ (Q1 z0 - 392 * eps * ‖Lc‖ ^ 2) * ‖z‖ ^ 2 := by
        have : Q1 z0 / 2 ≤ Q1 z0 - 392 * eps * ‖Lc‖ ^ 2 := by linarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    _ = Q1 z0 * ‖z‖ ^ 2 - 392 * eps * (‖Lc‖ ^ 2 * ‖z‖ ^ 2) := by ring
    _ ≤ Q1 z - |secondVar (rieszFamily s) X (L z) - Q1 z| := by
      have h1 := hQ1_lower z
      linarith [hdiff']
    _ ≤ secondVar (rieszFamily s) X (L z) := hneg

end M609Param
end Sphere.Proofs

/- Consolidated from SphereWork/M609/M3.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Proofs.M609M3
open Sphere.Tasks

/-! Basic coordinates and exact pentagon trigonometry. -/
def tau : ℝ := 2*Real.pi/5

lemma inner_xyz (a b c d e f : ℝ) :
    ⟪xyz a b c, xyz d e f⟫ = a*d + b*e + c*f := by
  simp [xyz, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

lemma inner_xyz_left (a b c : ℝ) (v : E) :
    ⟪xyz a b c, v⟫ = a*v 0 + b*v 1 + c*v 2 := by
  simp [xyz, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

lemma inner_xyz_right (a b c : ℝ) (v : E) :
    ⟪v, xyz a b c⟫ = v 0*a + v 1*b + v 2*c := by
  rw [real_inner_comm, inner_xyz_left]; ring

lemma norm_xyz_sq (a b c : ℝ) : ‖xyz a b c‖^2 = a^2+b^2+c^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]; ring

lemma norm_xyz_eq_one {a b c : ℝ} (h : a^2+b^2+c^2=1) : ‖xyz a b c‖ = 1 := by
  have hsq : ‖xyz a b c‖^2 = 1 := by rw [norm_xyz_sq]; exact h
  nlinarith [norm_nonneg (xyz a b c)]

lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h := sqrt5_sq; nlinarith [sqrt5_pos]

lemma sqrt5_gt_two : 2 < Real.sqrt 5 := by
  have h := sqrt5_sq; nlinarith [sqrt5_pos]

lemma cos_tau : Real.cos tau = pentCos := by
  unfold tau pentCos
  have hτ : 2*Real.pi/5 = 2*(Real.pi/5) := by ring
  rw [hτ, Real.cos_two_mul, Real.cos_pi_div_five]
  have hs := Real.sin_sq_add_cos_sq (Real.pi/5)
  rw [Real.cos_pi_div_five] at hs
  nlinarith [sqrt5_sq]

lemma cos_two_tau : Real.cos (2*tau) = pentFar := by
  rw [Real.cos_two_mul, cos_tau]
  unfold pentCos pentFar
  nlinarith [sqrt5_sq]

lemma cos_three_tau : Real.cos (3*tau) = pentFar := by
  have h : (3:ℝ)*tau = Real.pi/5 + Real.pi := by unfold tau; ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_five]
  unfold pentFar; ring

lemma cos_four_tau : Real.cos (4*tau) = pentCos := by
  have h : (4:ℝ)*tau = 2*Real.pi - tau := by unfold tau; ring
  rw [h, Real.cos_two_pi_sub, cos_tau]

lemma sin_three_tau : Real.sin (3*tau) = - Real.sin (2*tau) := by
  have h : (3:ℝ)*tau = 2*Real.pi - 2*tau := by unfold tau; ring
  rw [h, Real.sin_two_pi_sub]

lemma sin_four_tau : Real.sin (4*tau) = - Real.sin tau := by
  have h : (4:ℝ)*tau = 2*Real.pi - tau := by unfold tau; ring
  rw [h, Real.sin_two_pi_sub]

lemma sum_cos_fin5 : (∑ k : Fin 5, Real.cos ((k.val:ℝ) * tau)) = 0 := by
  rw [Fin.sum_univ_five]
  have h0 : ((0:Fin 5).val:ℝ)*tau = 0 := by simp
  have h1 : ((1:Fin 5).val:ℝ)*tau = tau := by simp
  have h2 : ((2:Fin 5).val:ℝ)*tau = 2*tau := by simp
  have h3 : ((3:Fin 5).val:ℝ)*tau = 3*tau := by simp
  have h4 : ((4:Fin 5).val:ℝ)*tau = 4*tau := by simp
  rw [h0,h1,h2,h3,h4, Real.cos_zero, cos_tau, cos_two_tau, cos_three_tau, cos_four_tau]
  unfold pentCos pentFar
  nlinarith [sqrt5_sq]

lemma sum_sin_fin5 : (∑ k : Fin 5, Real.sin ((k.val:ℝ) * tau)) = 0 := by
  rw [Fin.sum_univ_five]
  have h0 : ((0:Fin 5).val:ℝ)*tau = 0 := by simp
  have h1 : ((1:Fin 5).val:ℝ)*tau = tau := by simp
  have h2 : ((2:Fin 5).val:ℝ)*tau = 2*tau := by simp
  have h3 : ((3:Fin 5).val:ℝ)*tau = 3*tau := by simp
  have h4 : ((4:Fin 5).val:ℝ)*tau = 4*tau := by simp
  rw [h0,h1,h2,h3,h4, Real.sin_zero, sin_three_tau, sin_four_tau]
  ring


def bp (k : Fin 5) : Fin 7 := ⟨k.val + 2, by omega⟩

lemma bipyramid_zero : bipyramid (0 : Fin 7) = xyz 0 0 1 := by
  simp [bipyramid]

lemma bipyramid_one : bipyramid (1 : Fin 7) = xyz 0 0 (-1) := by
  simp [bipyramid]

lemma bipyramid_bp (k : Fin 5) :
    bipyramid (bp k) = xyz (Real.cos ((k.val:ℝ)*tau)) (Real.sin ((k.val:ℝ)*tau)) 0 := by
  have h0 : (bp k).val ≠ 0 := by simp [bp]
  have h1 : (bp k).val ≠ 1 := by simp [bp]
  simp only [bipyramid, h0, h1, if_false, polar, bp]
  unfold tau
  norm_num

lemma bipyramid_unit (i : Fin 7) : ‖bipyramid i‖ = 1 := by
  fin_cases i
  · change ‖bipyramid (0:Fin 7)‖ = 1
    rw [bipyramid_zero]; exact norm_xyz_eq_one (by norm_num)
  · change ‖bipyramid (1:Fin 7)‖ = 1
    rw [bipyramid_one]; exact norm_xyz_eq_one (by norm_num)
  · change ‖bipyramid (bp 0)‖ = 1
    rw [bipyramid_bp 0]
    apply norm_xyz_eq_one
    norm_num
  · change ‖bipyramid (bp 1)‖ = 1
    rw [bipyramid_bp 1]
    apply norm_xyz_eq_one
    norm_num
  · change ‖bipyramid (bp 2)‖ = 1
    rw [bipyramid_bp 2]
    apply norm_xyz_eq_one
    norm_num
  · change ‖bipyramid (bp 3)‖ = 1
    rw [bipyramid_bp 3]
    apply norm_xyz_eq_one
    norm_num
  · change ‖bipyramid (bp 4)‖ = 1
    rw [bipyramid_bp 4]
    apply norm_xyz_eq_one
    norm_num


lemma sin_tau_pos : 0 < Real.sin tau := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold tau; positivity
  · unfold tau; nlinarith [Real.pi_pos]

lemma sin_two_tau_pos : 0 < Real.sin (2*tau) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold tau; positivity
  · unfold tau; nlinarith [Real.pi_pos]

lemma pentCos_lt_one : pentCos < 1 := by
  unfold pentCos; linarith [sqrt5_lt_three]

lemma pentFar_lt_one : pentFar < 1 := by
  unfold pentFar; linarith [sqrt5_pos]

lemma pentCos_ne_pentFar : pentCos ≠ pentFar := by
  unfold pentCos pentFar
  intro h
  have : Real.sqrt 5 = 0 := by linarith
  exact (ne_of_gt sqrt5_pos) this

lemma equator_inj (k l : Fin 5) :
    xyz (Real.cos ((k.val:ℝ)*tau)) (Real.sin ((k.val:ℝ)*tau)) 0 =
    xyz (Real.cos ((l.val:ℝ)*tau)) (Real.sin ((l.val:ℝ)*tau)) 0 → k = l := by
  intro h
  have hx : Real.cos ((k.val:ℝ)*tau) = Real.cos ((l.val:ℝ)*tau) := by
    simpa [xyz] using congrArg (fun p : E => p 0) h
  have hy : Real.sin ((k.val:ℝ)*tau) = Real.sin ((l.val:ℝ)*tau) := by
    simpa [xyz] using congrArg (fun p : E => p 1) h
  have hcos : Real.cos ((k.val:ℝ)*tau - (l.val:ℝ)*tau) = 1 := by
    rw [Real.cos_sub, hx, hy]
    have hs := Real.sin_sq_add_cos_sq ((l.val:ℝ)*tau)
    nlinarith
  have hk0 : 0 ≤ (k.val:ℝ)*tau := mul_nonneg (Nat.cast_nonneg _) (by unfold tau; positivity)
  have hk1 : (k.val:ℝ)*tau < 2*Real.pi := by
    have hk : (k.val:ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    unfold tau
    nlinarith [Real.pi_pos]
  have hl0 : 0 ≤ (l.val:ℝ)*tau := mul_nonneg (Nat.cast_nonneg _) (by unfold tau; positivity)
  have hl1 : (l.val:ℝ)*tau < 2*Real.pi := by
    have hl : (l.val:ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ l.isLt
    unfold tau
    nlinarith [Real.pi_pos]
  have hsub : (k.val:ℝ)*tau - (l.val:ℝ)*tau = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp hcos
  have htau : tau ≠ 0 := by unfold tau; positivity
  have hkl : (k.val:ℝ) = (l.val:ℝ) := by
    have := sub_eq_zero.mp hsub
    exact mul_right_cancel₀ htau this
  exact Fin.ext (by exact_mod_cast hkl)

lemma eq_zero_or_one_or_bp (i : Fin 7) : i = 0 ∨ i = 1 ∨ ∃ k : Fin 5, i = bp k := by
  fin_cases i
  · left; rfl
  · right; left; rfl
  · right; right; exact ⟨0, by ext; simp [bp]⟩
  · right; right; exact ⟨1, by ext; simp [bp]⟩
  · right; right; exact ⟨2, by ext; simp [bp]⟩
  · right; right; exact ⟨3, by ext; simp [bp]⟩
  · right; right; exact ⟨4, by ext; simp [bp]⟩

lemma bipyramid_injective : Function.Injective bipyramid := by
  intro i j hij
  rcases eq_zero_or_one_or_bp i with rfl | rfl | ⟨k,rfl⟩
  · rcases eq_zero_or_one_or_bp j with rfl | rfl | ⟨l,rfl⟩
    · rfl
    · exfalso
      have h := congrArg (fun p : E => p 2) hij
      simp [bipyramid_zero, bipyramid_one, xyz] at h
      norm_num at h
    · exfalso
      have h := congrArg (fun p : E => p 2) hij
      simp [bipyramid_zero, bipyramid_bp, xyz] at h
  · rcases eq_zero_or_one_or_bp j with rfl | rfl | ⟨l,rfl⟩
    · exfalso
      have h := congrArg (fun p : E => p 2) hij
      simp [bipyramid_zero, bipyramid_one, xyz] at h
      norm_num at h
    · rfl
    · exfalso
      have h := congrArg (fun p : E => p 2) hij
      simp [bipyramid_one, bipyramid_bp, xyz] at h
  · rcases eq_zero_or_one_or_bp j with rfl | rfl | ⟨l,rfl⟩
    · exfalso
      have h := congrArg (fun p : E => p 2) hij
      simp [bipyramid_zero, bipyramid_bp, xyz] at h
    · exfalso
      have h := congrArg (fun p : E => p 2) hij
      simp [bipyramid_one, bipyramid_bp, xyz] at h
    · have hE : bipyramid (bp k) = bipyramid (bp l) := hij
      rw [bipyramid_bp, bipyramid_bp] at hE
      have hkl := equator_inj k l hE
      rw [hkl]

lemma bipyramid_configuration : Configuration bipyramid :=
  ⟨bipyramid_injective, bipyramid_unit⟩


/-! Tangent coordinates at the bipyramid. -/
def ax (v : Points 7) (k : Fin 5) : ℝ :=
  - Real.sin ((k.val:ℝ)*tau) * (v (bp k) 0) + Real.cos ((k.val:ℝ)*tau) * (v (bp k) 1)
def bz (v : Points 7) (k : Fin 5) : ℝ := v (bp k) 2

def cpx (v : Points 7) : ℝ := v 0 0
def cpy (v : Points 7) : ℝ := v 0 1
def cmx (v : Points 7) : ℝ := v 1 0
def cmy (v : Points 7) : ℝ := v 1 1

lemma reconstruct2 (c s Vx Vy : ℝ) (hc : c^2 + s^2 = 1) (ht : c*Vx + s*Vy = 0) :
    Vx = -(-s*Vx + c*Vy)*s ∧ Vy = (-s*Vx + c*Vy)*c := by
  constructor
  · linear_combination c * ht - Vx * hc
  · linear_combination s * ht - Vy * hc

lemma reconstruct_eq (v : Points 7) (k : Fin 5)
    (ht : ⟪bipyramid (bp k), v (bp k)⟫ = 0) :
    v (bp k) = xyz (-(ax v k) * Real.sin ((k.val:ℝ)*tau))
                   ((ax v k) * Real.cos ((k.val:ℝ)*tau)) (bz v k) := by
  let c := Real.cos ((k.val:ℝ)*tau)
  let s := Real.sin ((k.val:ℝ)*tau)
  have ht' : c * (v (bp k)) 0 + s * (v (bp k)) 1 = 0 := by
    simpa [c, s, inner_xyz_left, bipyramid_bp] using ht
  have hs := Real.sin_sq_add_cos_sq ((k.val:ℝ)*tau)
  have hrc : c^2 + s^2 = 1 := by dsimp [c,s]; nlinarith [hs]
  have h2 := reconstruct2 c s ((v (bp k)) 0) ((v (bp k)) 1) hrc ht'
  apply PiLp.ext
  intro d
  fin_cases d
  · change (v (bp k)) 0 = -(-s*(v (bp k)) 0 + c*(v (bp k)) 1)*s
    exact h2.1
  · change (v (bp k)) 1 = (-s*(v (bp k)) 0 + c*(v (bp k)) 1)*c
    exact h2.2
  · rfl

lemma tangent_pole0 (v : Points 7) (hv : Tangent bipyramid v) : (v 0) 2 = 0 := by
  have h := hv 0
  have h' : (0:ℝ)*v 0 0 + 0*v 0 1 + 1*v 0 2 = 0 := by
    simpa [Tangent, bipyramid_zero, inner_xyz_left] using h
  linarith

lemma tangent_pole1 (v : Points 7) (hv : Tangent bipyramid v) : (v 1) 2 = 0 := by
  have h := hv 1
  have h' : (0:ℝ)*v 1 0 + 0*v 1 1 + (-1)*v 1 2 = 0 := by
    simpa [Tangent, bipyramid_one, inner_xyz_left] using h
  linarith

lemma tangent_eq_equator (v : Points 7) (hv : Tangent bipyramid v) (k : Fin 5) :
    ⟪bipyramid (bp k), v (bp k)⟫ = 0 := hv (bp k)


lemma inner_bip_01 : ⟪bipyramid (0:Fin 7), bipyramid (1:Fin 7)⟫ = -1 := by
  rw [bipyramid_zero, bipyramid_one, inner_xyz]; norm_num

lemma inner_bip_pole0_eq (k : Fin 5) :
    ⟪bipyramid (0:Fin 7), bipyramid (bp k)⟫ = 0 := by
  rw [bipyramid_zero, bipyramid_bp, inner_xyz]; ring

lemma inner_bip_pole1_eq (k : Fin 5) :
    ⟪bipyramid (1:Fin 7), bipyramid (bp k)⟫ = 0 := by
  rw [bipyramid_one, bipyramid_bp, inner_xyz]; ring

lemma inner_bip_eq (k l : Fin 5) :
    ⟪bipyramid (bp k), bipyramid (bp l)⟫ =
      Real.cos (((l.val:ℝ) - (k.val:ℝ))*tau) := by
  rw [bipyramid_bp, bipyramid_bp, inner_xyz]
  have h := Real.cos_sub ((l.val:ℝ)*tau) ((k.val:ℝ)*tau)
  rw [show (l.val:ℝ)*tau - (k.val:ℝ)*tau = ((l.val:ℝ)-(k.val:ℝ))*tau by ring] at h
  rw [h]
  ring

lemma edgeD_pole_pole (v : Points 7) (hv : Tangent bipyramid v) :
    edgeD bipyramid v 0 1 = 0 := by
  have h0 := tangent_pole0 v hv
  have h1 := tangent_pole1 v hv
  simp only [edgeD, bipyramid_zero, bipyramid_one, inner_xyz_left, inner_xyz_right]
  linarith

lemma edgeD_pole0_eq (v : Points 7) (k : Fin 5) :
    edgeD bipyramid v 0 (bp k) =
      cpx v * Real.cos ((k.val:ℝ)*tau) + cpy v * Real.sin ((k.val:ℝ)*tau) + bz v k := by
  simp only [edgeD, bipyramid_zero, bipyramid_bp, inner_xyz_left, inner_xyz_right, cpx, cpy, bz]
  ring

lemma edgeD_pole1_eq (v : Points 7) (k : Fin 5) :
    edgeD bipyramid v 1 (bp k) =
      cmx v * Real.cos ((k.val:ℝ)*tau) + cmy v * Real.sin ((k.val:ℝ)*tau) - bz v k := by
  simp only [edgeD, bipyramid_one, bipyramid_bp, inner_xyz_left, inner_xyz_right, cmx, cmy, bz]
  ring

lemma edgeD_equator_eq (v : Points 7) (hv : Tangent bipyramid v) (k l : Fin 5) :
    edgeD bipyramid v (bp k) (bp l) =
      (ax v k - ax v l) * Real.sin (((l.val:ℝ) - (k.val:ℝ))*tau) := by
  have hk := reconstruct_eq v k (tangent_eq_equator v hv k)
  have hl := reconstruct_eq v l (tangent_eq_equator v hv l)
  simp only [edgeD, bipyramid_bp, hk, hl, inner_xyz]
  have hs := Real.sin_sub ((l.val:ℝ)*tau) ((k.val:ℝ)*tau)
  rw [show (l.val:ℝ)*tau - (k.val:ℝ)*tau = ((l.val:ℝ)-(k.val:ℝ))*tau by ring] at hs
  rw [hs]
  ring


lemma sum_fin5_bp (G : Fin 7 → ℝ) :
    (∑ k : Fin 5, G (bp k)) = G 2 + G 3 + G 4 + G 5 + G 6 := by
  rw [Fin.sum_univ_five]
  simp [bp]

lemma pole_equator_sum_zero (x0 y0 x1 y1 : ℝ) (b : Fin 5 → ℝ) :
    (∑ k : Fin 5, (x0 * Real.cos ((k.val:ℝ)*tau) + y0 * Real.sin ((k.val:ℝ)*tau) + b k)) +
    (∑ k : Fin 5, (x1 * Real.cos ((k.val:ℝ)*tau) + y1 * Real.sin ((k.val:ℝ)*tau) - b k)) = 0 := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_cos_fin5, sum_sin_fin5]
  ring

lemma equator_sum_zero (a : Fin 5 → ℝ) (d1 d2 : ℝ) :
    d1 * (((a 0 - a 1) * Real.sin (((1:Fin 5).val:ℝ)*tau - ((0:Fin 5).val:ℝ)*tau)) +
          ((a 1 - a 2) * Real.sin (((2:Fin 5).val:ℝ)*tau - ((1:Fin 5).val:ℝ)*tau)) +
          ((a 2 - a 3) * Real.sin (((3:Fin 5).val:ℝ)*tau - ((2:Fin 5).val:ℝ)*tau)) +
          ((a 3 - a 4) * Real.sin (((4:Fin 5).val:ℝ)*tau - ((3:Fin 5).val:ℝ)*tau)) +
          ((a 0 - a 4) * Real.sin (((4:Fin 5).val:ℝ)*tau - ((0:Fin 5).val:ℝ)*tau))) +
    d2 * (((a 0 - a 2) * Real.sin (((2:Fin 5).val:ℝ)*tau - ((0:Fin 5).val:ℝ)*tau)) +
          ((a 1 - a 3) * Real.sin (((3:Fin 5).val:ℝ)*tau - ((1:Fin 5).val:ℝ)*tau)) +
          ((a 2 - a 4) * Real.sin (((4:Fin 5).val:ℝ)*tau - ((2:Fin 5).val:ℝ)*tau)) +
          ((a 0 - a 3) * Real.sin (((3:Fin 5).val:ℝ)*tau - ((0:Fin 5).val:ℝ)*tau)) +
          ((a 1 - a 4) * Real.sin (((4:Fin 5).val:ℝ)*tau - ((1:Fin 5).val:ℝ)*tau))) = 0 := by
  norm_num
  ring_nf
  have h3 : Real.sin (tau * 3) = - Real.sin (tau * 2) := by
    rw [mul_comm tau 3, mul_comm tau 2, sin_three_tau]
  have h4 : Real.sin (tau * 4) = - Real.sin tau := by
    rw [mul_comm tau 4, sin_four_tau]
  rw [h3, h4]
  ring


lemma sum_pairs_seven (F : Fin 7 → Fin 7 → ℝ) :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j)
      = F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6
      + F 1 2 + F 1 3 + F 1 4 + F 1 5 + F 1 6
      + F 2 3 + F 2 4 + F 2 5 + F 2 6
      + F 3 4 + F 3 5 + F 3 6
      + F 4 5 + F 4 6 + F 5 6 := by
  simp only [Fin.sum_univ_seven, Finset.sum_filter]
  simp
  ring

lemma firstVar_bipyramid_eq_zero (f : ℝ → ℝ) (v : Points 7) (hv : Tangent bipyramid v) :
    firstVar f bipyramid v = 0 := by
  let F : Fin 7 → Fin 7 → ℝ := fun i j =>
    deriv f ⟪bipyramid i, bipyramid j⟫ * edgeD bipyramid v i j
  change (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j) = 0
  rw [sum_pairs_seven]
  have h01 : F 0 1 = 0 := by
    simp only [F, inner_bip_01, edgeD_pole_pole v hv, mul_zero]
  have hp0 : F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6 =
      deriv f 0 * (∑ k : Fin 5,
        (cpx v * Real.cos ((k.val:ℝ)*tau) + cpy v * Real.sin ((k.val:ℝ)*tau) + bz v k)) := by
    rw [← sum_fin5_bp (fun i => F 0 i)]
    simp only [F, inner_bip_pole0_eq, edgeD_pole0_eq, Finset.mul_sum]
  have hp1 : F 1 2 + F 1 3 + F 1 4 + F 1 5 + F 1 6 =
      deriv f 0 * (∑ k : Fin 5,
        (cmx v * Real.cos ((k.val:ℝ)*tau) + cmy v * Real.sin ((k.val:ℝ)*tau) - bz v k)) := by
    rw [← sum_fin5_bp (fun i => F 1 i)]
    simp only [F, inner_bip_pole1_eq, edgeD_pole1_eq, Finset.mul_sum]
  have hbp : (F 2 3 + F 2 4 + F 2 5 + F 2 6 + F 3 4 + F 3 5 + F 3 6 +
      F 4 5 + F 4 6 + F 5 6) =
      (F (bp 0) (bp 1) + F (bp 0) (bp 2) + F (bp 0) (bp 3) + F (bp 0) (bp 4) +
       F (bp 1) (bp 2) + F (bp 1) (bp 3) + F (bp 1) (bp 4) +
       F (bp 2) (bp 3) + F (bp 2) (bp 4) + F (bp 3) (bp 4)) := by
    simp [bp]
  have htot : (F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6
      + F 1 2 + F 1 3 + F 1 4 + F 1 5 + F 1 6
      + F 2 3 + F 2 4 + F 2 5 + F 2 6
      + F 3 4 + F 3 5 + F 3 6
      + F 4 5 + F 4 6 + F 5 6) =
      F 0 1 + (F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6)
      + (F 1 2 + F 1 3 + F 1 4 + F 1 5 + F 1 6)
      + (F 2 3 + F 2 4 + F 2 5 + F 2 6 + F 3 4 + F 3 5 + F 3 6
         + F 4 5 + F 4 6 + F 5 6) := by ring
  rw [htot, h01, hp0, hp1, hbp]
  have heq : (F (bp 0) (bp 1) + F (bp 0) (bp 2) + F (bp 0) (bp 3) + F (bp 0) (bp 4) +
       F (bp 1) (bp 2) + F (bp 1) (bp 3) + F (bp 1) (bp 4) +
       F (bp 2) (bp 3) + F (bp 2) (bp 4) + F (bp 3) (bp 4)) =
      deriv f pentCos * (
          ((ax v 0 - ax v 1) * Real.sin (((1:Fin 5).val:ℝ)*tau - ((0:Fin 5).val:ℝ)*tau)) +
          ((ax v 1 - ax v 2) * Real.sin (((2:Fin 5).val:ℝ)*tau - ((1:Fin 5).val:ℝ)*tau)) +
          ((ax v 2 - ax v 3) * Real.sin (((3:Fin 5).val:ℝ)*tau - ((2:Fin 5).val:ℝ)*tau)) +
          ((ax v 3 - ax v 4) * Real.sin (((4:Fin 5).val:ℝ)*tau - ((3:Fin 5).val:ℝ)*tau)) +
          ((ax v 0 - ax v 4) * Real.sin (((4:Fin 5).val:ℝ)*tau - ((0:Fin 5).val:ℝ)*tau))) +
      deriv f pentFar * (
          ((ax v 0 - ax v 2) * Real.sin (((2:Fin 5).val:ℝ)*tau - ((0:Fin 5).val:ℝ)*tau)) +
          ((ax v 1 - ax v 3) * Real.sin (((3:Fin 5).val:ℝ)*tau - ((1:Fin 5).val:ℝ)*tau)) +
          ((ax v 2 - ax v 4) * Real.sin (((4:Fin 5).val:ℝ)*tau - ((2:Fin 5).val:ℝ)*tau)) +
          ((ax v 0 - ax v 3) * Real.sin (((3:Fin 5).val:ℝ)*tau - ((0:Fin 5).val:ℝ)*tau)) +
          ((ax v 1 - ax v 4) * Real.sin (((4:Fin 5).val:ℝ)*tau - ((1:Fin 5).val:ℝ)*tau))) := by
    simp only [F, edgeD_equator_eq v hv, inner_bip_eq]
    norm_num
    rw [cos_tau, cos_four_tau, cos_two_tau, cos_three_tau]
    ring
  rw [heq]
  have hp := pole_equator_sum_zero (cpx v) (cpy v) (cmx v) (cmy v) (bz v)
  have he := equator_sum_zero (ax v) (deriv f pentCos) (deriv f pentFar)
  rw [zero_add, ← mul_add, hp, mul_zero, zero_add, he]

lemma stationary_bipyramid (f : ℝ → ℝ) : Stationary f bipyramid :=
  fun v hv => firstVar_bipyramid_eq_zero f v hv


lemma xyz_expand (x : E) : x = x 0 • xyz 1 0 0 + x 1 • xyz 0 1 0 + x 2 • xyz 0 0 1 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [xyz]

lemma xyz_100_mem_span : xyz 1 0 0 ∈ Submodule.span ℝ (Set.range bipyramid) := by
  apply Submodule.subset_span
  refine ⟨bp 0, ?_⟩
  rw [bipyramid_bp 0]
  norm_num

lemma xyz_010_mem_span : xyz 0 1 0 ∈ Submodule.span ℝ (Set.range bipyramid) := by
  have hb : bipyramid (bp 1) ∈ Submodule.span ℝ (Set.range bipyramid) := Submodule.subset_span ⟨bp 1, rfl⟩
  have hb' : bipyramid (bp 1) = Real.cos tau • xyz 1 0 0 + Real.sin tau • xyz 0 1 0 := by
    rw [bipyramid_bp 1]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz]
  have hx := xyz_100_mem_span
  have hcomb : Real.sin tau • xyz 0 1 0 =
      bipyramid (bp 1) - Real.cos tau • xyz 1 0 0 := by
    rw [hb']; abel
  have hmem : Real.sin tau • xyz 0 1 0 ∈ Submodule.span ℝ (Set.range bipyramid) := by
    rw [hcomb]
    exact Submodule.sub_mem _ hb (Submodule.smul_mem _ _ hx)
  have hne : Real.sin tau ≠ 0 := ne_of_gt sin_tau_pos
  have := Submodule.smul_mem _ (Real.sin tau)⁻¹ hmem
  simpa [inv_smul_smul₀ hne] using this

lemma xyz_001_mem_span : xyz 0 0 1 ∈ Submodule.span ℝ (Set.range bipyramid) := by
  apply Submodule.subset_span
  refine ⟨0, ?_⟩
  rw [bipyramid_zero]

lemma fullRank_bipyramid : FullRank bipyramid := by
  unfold FullRank
  rw [eq_top_iff]
  intro x hx
  rw [xyz_expand x]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ xyz_100_mem_span)
    (Submodule.smul_mem _ _ xyz_010_mem_span))
    (Submodule.smul_mem _ _ xyz_001_mem_span)

end Sphere.Proofs.M609M3

/- Consolidated from SphereWork/M609/Reduce.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 400000
namespace Sphere.Proofs.M609Reduce
open Sphere.Tasks

lemma var_cont {n : ℕ} (f : ℝ → ℝ) (X : Points n) :
    Continuous (secondVar f X) := by
  unfold secondVar edgeD
  fun_prop

lemma var_smul {n : ℕ} (f : ℝ → ℝ) (X v : Points n) (a : ℝ) :
    secondVar f X (a • v) = a^2*secondVar f X v := by
  simp only [secondVar,edgeD,Pi.smul_apply,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma var_zero {n : ℕ} (f : ℝ → ℝ) (X : Points n) : secondVar f X 0 = 0 := by
  simpa using var_smul f X 0 0


def sliceUnit : Set (Points 7) := {v | inPentSlice v ∧ ‖v‖ = 1}

lemma slice_closed : IsClosed sliceUnit := by
  have ht : IsClosed {v : Points 7 | Tangent bipyramid v} := by
    unfold Tangent
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  have hr : IsClosed {v : Points 7 | ∀ r, Rotational bipyramid r →
      (∑ i, ⟪v i,r i⟫) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  exact (ht.inter hr).inter (isClosed_eq continuous_norm continuous_const)

lemma slice_compact : IsCompact sliceUnit := by
  refine (isCompact_closedBall (0 : Points 7) 1).of_isClosed_subset slice_closed ?_
  intro v hv
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right,hv.2])


private lemma shapeLip__Reduce {n : ℕ} : LipschitzWith 1 (shape (n:=n)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  simp only [NNReal.coe_one,one_mul]
  refine (shape_dist_le_iff X Y dist_nonneg).mpr
    ⟨LinearIsometryEquiv.refl ℝ E,Equiv.refl _,fun i => ?_⟩
  exact (dist_eq_norm _ _).symm.le.trans (dist_le_pi_dist X Y i)
open scoped RealInnerProductSpace BigOperators

lemma nearest_horizontal (Y : Points 7) :
    ∃ Z ∈ Copies Y,
      (∀ W ∈ Copies Y, ∑ i, ‖Z i - bipyramid i‖ ^ 2 ≤ ∑ i, ‖W i - bipyramid i‖ ^ 2) ∧
      ∀ v, Rotational bipyramid v → ∑ i, ⟪(Z - bipyramid) i, v i⟫ = 0 := by
  classical
  let F (W : Points 7) : ℝ := ∑ i, ‖W i - bipyramid i‖ ^ 2
  have hc : Continuous F :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).norm.pow _
  obtain ⟨Z, hZ, hmin⟩ := (copies_compact Y).exists_isMinOn ⟨Y, self_mem_copies Y⟩ hc.continuousOn
  refine ⟨Z, hZ, fun W hW => hmin hW, ?_⟩
  intro v
  rintro ⟨A, hskew, hv⟩
  let B : E →L[ℝ] E := A.toContinuousLinearMap
  have hB : star B = -B := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    simp only [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    change ⟪x, A y⟫ = -⟪A x, y⟫
    linarith only [hskew x y]
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hu (t : ℝ) : NormedSpace.exp (t • B) ∈ unitary (E →L[ℝ] E) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (by
      rw [star_smul, star_trivial, hB, smul_neg]))
  let Q (t : ℝ) : O := Unitary.linearIsometryEquiv ⟨_, hu t⟩
  let curve (t : ℝ) (i : Fin 7) : E := (NormedSpace.exp (t • B)) (Z i)
  have hcurve (t : ℝ) : curve t ∈ Copies Y := by
    obtain ⟨P, σ, hP⟩ := hZ
    exact ⟨P.trans (Q t), σ, fun i => by
      change (NormedSpace.exp (t • B)) (Z i) = (NormedSpace.exp (t • B)) (P (Y (σ i)))
      rw [hP i]⟩
  have hex : NormedSpace.exp ((0 : ℝ) • B) = 1 := by
    rw [zero_smul ℝ B, NormedSpace.exp_zero]
  have hzero : curve 0 = Z := by
    funext i
    change (NormedSpace.exp ((0 : ℝ) • B)) (Z i) = Z i
    rw [hex]
    rfl
  have hd (i : Fin 7) : HasDerivAt (fun t => curve t i) (B (Z i)) 0 := by
    have he : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) B 0 := by
      have h := hasDerivAt_exp_smul_const B (0 : ℝ)
      rw [hex, one_mul] at h
      exact h
    let ev := ContinuousLinearMap.apply ℝ E (Z i)
    simpa [curve, ev, Function.comp_def] using ev.hasFDerivAt.comp_hasDerivAt 0 he
  have hm : IsLocalMin (fun t => F (curve t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change F (curve 0) ≤ F (curve t)
    rw [hzero]
    exact hmin (hcurve t)
  have hderiv : HasDerivAt (fun t => F (curve t))
      (∑ i, 2 * ⟪Z i - bipyramid i, B (Z i)⟫) 0 := by
    unfold F
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [hzero] using ((hd i).sub_const (bipyramid i)).norm_sq
  have hg := hm.deriv_eq_zero
  rw [hderiv.deriv] at hg
  have he (i : Fin 7) : ⟪Z i - bipyramid i, B (Z i)⟫ = ⟪(Z - bipyramid) i, v i⟫ := by
    change ⟪Z i - bipyramid i, A (Z i)⟫ = ⟪Z i - bipyramid i, v i⟫
    let w := Z i - bipyramid i
    have hh : ⟪w, A w⟫ = 0 := by
      have hs := hskew w w
      have heq : ⟪A w,w⟫ = ⟪w,A w⟫ := real_inner_comm _ _
      linarith only [hs, heq]
    rw [hv i]
    apply sub_eq_zero.mp
    simpa only [w, map_sub, inner_sub_right] using hh
  simp only [he, ← Finset.mul_sum] at hg
  exact (mul_eq_zero.mp hg).resolve_left (by norm_num)




def rem2 (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  iteratedDeriv 2 f a / 2 +
    (f b - (f a + (b-a)*deriv f a + (b-a)^2/2*iteratedDeriv 2 f a))/(b-a)^2

lemma rem2_eq (f : ℝ → ℝ) (a b : ℝ) :
    f b - f a = deriv f a * (b-a) + rem2 f a b * (b-a)^2 := by
  by_cases h : b=a
  · simp [h]
  · unfold rem2
    field_simp [sub_ne_zero.mpr h]
    ring

@[simp] lemma rem2_self (f : ℝ → ℝ) (a : ℝ) :
    rem2 f a a = iteratedDeriv 2 f a / 2 := by simp [rem2]

lemma rem2_cont {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Iio 1))
    {a : ℝ} (ha : a < 1) : ContinuousAt (rem2 f a) a := by
  have h := Real.taylor_tendsto (n:=2) (convex_Iio (1:ℝ)) ha hf
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Iio.mem_nhds ha)] at h
  have ht (b : ℝ) : taylorWithinEval f 2 (Set.Iio 1) a b =
      f a + (b-a)*deriv f a + (b-a)^2/2*iteratedDeriv 2 f a := by
    rw [taylorWithinEval_succ f 1 (Set.Iio 1) a b,
      taylorWithinEval_succ f 0 (Set.Iio 1) a b,taylor_within_zero_eval]
    have hd : ContDiffAt ℝ 2 f a := hf.contDiffAt (isOpen_Iio.mem_nhds ha)
    have h₁ : iteratedDerivWithin (0+1) f (Set.Iio (1:ℝ)) a = iteratedDeriv 1 f a :=
      iteratedDerivWithin_eq_iteratedDeriv isOpen_Iio.uniqueDiffOn (hd.of_le (by norm_num)) ha
    have h₂ : iteratedDerivWithin (1+1) f (Set.Iio (1:ℝ)) a = iteratedDeriv 2 f a :=
      iteratedDerivWithin_eq_iteratedDeriv isOpen_Iio.uniqueDiffOn hd ha
    rw [h₁,h₂]
    simp only [iteratedDeriv_one,smul_eq_mul]
    norm_num <;> (try ring) <;> simp
  simp only [ht] at h
  change Tendsto (fun b => rem2 f a b) (𝓝 a) (𝓝 (rem2 f a a))
  rw [rem2_self]
  exact (by simpa only [rem2,add_zero] using
    ((tendsto_const_nhds (x:= (iteratedDeriv 2 f a / 2))).add h))

def edgeSloped {n : ℕ} (X v : Points n) (r : ℝ) (i j : Fin n) : ℝ :=
  edgeD X v i j + r * ⟪v i,v j⟫

def Qenergy {n : ℕ} (f : ℝ → ℝ) (X : Points n) (p : ℝ × Points n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    let d := edgeSloped X p.2 p.1 i j
    let a := ⟪X i,X j⟫
    2 * rem2 f a (a+p.1*d) * d^2 +
      deriv f a * (2*⟪p.2 i,p.2 j⟫ - a*(‖p.2 i‖^2+‖p.2 j‖^2))

lemma Qenergy_zero {n : ℕ} (f : ℝ → ℝ) (X v : Points n) :
    Qenergy f X (0,v) = secondVar f X v := by
  unfold Qenergy secondVar
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [edgeSloped,zero_mul,add_zero,rem2_self]
  ring

private lemma continuousAt_sumR__Reduce {α ι : Type*} [TopologicalSpace α]
    {a : α} {g : ι → α → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, ContinuousAt (g i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, g i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const (y:= (0:ℝ)) : ContinuousAt _ a)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma Qenergy_cont {n : ℕ} {f : ℝ → ℝ} {X : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X) (v : Points n) :
    ContinuousAt (Qenergy f X) (0,v) := by
  unfold Qenergy
  apply continuousAt_sumR__Reduce
  intro i _
  apply continuousAt_sumR__Reduce
  intro j hj
  let a := ⟪X i,X j⟫
  have ha : a < 1 :=
    (inner_lt_one_iff_real_of_norm_eq_one (hX.2 i) (hX.2 j)).mpr
      (hX.1.ne (Finset.mem_filter.mp hj).2.ne)
  let d (p : ℝ × Points n) := edgeSloped X p.2 p.1 i j
  have hd : Continuous d := by unfold d edgeSloped edgeD; fun_prop
  have hc : Continuous (fun p => a + p.1 * d p) := by fun_prop
  have hrem : ContinuousAt (rem2 f a) (a + (0:ℝ) * d (0,v)) := by
    simpa using rem2_cont hf ha
  have hh : ContinuousAt (fun p : ℝ × Points n => rem2 f a (a + p.1*d p)) (0,v) :=
    ContinuousAt.comp' (f := fun p : ℝ × Points n => a + p.1*d p)
      (g := rem2 f a) hrem hc.continuousAt
  have h₂ : ContinuousAt (fun p : ℝ × Points n => deriv f a *
      (2*⟪p.2 i,p.2 j⟫-a*(‖p.2 i‖^2+‖p.2 j‖^2))) (0,v) := by fun_prop
  exact ((continuousAt_const (y:= (2:ℝ))).mul hh |>.mul (hd.continuousAt.pow 2)).add h₂

lemma radial_unit {n : ℕ} {X v : Points n} (r : ℝ)
    (hX : UnitPoints X) (hY : UnitPoints (X+r•v)) (i : Fin n) :
    2*r*⟪X i,v i⟫ + r^2*‖v i‖^2 = 0 := by
  have hh := congrArg (fun x : ℝ => x^2) (hY i)
  simp only [Pi.add_apply,Pi.smul_apply,norm_add_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,hX i,one_pow] at hh
  nlinarith only [hh]

lemma Qenergy_identity {n : ℕ} {f : ℝ → ℝ} {X v : Points n} (r : ℝ)
    (hX : UnitPoints X) (hY : UnitPoints (X+r•v)) (hF : Stationary f X) :
    2*(Energy (dot f) (X+r•v)-Energy (dot f) X) = r^2 * Qenergy f X (r,v) := by
  let u : Points n := fun i => (r • v) i + (r^2/2*‖v i‖^2) • X i
  have hu : Tangent X u := by
    intro i
    dsimp [u]
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hX i]
    nlinarith only [radial_unit r hX hY i]
  have hz := hF u hu
  have haux :
      2*(Energy (dot f) (X+r•v)-Energy (dot f) X) =
        r^2 * Qenergy f X (r,v) + 2*firstVar f X u := by
    simp only [Energy,dot,Qenergy,firstVar,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ht : ⟪(X+r•v) i,(X+r•v) j⟫ =
        ⟪X i,X j⟫+r*edgeSloped X v r i j := by
      simp only [Pi.add_apply,Pi.smul_apply,inner_add_left,inner_add_right,
        real_inner_smul_left,real_inner_smul_right,edgeSloped,edgeD]
      ring
    rw [ht,rem2_eq f ⟪X i,X j⟫]
    simp only [edgeSloped,edgeD,u,Pi.smul_apply,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  simpa [hz] using haux




lemma skew_diag {A : E →ₗ[ℝ] E}
    (hA : ∀ x y : E, ⟪A x,y⟫+⟪x,A y⟫=0) (x : E) : ⟪x,A x⟫ = 0 := by
  have h := hA x x
  have eq : ⟪A x,x⟫ = ⟪x,A x⟫ := real_inner_comm _ _
  linarith only [h, eq]

lemma rot_tangent {n : ℕ} {X r : Points n} (hr : Rotational X r) : Tangent X r := by
  obtain ⟨A,hA,hR⟩ := hr
  intro i
  rw [hR]
  exact skew_diag hA _

lemma rot_add {n : ℕ} {X r : Points n} {f : ℝ → ℝ} (v : Points n)
    (hX : UnitPoints X) (hS : Stationary f X) (hr : Rotational X r) :
    secondVar f X (v+r) = secondVar f X v := by
  obtain ⟨A,hA,hR⟩ := hr
  let z (i : Fin n) : E := (2:ℝ) • v i + r i
  let u (i : Fin n) : E := - A (z i) - ⟪r i,z i⟫ • X i
  have hu : Tangent X u := by
    intro i
    dsimp only [u]
    simp only [inner_sub_right,inner_neg_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hX i,one_pow,mul_one]
    rw [hR i]
    linarith only [hA (X i) (z i)]
  have hs := hS u hu
  have he : secondVar f X (v+r) = secondVar f X v + firstVar f X u := by
    simp only [secondVar,firstVar,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hD : edgeD X (v+r) i j = edgeD X v i j := by
      simp only [edgeD,Pi.add_apply,inner_add_left,inner_add_right,hR]
      linarith only [hA (X i) (X j)]
    rw [hD]
    simp only [Pi.add_apply, norm_add_sq_real]
    simp only [edgeD,u,z,inner_sub_left,inner_sub_right,inner_neg_left,
      inner_neg_right,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
      real_inner_self_eq_norm_sq]
    have H₁ : -⟪A ((2:ℝ) • v i + r i), X j⟫ =
        2*⟪v i,r j⟫+⟪r i,r j⟫ := by
      have h := hA ((2:ℝ) • v i + r i) (X j)
      simp only [← hR j, inner_add_left, real_inner_smul_left] at h
      linarith only [h]
    have H₂ : -⟪X i,A ((2:ℝ) • v j + r j)⟫ =
        2*⟪r i,v j⟫+⟪r i,r j⟫ := by
      rw [hR i]
      have h := hA (X i) ((2:ℝ) • v j + r j)
      simp only [inner_add_right,real_inner_smul_right] at h
      linarith only [h]
    rw [H₁,H₂,real_inner_comm (r i) (v i),real_inner_comm (r j) (v j)]
    ring
  simpa [hs] using he

abbrev Hilb (n : ℕ) := PiLp 2 (fun _ : Fin n => E)

def rotSpace {n : ℕ} (X : Points n) : Submodule ℝ (Hilb n) where
  carrier := {u | Rotational X u.ofLp}
  zero_mem' := ⟨0,by simp,fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨A,hA,h₁⟩ ⟨B,hB,h₂⟩
    refine ⟨A+B,?_,?_⟩
    · intro x y
      simp only [LinearMap.add_apply,inner_add_left,inner_add_right]
      linarith only [hA x y,hB x y]
    · intro i
      change a.ofLp i+b.ofLp i = A (X i)+B (X i)
      rw [h₁,h₂]
  smul_mem' := by
    rintro c a ⟨A,hA,h₁⟩
    refine ⟨c • A,?_,?_⟩
    · intro x y
      simp only [LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,← mul_add,hA,mul_zero]
    · intro i
      change c • a.ofLp i = c • A (X i)
      rw [h₁]

lemma slice_decomp {v : Points 7} (hv : Tangent bipyramid v) :
    ∃ u r : Points 7, v = u+r ∧ inPentSlice u ∧ Rotational bipyramid r := by
  let K := rotSpace bipyramid
  let V : Hilb 7 := WithLp.toLp 2 v
  let R : Hilb 7 := K.starProjection V
  let U := V-R
  have hR : R ∈ K := K.orthogonalProjectionOnto V |>.property
  have hU : U ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (K:=K) V
  have hr : Rotational bipyramid R.ofLp := hR
  refine ⟨U.ofLp,R.ofLp,?_,⟨?_,?_⟩,hr⟩
  · change v = ((V-R)+R).ofLp
    simp [V]
  · intro i
    change ⟪bipyramid i,v i-R.ofLp i⟫=0
    simp [inner_sub_right,hv i,rot_tangent hr i]
  · intro x hx
    have hh := Submodule.inner_left_of_mem_orthogonal
      (show WithLp.toLp 2 x ∈ K from hx) hU
    simpa [PiLp.inner_apply] using hh

private lemma normalized_in_sliceUnit__Reduce {u : Points 7} (hu : inPentSlice u) (hu0 : u ≠ 0) :
    ‖u‖⁻¹ • u ∈ sliceUnit := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    simp only [Pi.smul_apply, real_inner_smul_right, hu.1 i, mul_zero]
  · intro a ha
    simp only [Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, hu.2 a ha, mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private lemma positive_of_nonzero_slice__Reduce {f : ℝ → ℝ}
    (h : ∀ v ∈ sliceUnit, 0 < secondVar f bipyramid v)
    {u : Points 7} (hu : inPentSlice u) (hu0 : u ≠ 0) : 0 < secondVar f bipyramid u := by
  have hp := h (‖u‖⁻¹ • u) (normalized_in_sliceUnit__Reduce hu hu0)
  have hv := var_smul f bipyramid u (‖u‖⁻¹)
  have hp' : 0 < (‖u‖⁻¹)^2 * secondVar f bipyramid u := by
    rw [← hv]
    exact hp
  exact pos_of_mul_pos_right hp' (sq_nonneg (‖u‖⁻¹))

lemma positive_nondeg {f : ℝ → ℝ}
    (hS : Stationary f bipyramid) (hC : UnitPoints bipyramid)
    (h : ∀ v ∈ sliceUnit, 0 < secondVar f bipyramid v) : Nondegenerate f bipyramid := by
  intro v hv hrot
  obtain ⟨u,r,he,hu,hr⟩ := slice_decomp hv
  have hu0 : u ≠ 0 := by
    intro hn
    apply hrot
    have he' : v = r := he.trans ((congrArg (· + r) hn).trans (zero_add r))
    exact he'.symm ▸ hr
  exact (he ▸ rot_add u hC hS hr).symm ▸ positive_of_nonzero_slice__Reduce h hu hu0






lemma same_energy {n : ℕ} (f : ℝ → ℝ) {X Y : Points n}
    (h : shape X = shape Y) : Energy (dot f) X = Energy (dot f) Y :=
  Sphere.energy_eq_of_shape_eq _ (fun x y => by simp [dot,real_inner_comm x y])
    (fun Q x y => by simp [dot,Q.inner_map_map]) h

lemma aligned_cfg {n : ℕ} {X Y : Points n} (hx : X ∈ Copies Y)
    (hY : Configuration Y) : Configuration X := by
  obtain ⟨Q,σ,h⟩ := hx
  have hw : X = fun i => Q (Y (σ i)) := funext h
  rw [hw]
  exact ⟨Q.injective.comp (hY.1.comp σ.injective),fun i => by rw [Q.norm_map,hY.2]⟩

lemma sqdist_near {Y Z : Points 7} {r : ℝ} (hr : 0 ≤ r)
    (hd : dist (shape Y) (shape bipyramid) ≤ r)
    (hz : ∀ W ∈ Copies Y, (∑ i, ‖Z i - bipyramid i‖^2) ≤ ∑ i, ‖W i - bipyramid i‖^2) :
    ‖Z-bipyramid‖ ≤ 3*r := by
  rw [dist_comm] at hd
  obtain ⟨Q,σ,h⟩ := (shape_dist_le_iff bipyramid Y hr).mp hd
  let W : Points 7 := fun i => Q (Y (σ i))
  have hW : W ∈ Copies Y := ⟨Q,σ,fun _ => rfl⟩
  have hsum : (∑ i, ‖Z i - bipyramid i‖^2) ≤ 7*r^2 := by
    calc
      _ ≤ ∑ i, ‖W i - bipyramid i‖^2 := hz W hW
      _ ≤ ∑ _i : Fin 7, r^2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_sub_rev]; exact h i) 2
      _ = _ := by simp
  rw [← dist_eq_norm]
  refine (dist_pi_le_iff (by positivity : 0 ≤ 3*r)).mpr fun i => ?_
  rw [dist_eq_norm]
  have hb : ‖Z i - bipyramid i‖^2 ≤ ∑ j, ‖Z j - bipyramid j‖^2 :=
    Finset.single_le_sum (f := fun j : Fin 7 => ‖Z j-bipyramid j‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 3*r)).mp
  nlinarith only [hb.trans hsum, sq_nonneg r]

lemma config_local_strict {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Iio 1))
    (hB : Configuration bipyramid) (hS : Stationary f bipyramid)
    (hP : ∀ v ∈ sliceUnit, 0 < secondVar f bipyramid v) :
    ∃ ε > 0, ∀ Y : Points 7, Configuration Y →
      dist (shape Y) (shape bipyramid) < ε → shape Y ≠ shape bipyramid →
      Energy (dot f) bipyramid < Energy (dot f) Y := by
  by_contra! hn
  let d (n : ℕ) := 1 / ((n : ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  choose Y hY hdist hne hbad using fun n : ℕ => hn (d n) (hd n)
  choose Z hZ hmin hortho using fun n : ℕ => nearest_horizontal (Y n)
  have hEq (n : ℕ) : shape (Z n) = shape (Y n) :=
    (shape_eq_iff _ _).mpr (hZ n)
  let ρ (n : ℕ) := ‖Z n - bipyramid‖
  have hρ (n : ℕ) : 0 < ρ n := by
    apply norm_pos_iff.mpr
    intro h
    apply hne n
    rw [← hEq n, sub_eq_zero.mp h]
  let v (n : ℕ) : Points 7 := (ρ n)⁻¹ • (Z n-bipyramid)
  have hunit (n : ℕ) : ‖v n‖ = 1 := by
    rw [show v n = (ρ n)⁻¹ • (Z n-bipyramid) by rfl,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hρ n))]
    exact inv_mul_cancel₀ (hρ n).ne'
  have hZv (n : ℕ) : Z n = bipyramid+ρ n • v n := by
    dsimp [v]
    rw [smul_inv_smul₀ (hρ n).ne',add_comm bipyramid,sub_add_cancel]
  have hZc (n : ℕ) : Configuration (Z n) := aligned_cfg (hZ n) (hY n)
  have he (n : ℕ) : Qenergy f bipyramid (ρ n,v n) ≤ 0 := by
    have h := Qenergy_identity (f:=f) (v:=v n) (ρ n) hB.2
      (by rw [← hZv]; exact (hZc n).2) hS
    rw [← hZv,same_energy f (hEq n)] at h
    by_contra! hz
    linarith only [h,hbad n,mul_pos (sq_pos_of_pos (hρ n)) hz]
  have hρ_lim : Tendsto ρ atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hρ n).le)
      (fun n => sqdist_near (hd n).le (hdist n).le (hmin n)) ?_
    simpa [d] using (tendsto_const_nhds (x:= (3:ℝ))).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : IsCompact (Metric.sphere (0 : Points 7) 1) := isCompact_sphere _ _
  obtain ⟨w,hw,φ,hφ,hwlim⟩ := hc.tendsto_subseq (x:=v) (fun n => by simp [hunit n])
  have hr0 := hρ_lim.comp hφ.tendsto_atTop
  have ht := hr0.prodMk_nhds hwlim
  have hW : w ∈ sliceUnit := by
    refine ⟨⟨?_,?_⟩,by simpa using hw⟩
    · intro i
      have hh (n : ℕ) : 2*⟪bipyramid i, v n i⟫ + ρ n*‖v n i‖^2 = 0 := by
        have h := radial_unit (v:=v n) (ρ n) hB.2 (by rw [←hZv]; exact (hZc n).2) i
        have hF : ρ n * (2*⟪bipyramid i,v n i⟫+ρ n*‖v n i‖^2) = 0 := by
          nlinarith only [h]
        exact (mul_eq_zero.mp hF).resolve_left (hρ n).ne'
      have hcont : Continuous (fun p : ℝ × Points 7 =>
          2*⟪bipyramid i,p.2 i⟫ + p.1*‖p.2 i‖^2) := by fun_prop
      have hlim := hcont.continuousAt.tendsto.comp ht
      have heq : (fun n => 2*⟪bipyramid i,v (φ n) i⟫+ρ (φ n)*‖v (φ n) i‖^2) =
          fun _ : ℕ => 0 := funext fun n => hh (φ n)
      change Tendsto (fun n => 2*⟪bipyramid i,v (φ n) i⟫+ρ (φ n)*‖v (φ n) i‖^2)
        atTop (𝓝 (2*⟪bipyramid i,w i⟫+0*‖w i‖^2)) at hlim
      rw [heq] at hlim
      have hz := tendsto_nhds_unique hlim tendsto_const_nhds
      linarith
    · intro a ha
      let T (u : Points 7) : ℝ := ∑ i, ⟪u i,a i⟫
      have hh (n : ℕ) : T (v n) = 0 := by
        dsimp [T,v]
        have hz : (∑ i, ⟪Z n i-bipyramid i,a i⟫) = 0 := hortho n a ha
        simp only [real_inner_smul_left,← Finset.mul_sum,hz,mul_zero]
      have hc : Continuous T := by unfold T; fun_prop
      have hl : Tendsto (fun n => T (v (φ n))) atTop (𝓝 (T w)) :=
        hc.continuousAt.tendsto.comp hwlim
      rw [show (fun n => T (v (φ n))) = fun _ : ℕ => 0 from funext (fun n => hh (φ n))] at hl
      exact tendsto_nhds_unique hl tendsto_const_nhds
  have hQl := (Qenergy_cont hf hB w).tendsto.comp ht
  have hnpos : Qenergy f bipyramid (0,w) ≤ 0 := le_of_tendsto' hQl (fun n => he (φ n))
  rw [Qenergy_zero] at hnpos
  exact hnpos.not_gt (hP w hW)



end Sphere.Proofs.M609Reduce

/- Consolidated from SphereWork/M609/Gap.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 800000
namespace Sphere.Proofs.M609Gap
open Sphere.Tasks
open Sphere.Proofs.M609Param
open Sphere.Proofs.M609Reduce
open Sphere.Proofs.M609M3

lemma rieszFamily_pos (s t : ℝ) : 0 < rieszFamily s t := Real.exp_pos _

lemma continuousAt_rieszFamily_pair {s t : ℝ} (ht : t < 1) :
    ContinuousAt (fun p : ℝ × ℝ => rieszFamily p.1 p.2) (s, t) := by
  unfold rieszFamily
  have hlin : Continuous (fun p : ℝ × ℝ => (2 : ℝ) - 2 * p.2) := by fun_prop
  have hpos : (2 : ℝ) - 2 * t ≠ 0 := by linarith
  have hlog : ContinuousAt (fun p : ℝ × ℝ => Real.log ((2 : ℝ) - 2 * p.2)) (s, t) :=
    hlin.continuousAt.log hpos
  have hcoef : ContinuousAt (fun p : ℝ × ℝ => -p.1 / 2) (s, t) := by fun_prop
  have hmul : ContinuousAt (fun p : ℝ × ℝ => (-p.1 / 2) * Real.log ((2 : ℝ) - 2 * p.2)) (s, t) :=
    hcoef.mul hlog
  exact Real.continuous_exp.continuousAt.comp hmul

lemma tendsto_edge {s : ℕ → ℝ} {X : ℕ → Points 7} {Xlim : Points 7} {slim : ℝ}
    (hs : Tendsto s atTop (𝓝 slim)) (hX : Tendsto X atTop (𝓝 Xlim))
    {i j : Fin 7} (hlt : ⟪Xlim i, Xlim j⟫ < 1) :
    Tendsto (fun n => rieszFamily (s n) ⟪X n i, X n j⟫) atTop
      (𝓝 (rieszFamily slim ⟪Xlim i, Xlim j⟫)) := by
  have hinner : Tendsto (fun n => ⟪X n i, X n j⟫) atTop (𝓝 ⟪Xlim i, Xlim j⟫) := by
    have hcont : Continuous (fun Z : Points 7 => ⟪Z i, Z j⟫) := by
      exact (continuous_apply i).inner (continuous_apply j)
    exact hcont.continuousAt.tendsto.comp hX
  have h1 : Tendsto (fun n => (s n, ⟪X n i, X n j⟫)) atTop (𝓝 (slim, ⟪Xlim i, Xlim j⟫)) :=
    hs.prodMk_nhds hinner
  have h2 : Tendsto (fun p : ℝ × ℝ => rieszFamily p.1 p.2) (𝓝 (slim, ⟪Xlim i, Xlim j⟫))
      (𝓝 (rieszFamily slim ⟪Xlim i, Xlim j⟫)) :=
    (continuousAt_rieszFamily_pair (s := slim) hlt).tendsto
  have hcomp := Filter.Tendsto.comp h2 h1
  simpa [Function.comp_def] using hcomp

private lemma tendsto_sum_finset__Gap {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∑ i ∈ S, f i n) atTop (𝓝 (∑ i ∈ S, l i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds (x := (0:ℝ))
  | insert a s ha ih =>
      have h1 := h a (Finset.mem_insert_self _ _)
      have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have := h1.add h2
      simpa [Finset.sum_insert ha] using this

lemma energy_tendsto {s : ℕ → ℝ} {X : ℕ → Points 7} {Xlim : Points 7} {slim : ℝ}
    (hs : Tendsto s atTop (𝓝 slim)) (hX : Tendsto X atTop (𝓝 Xlim))
    (hcfg : Configuration Xlim) :
    Tendsto (fun n => Energy (dot (rieszFamily (s n))) (X n)) atTop
      (𝓝 (Energy (dot (rieszFamily slim)) Xlim)) := by
  unfold Energy dot
  apply tendsto_sum_finset__Gap
  intro i _
  apply tendsto_sum_finset__Gap
  intro j hj
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hne : i ≠ j := ne_of_lt hij
  have hlt : ⟪Xlim i, Xlim j⟫ < 1 :=
    (inner_lt_one_iff_real_of_norm_eq_one (hcfg.2 i) (hcfg.2 j)).mpr (hcfg.1.ne hne)
  exact tendsto_edge hs hX hlt

lemma rieszFamily_ge_quarter {s t : ℝ} (hs : 1/2 ≤ s) (ht : t < 1) (hd : 2 - 2*t ≤ 1) :
    (2 - 2*t) ^ (-(1/4 : ℝ)) ≤ rieszFamily s t := by
  rw [M609Param.rieszFamily_eq_rpow s t ht]
  have hdpos : 0 < 2 - 2*t := two_sub_two_pos ht
  exact Real.rpow_le_rpow_of_exponent_ge hdpos hd (by linarith)

lemma rieszFamily_ge_threequarter {s t : ℝ} (hs : s ≤ 3/2) (ht : t < 1) (hd : 1 ≤ 2 - 2*t) :
    (2 - 2*t) ^ (-(3/4 : ℝ)) ≤ rieszFamily s t := by
  rw [M609Param.rieszFamily_eq_rpow s t ht]
  exact Real.rpow_le_rpow_of_exponent_le hd (by linarith)

end Sphere.Proofs.M609Gap

namespace Sphere.Proofs.M609Gap
open Sphere.Tasks
open Sphere.Proofs.M609Param
open Sphere.Proofs.M609Reduce
open Sphere.Proofs.M609M3

lemma energy_ge_edge (s : ℝ) (X : Points 7) {i j : Fin 7} (hij : i < j) :
    rieszFamily s ⟪X i, X j⟫ ≤ Energy (dot (rieszFamily s)) X := by
  unfold Energy dot
  have hinner : j ∈ Finset.univ.filter (fun j : Fin 7 => i < j) := by
    simp [hij]
  have h1 : rieszFamily s ⟪X i, X j⟫ ≤
      ∑ k ∈ Finset.univ.filter (fun j : Fin 7 => i < j), rieszFamily s ⟪X i, X k⟫ := by
    exact Finset.single_le_sum (f := fun k : Fin 7 => rieszFamily s ⟪X i, X k⟫)
      (fun k _ => (rieszFamily_pos s _).le) hinner
  have h2 : (∑ k ∈ Finset.univ.filter (fun j : Fin 7 => i < j), rieszFamily s ⟪X i, X k⟫) ≤
      ∑ a : Fin 7, ∑ k ∈ Finset.univ.filter (fun j : Fin 7 => a < j),
        rieszFamily s ⟪X a, X k⟫ := by
    exact Finset.single_le_sum
      (f := fun a : Fin 7 => ∑ k ∈ Finset.univ.filter (fun j : Fin 7 => a < j),
        rieszFamily s ⟪X a, X k⟫)
      (fun a _ => Finset.sum_nonneg fun k _ => (rieszFamily_pos s _).le)
      (Finset.mem_univ i)
  exact h1.trans h2


lemma energy_ge_pair (s : ℝ) (X : Points 7) {i j : Fin 7} (hne : i ≠ j) :
    rieszFamily s ⟪X i, X j⟫ ≤ Energy (dot (rieszFamily s)) X := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact energy_ge_edge s X h
  · rw [real_inner_comm]
    exact energy_ge_edge s X h

lemma shapeLip_gap : LipschitzWith 1 (shape (n := 7)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  simp only [NNReal.coe_one, one_mul]
  refine (shape_dist_le_iff X Y dist_nonneg).mpr
    ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, fun i => ?_⟩
  exact (dist_eq_norm _ _).symm.le.trans (dist_le_pi_dist X Y i)

lemma shape_continuous_gap : Continuous (shape (n := 7)) := shapeLip_gap.continuous

lemma family_outer_gap (h608 : UniqueMin (rieszFamily 1) bipyramid) (r : ℝ) (hr : 0 < r) :
    ∃ δ > 0, ∃ ε > 0, ∀ s : ℝ, |s - 1| < δ → ∀ X : Points 7, Configuration X →
      r ≤ dist (shape X) (shape bipyramid) →
      Energy (dot (rieszFamily s)) bipyramid + ε ≤ Energy (dot (rieszFamily s)) X := by
  classical
  by_contra hcon
  push_neg at hcon
  have hchoice : ∀ n : ℕ, ∃ (s : ℝ) (X : Points 7),
      |s - 1| < (1 : ℝ)/(n+1) ∧ Configuration X ∧
      r ≤ dist (shape X) (shape bipyramid) ∧
      Energy (dot (rieszFamily s)) X < Energy (dot (rieszFamily s)) bipyramid + (1 : ℝ)/(n+1) := by
    intro n
    have hpos : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
    obtain ⟨s, hs, X, hX, hdist, hlt⟩ := hcon (1/((n : ℝ)+1)) hpos (1/((n : ℝ)+1)) hpos
    exact ⟨s, X, by simpa using hs, hX, hdist, by simpa using hlt⟩
  choose s X hs hcfg hdist hlt using hchoice
  let K : Set (Points 7) := {X | ∀ i, ‖X i‖ = 1}
  have hK : IsCompact K := by
    have hsph : IsCompact {x : E | ‖x‖ = 1} := by
      simpa [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E) 1
    exact isCompact_pi_infinite (s := fun _ : Fin 7 => {x : E | ‖x‖ = 1}) (fun _ => hsph)
  obtain ⟨Xlim, hXlimK, φ, hφ, hXlim⟩ := hK.tendsto_subseq (x := X) (fun n => (hcfg n).2)
  have hδ0 : Tendsto (fun n : ℕ => (1 : ℝ)/(n+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hs_tend : Tendsto s atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ => s n - 1) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => ?_) hδ0
      rw [Real.norm_eq_abs]
      exact (hs n).le
    have h := (tendsto_const_nhds (x := (1:ℝ))).add hsub
    simpa using h
  let σ : ℕ → ℝ := fun n => s (φ n)
  let Y : ℕ → Points 7 := fun n => X (φ n)
  have hσ : Tendsto σ atTop (𝓝 1) := hs_tend.comp hφ.tendsto_atTop
  have hYlim : Tendsto Y atTop (𝓝 Xlim) := hXlim
  have hσ_ev : ∀ᶠ n in atTop, (1/2 : ℝ) ≤ σ n ∧ σ n ≤ 3/2 := by
    have h1 : ∀ᶠ n in atTop, (1/2 : ℝ) ≤ σ n :=
      hσ.eventually (Ici_mem_nhds (by norm_num : (1/2:ℝ) < 1))
    have h2 : ∀ᶠ n in atTop, σ n ≤ 3/2 :=
      hσ.eventually (Iic_mem_nhds (by norm_num : (1:ℝ) < 3/2))
    exact h1.and h2
  have hinner_lt : ∀ n (i j : Fin 7), i ≠ j → ⟪X n i, X n j⟫ < 1 := by
    intro n i j hne
    exact (inner_lt_one_iff_real_of_norm_eq_one ((hcfg n).2 i) ((hcfg n).2 j)).mpr ((hcfg n).1.ne hne)
  have hinj : Function.Injective Xlim := by
    intro i j hij
    by_contra hne
    have hinnerlim : Tendsto (fun n => ⟪X (φ n) i, X (φ n) j⟫) atTop (𝓝 (1:ℝ)) := by
      have hcont : Continuous (fun Z : Points 7 => ⟪Z i, Z j⟫) :=
        (continuous_apply i).inner (continuous_apply j)
      have h := (hcont.tendsto Xlim).comp hXlim
      have h' : Tendsto (fun n => ⟪X (φ n) i, X (φ n) j⟫) atTop (𝓝 ⟪Xlim i, Xlim j⟫) := by
        simpa [Function.comp_def] using h
      have heq : ⟪Xlim i, Xlim j⟫ = 1 := by
        rw [hij, real_inner_self_eq_norm_sq, hXlimK j]
        norm_num
      simpa [heq] using h'
    let d : ℕ → ℝ := fun n => 2 - 2 * ⟪Y n i, Y n j⟫
    have hd0 : Tendsto d atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => (2:ℝ) * ⟪Y n i, Y n j⟫) atTop (𝓝 2) := by
        have := hinnerlim.const_mul (2:ℝ)
        simpa [Y] using this
      have := (tendsto_const_nhds (x := (2:ℝ))).sub h2
      simpa [d] using this
    have hdpos : ∀ n, 0 < d n := by
      intro n
      have hlt := hinner_lt (φ n) i j hne
      dsimp [d, Y]
      linarith
    have hd_le_one : ∀ᶠ n in atTop, d n ≤ 1 := by
      have := hd0.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))
      filter_upwards [this] with n hn
      exact hn
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hd_le_one.and hσ_ev)
    have hlow_ge : ∀ n ≥ N, d n ^ (-(1/4 : ℝ)) ≤ Energy (dot (rieszFamily (σ n))) (Y n) := by
      intro n hn
      obtain ⟨hle1, hσlo, hσhi⟩ := hN n hn
      have ht : ⟪Y n i, Y n j⟫ < 1 := hinner_lt (φ n) i j hne
      have h := rieszFamily_ge_quarter (s := σ n) (t := ⟪Y n i, Y n j⟫) hσlo ht hle1
      exact h.trans (energy_ge_pair (σ n) (Y n) hne)
    have hd_within : Tendsto d atTop (𝓝[>] (0:ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hd0, Filter.Eventually.of_forall hdpos⟩
    have hatTop : Tendsto (fun n => d n ^ (-(1/4 : ℝ))) atTop atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-(1/4:ℝ)) < 0)).comp hd_within
    have hEB : Tendsto (fun n => Energy (dot (rieszFamily (σ n))) bipyramid) atTop
        (𝓝 (Energy (dot (rieszFamily 1)) bipyramid)) := by
      have := energy_tendsto (s := σ) (X := fun _ => bipyramid) (Xlim := bipyramid)
        (slim := 1) hσ tendsto_const_nhds bipyramid_configuration
      simpa [Function.comp_def] using this
    have hδφ : Tendsto (fun n : ℕ => (1 : ℝ)/((φ n : ℕ)+1)) atTop (𝓝 0) :=
      hδ0.comp hφ.tendsto_atTop
    have hupper : ∀ᶠ n in atTop, Energy (dot (rieszFamily (σ n))) (Y n) <
        Energy (dot (rieszFamily 1)) bipyramid + 2 := by
      have hb : ∀ᶠ n in atTop, Energy (dot (rieszFamily (σ n))) bipyramid <
          Energy (dot (rieszFamily 1)) bipyramid + 1 :=
        hEB.eventually (Iio_mem_nhds (by linarith))
      have hsmall : ∀ᶠ n in atTop, (1 : ℝ)/((φ n : ℕ)+1) < 1 :=
        hδφ.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
      filter_upwards [hb, hsmall] with n hbn hsn
      have hlt' := hlt (φ n)
      have hδeq : (1 : ℝ)/((φ n : ℕ)+1) = (1 : ℝ)/(((φ n : ℕ) : ℝ)+1) := by norm_num
      linarith
    have hcontra : ∀ᶠ n in atTop, Energy (dot (rieszFamily 1)) bipyramid + 2 <
        d n ^ (-(1/4 : ℝ)) :=
      hatTop.eventually (Ioi_mem_atTop (Energy (dot (rieszFamily 1)) bipyramid + 2))
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hupper.and hcontra)
    let n0 := max N M
    have hnN : N ≤ n0 := le_max_left _ _
    have hnM : M ≤ n0 := le_max_right _ _
    have hup := (hM n0 hnM).1
    have htop := (hM n0 hnM).2
    have hlow := hlow_ge n0 hnN
    linarith
  have hcfg_lim : Configuration Xlim := ⟨hinj, hXlimK⟩
  have hEY : Tendsto (fun n => Energy (dot (rieszFamily (σ n))) (Y n)) atTop
      (𝓝 (Energy (dot (rieszFamily 1)) Xlim)) := energy_tendsto hσ hYlim hcfg_lim
  have hEB : Tendsto (fun n => Energy (dot (rieszFamily (σ n))) bipyramid) atTop
      (𝓝 (Energy (dot (rieszFamily 1)) bipyramid)) := by
    have := energy_tendsto (s := σ) (X := fun _ => bipyramid) (Xlim := bipyramid)
      (slim := 1) hσ tendsto_const_nhds bipyramid_configuration
    simpa [Function.comp_def] using this
  have hδφ : Tendsto (fun n : ℕ => (1 : ℝ)/((φ n : ℕ)+1)) atTop (𝓝 0) :=
    hδ0.comp hφ.tendsto_atTop
  have hltlim : Tendsto (fun n : ℕ => Energy (dot (rieszFamily (σ n))) bipyramid +
      (1 : ℝ)/((φ n : ℕ)+1)) atTop (𝓝 (Energy (dot (rieszFamily 1)) bipyramid)) := by
    have := hEB.add hδφ
    simpa using this
  have hle : Energy (dot (rieszFamily 1)) Xlim ≤ Energy (dot (rieszFamily 1)) bipyramid := by
    apply le_of_tendsto_of_tendsto hEY hltlim
    filter_upwards with n
    have hlt' := hlt (φ n)
    exact le_of_lt (by simpa [Y] using hlt')
  have hmin : Minimum (dot (rieszFamily 1)) Xlim := by
    refine ⟨hcfg_lim, fun Z hZ => ?_⟩
    have h2 : Energy (dot (rieszFamily 1)) Xlim = Energy (dot (rieszFamily 1)) bipyramid :=
      le_antisymm hle (h608.1.2 Xlim hcfg_lim)
    rw [h2]
    exact h608.1.2 Z hZ
  have hshape : shape Xlim = shape bipyramid := h608.2 Xlim hmin
  have hdist_tend : Tendsto (fun n => dist (shape (Y n)) (shape bipyramid)) atTop
      (𝓝 (dist (shape Xlim) (shape bipyramid))) := by
    have hcont : Continuous (fun Z : Points 7 => dist (shape Z) (shape bipyramid)) :=
      shape_continuous_gap.dist continuous_const
    have h := (hcont.tendsto Xlim).comp hYlim
    simpa [Function.comp_def] using h
  have hge : r ≤ dist (shape Xlim) (shape bipyramid) := by
    have hconst : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) := tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hconst hdist_tend
      (Filter.Eventually.of_forall (fun n => hdist (φ n)))
  rw [hshape, dist_self] at hge
  linarith

end Sphere.Proofs.M609Gap

/- Consolidated from SphereWork/M609/Local.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 800000
namespace Sphere.Proofs.M609Local
open Sphere.Tasks
open Sphere.Proofs.M609Param
open Sphere.Proofs.M609Reduce
open Sphere.Proofs.M609M3
open Sphere.Proofs.M609Gap

lemma continuousAt_deriv_rieszFamily_pair {s t : ℝ} (ht : t < 1) :
    ContinuousAt (fun p : ℝ × ℝ => deriv (rieszFamily p.1) p.2) (s, t) := by
  have hpos : (2 : ℝ) - 2 * t ≠ 0 := by linarith [two_sub_two_pos ht]
  have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), p.2 < 1 := by
    have : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), p.2 ∈ Set.Iio (1:ℝ) :=
      (continuous_snd.continuousAt).eventually (isOpen_Iio.mem_nhds ht)
    exact this
  have hfun : (fun p : ℝ × ℝ => deriv (rieszFamily p.1) p.2) =ᶠ[𝓝 (s,t)]
      fun p : ℝ × ℝ => p.1 * (2 - 2*p.2) ^ (-p.1/2 - 1) := by
    filter_upwards [hopen] with p hp
    exact deriv_rieszFamily p.1 hp
  have hcont : ContinuousAt (fun p : ℝ × ℝ => p.1 * (2 - 2*p.2) ^ (-p.1/2 - 1)) (s, t) := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => p.1) (s,t) := continuous_fst.continuousAt
    have hbase : ContinuousAt (fun p : ℝ × ℝ => (2 : ℝ) - 2*p.2) (s,t) := by fun_prop
    have hexp : ContinuousAt (fun p : ℝ × ℝ => -p.1/2 - 1) (s,t) := by fun_prop
    have hpair : ContinuousAt (fun p : ℝ × ℝ => ((2:ℝ) - 2*p.2, -p.1/2 - 1)) (s,t) :=
      hbase.prodMk hexp
    have hrp : Tendsto (fun p : ℝ × ℝ => ((2:ℝ) - 2*p.2) ^ (-p.1/2 - 1)) (𝓝 (s,t))
        (𝓝 (((2:ℝ) - 2*t) ^ (-s/2 - 1))) :=
      hbase.tendsto.rpow hexp.tendsto (Or.inl hpos)
    exact h1.mul hrp
  exact hcont.congr_of_eventuallyEq hfun

lemma continuousAt_iteratedDeriv2_rieszFamily_pair {s t : ℝ} (ht : t < 1) :
    ContinuousAt (fun p : ℝ × ℝ => iteratedDeriv 2 (rieszFamily p.1) p.2) (s, t) := by
  have hpos : (2 : ℝ) - 2 * t ≠ 0 := by linarith [two_sub_two_pos ht]
  have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), p.2 < 1 := by
    have : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), p.2 ∈ Set.Iio (1:ℝ) :=
      (continuous_snd.continuousAt).eventually (isOpen_Iio.mem_nhds ht)
    exact this
  have hfun : (fun p : ℝ × ℝ => iteratedDeriv 2 (rieszFamily p.1) p.2) =ᶠ[𝓝 (s,t)]
      fun p : ℝ × ℝ => p.1 * (p.1 + 2) * (2 - 2*p.2) ^ (-p.1/2 - 2) := by
    filter_upwards [hopen] with p hp
    exact iteratedDeriv_two_rieszFamily p.1 hp
  have hcont : ContinuousAt (fun p : ℝ × ℝ => p.1 * (p.1 + 2) * (2 - 2*p.2) ^ (-p.1/2 - 2)) (s, t) := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => p.1 * (p.1 + 2)) (s,t) := by fun_prop
    have hbase : ContinuousAt (fun p : ℝ × ℝ => (2 : ℝ) - 2*p.2) (s,t) := by fun_prop
    have hexp : ContinuousAt (fun p : ℝ × ℝ => -p.1/2 - 2) (s,t) := by fun_prop
    have hpair : ContinuousAt (fun p : ℝ × ℝ => ((2:ℝ) - 2*p.2, -p.1/2 - 2)) (s,t) :=
      hbase.prodMk hexp
    have hrp : Tendsto (fun p : ℝ × ℝ => ((2:ℝ) - 2*p.2) ^ (-p.1/2 - 2)) (𝓝 (s,t))
        (𝓝 (((2:ℝ) - 2*t) ^ (-s/2 - 2))) :=
      hbase.tendsto.rpow hexp.tendsto (Or.inl hpos)
    exact h1.mul hrp
  exact hcont.congr_of_eventuallyEq hfun


/-- Taylor Lagrange form for `rem2`: there exists `ξ` between `a` and `b` with
`rem2 f a b = (f'' a + f'' ξ)/2`. -/
lemma rem2_eq_avg {f : ℝ → ℝ} {a b : ℝ} (hb : b < 1) (ha : a < 1)
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) :
    ∃ ξ ∈ Set.uIcc a b, rem2 f a b = iteratedDeriv 2 f ξ / 2 := by
  by_cases hab : b = a
  · subst b
    exact ⟨a, Set.left_mem_uIcc, by simp [rem2_self]⟩
  have hne : a ≠ b := fun h => hab h.symm
  have hsub : Set.uIcc a b ⊆ Set.Iio 1 := by
    intro x hx
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Set.uIcc_of_le hlt.le] at hx
      exact lt_of_le_of_lt hx.2 hb
    · rw [Set.uIcc_of_ge hgt.le] at hx
      exact lt_of_le_of_lt hx.2 ha
  have hcd : ContDiffOn ℝ 2 f (Set.uIcc a b) := hf.mono hsub
  have hcd' : ContDiffOn ℝ (1 + 1) f (Set.uIcc a b) := hcd
  obtain ⟨ξ, hξ, hξeq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f)
    (x := b) (x₀ := a) (n := 1) hne hcd'
  have hξI : ξ ∈ Set.uIcc a b := ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
  have ht : taylorWithinEval f 1 (Set.uIcc a b) a b = f a + (b - a) * deriv f a := by
    rw [taylorWithinEval_succ f 0 (Set.uIcc a b) a b, taylor_within_zero_eval]
    have h1 : iteratedDerivWithin 1 f (Set.uIcc a b) a = deriv f a := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (n := 1) (uniqueDiffOn_uIcc hne)
        ((hf.contDiffAt (isOpen_Iio.mem_nhds ha)).of_le (by norm_num)) Set.left_mem_uIcc]
      simp [iteratedDeriv_one]
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one,
      pow_one, one_smul]
    rw [h1]
    ring
  rw [ht] at hξeq
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  refine ⟨ξ, hξI, ?_⟩
  have hξeq' : f b - (f a + (b - a) * deriv f a) =
      iteratedDeriv 2 f ξ * (b - a)^2 / 2 := by
    simpa using hξeq
  unfold rem2
  field_simp [hba]
  ring_nf
  nlinarith [hξeq']


private lemma tendsto_sum_finset' {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∑ i ∈ S, f i n) atTop (𝓝 (∑ i ∈ S, l i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds (x := (0:ℝ))
  | insert a s ha ih =>
      have h1 := h a (Finset.mem_insert_self _ _)
      have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have := h1.add h2
      simpa [Finset.sum_insert ha] using this

lemma rem2_rieszFamily_tendsto {s : ℕ → ℝ} {b : ℕ → ℝ} {a : ℝ}
    (hs : Tendsto s atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 a)) (ha : a < 1) :
    Tendsto (fun k => rem2 (rieszFamily (s k)) a (b k)) atTop
      (𝓝 (iteratedDeriv 2 (rieszFamily 1) a / 2)) := by
  classical
  have hb_lt : ∀ᶠ k in atTop, b k < 1 := hb.eventually (Iio_mem_nhds ha)
  let ξ : ℕ → ℝ := fun k =>
    if h : b k < 1 then
      Classical.choose (rem2_eq_avg (f := rieszFamily (s k)) (a := a) (b := b k)
        h ha (contDiffOn_rieszFamily (s k)))
    else a
  have hξ_mem : ∀ k, b k < 1 → ξ k ∈ Set.uIcc a (b k) := by
    intro k hk
    dsimp [ξ]
    rw [dif_pos hk]
    exact (Classical.choose_spec (rem2_eq_avg (f := rieszFamily (s k)) (a := a) (b := b k)
      hk ha (contDiffOn_rieszFamily (s k)))).1
  have hξ_eq : ∀ k, b k < 1 →
      rem2 (rieszFamily (s k)) a (b k) = iteratedDeriv 2 (rieszFamily (s k)) (ξ k) / 2 := by
    intro k hk
    dsimp [ξ]
    rw [dif_pos hk]
    exact (Classical.choose_spec (rem2_eq_avg (f := rieszFamily (s k)) (a := a) (b := b k)
      hk ha (contDiffOn_rieszFamily (s k)))).2
  have hξ_tend : Tendsto ξ atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb ε hε
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hbk := hN k hk
    by_cases hlt : b k < 1
    · have hmem := hξ_mem k hlt
      have hle : |ξ k - a| ≤ |b k - a| := by
        rcases le_total a (b k) with hle | hge
        · rw [Set.uIcc_of_le hle] at hmem
          rw [abs_of_nonneg (sub_nonneg.mpr hmem.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hmem.2]
        · rw [Set.uIcc_of_ge hge] at hmem
          rw [abs_of_nonpos (sub_nonpos.mpr hmem.2), abs_of_nonpos (sub_nonpos.mpr hge)]
          linarith [hmem.1]
      have hbk' : |b k - a| < ε := by simpa [Real.dist_eq] using hbk
      exact lt_of_le_of_lt hle hbk'
    · have : ξ k = a := by dsimp [ξ]; rw [dif_neg hlt]
      rw [this, sub_self, abs_zero]
      exact hε
  have hcont : Tendsto (fun k => iteratedDeriv 2 (rieszFamily (s k)) (ξ k)) atTop
      (𝓝 (iteratedDeriv 2 (rieszFamily 1) a)) := by
    have hpair : Tendsto (fun k => (s k, ξ k)) atTop (𝓝 (1, a)) := hs.prodMk_nhds hξ_tend
    have hca := continuousAt_iteratedDeriv2_rieszFamily_pair (s := 1) (t := a) ha
    have := hca.tendsto.comp hpair
    simpa [Function.comp_def] using this
  have havg : Tendsto (fun k => iteratedDeriv 2 (rieszFamily (s k)) (ξ k) / 2) atTop
      (𝓝 (iteratedDeriv 2 (rieszFamily 1) a / 2)) := hcont.div_const 2
  refine havg.congr' ?_
  filter_upwards [hb_lt] with k hk
  exact (hξ_eq k hk).symm

lemma Qenergy_tendsto_family {s : ℕ → ℝ} {r : ℕ → ℝ} {v : ℕ → Points 7} {w : Points 7}
    (hs : Tendsto s atTop (𝓝 1)) (hr : Tendsto r atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun k => Qenergy (rieszFamily (s k)) bipyramid (r k, v k)) atTop
      (𝓝 (Qenergy (rieszFamily 1) bipyramid (0, w))) := by
  classical
  have hcfg : Configuration bipyramid := bipyramid_configuration
  have hpair : Tendsto (fun k => (r k, v k)) atTop (𝓝 (0, w)) := hr.prodMk_nhds hv
  have hinner_bip : ∀ i j : Fin 7, i < j → ⟪bipyramid i, bipyramid j⟫ < 1 := by
    intro i j hij
    exact (inner_lt_one_iff_real_of_norm_eq_one (bipyramid_unit i) (bipyramid_unit j)).mpr
      (hcfg.1.ne (ne_of_lt hij))
  unfold Qenergy
  apply tendsto_sum_finset'
  intro i _
  apply tendsto_sum_finset'
  intro j hj
  have hij : i < j := (Finset.mem_filter.mp hj).2
  let a : ℝ := ⟪bipyramid i, bipyramid j⟫
  have ha : a < 1 := hinner_bip i j hij
  let d : ℕ → ℝ := fun k => edgeSloped bipyramid (v k) (r k) i j
  have hd0 : Tendsto d atTop (𝓝 (edgeSloped bipyramid w 0 i j)) := by
    have hF : Continuous (fun q : ℝ × Points 7 => edgeSloped bipyramid q.2 q.1 i j) := by
      unfold edgeSloped edgeD; fun_prop
    have := hF.continuousAt.tendsto.comp hpair
    simpa [d, Function.comp_def] using this
  have hb : Tendsto (fun k => a + r k * d k) atTop (𝓝 a) := by
    have h1 : Tendsto (fun k => r k * d k) atTop (𝓝 (0 * edgeSloped bipyramid w 0 i j)) :=
      hr.mul hd0
    simpa using (tendsto_const_nhds (x := a)).add h1
  have hrem : Tendsto (fun k => 2 * rem2 (rieszFamily (s k)) a (a + r k * d k) * (d k)^2) atTop
      (𝓝 (2 * (iteratedDeriv 2 (rieszFamily 1) a / 2) * (edgeSloped bipyramid w 0 i j)^2)) := by
    have hR := rem2_rieszFamily_tendsto hs hb ha
    have hd2 := hd0.pow 2
    exact (tendsto_const_nhds.mul hR).mul hd2
  have hder : Tendsto (fun k => deriv (rieszFamily (s k)) a) atTop
      (𝓝 (deriv (rieszFamily 1) a)) := by
    have hpair2 : Tendsto (fun k => (s k, a)) atTop (𝓝 (1, a)) :=
      hs.prodMk_nhds tendsto_const_nhds
    have hca := continuousAt_deriv_rieszFamily_pair (s := 1) (t := a) ha
    have := hca.tendsto.comp hpair2
    simpa [Function.comp_def] using this
  have hquad : Tendsto (fun k => 2 * ⟪v k i, v k j⟫ - a * (‖v k i‖^2 + ‖v k j‖^2)) atTop
      (𝓝 (2 * ⟪w i, w j⟫ - a * (‖w i‖^2 + ‖w j‖^2))) := by
    have hF : Continuous (fun Z : Points 7 => 2 * ⟪Z i, Z j⟫ - a * (‖Z i‖^2 + ‖Z j‖^2)) := by
      fun_prop
    have := hF.continuousAt.tendsto.comp hv
    simpa [Function.comp_def] using this
  have hsum := hrem.add (hder.mul hquad)
  have hlim_eq :
      (2 * (iteratedDeriv 2 (rieszFamily 1) a / 2) * (edgeSloped bipyramid w 0 i j)^2 +
        deriv (rieszFamily 1) a * (2 * ⟪w i, w j⟫ - a * (‖w i‖^2 + ‖w j‖^2)))
      = (let d := edgeSloped bipyramid (0, w).2 (0, w).1 i j
         let a := ⟪bipyramid i, bipyramid j⟫
         2 * rem2 (rieszFamily 1) a (a + (0, w).1 * d) * d^2 +
           deriv (rieszFamily 1) a * (2 * ⟪(0, w).2 i, (0, w).2 j⟫ -
             a * (‖(0, w).2 i‖^2 + ‖(0, w).2 j‖^2))) := by
    simp only [rem2_self, zero_mul, add_zero]
    ring
  rw [hlim_eq] at hsum
  exact hsum


lemma config_local_strict_family
    (hP1 : ∀ v, inPentSlice v → v ≠ 0 → 0 < secondVar (rieszFamily 1) bipyramid v) :
    ∃ r > 0, ∃ δ > 0, ∀ s : ℝ, |s - 1| < δ → ∀ Y : Points 7, Configuration Y →
      dist (shape Y) (shape bipyramid) < r → shape Y ≠ shape bipyramid →
      Energy (dot (rieszFamily s)) bipyramid < Energy (dot (rieszFamily s)) Y := by
  classical
  by_contra hcon
  push_neg at hcon
  have hchoice : ∀ n : ℕ, ∃ (s : ℝ) (Y : Points 7),
      |s - 1| < (1:ℝ)/(n+1) ∧ Configuration Y ∧
      dist (shape Y) (shape bipyramid) < (1:ℝ)/(n+1) ∧ shape Y ≠ shape bipyramid ∧
      Energy (dot (rieszFamily s)) Y ≤ Energy (dot (rieszFamily s)) bipyramid := by
    intro n
    have hpos : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    obtain ⟨s, hs, Y, hY, hdist, hne, hle⟩ := hcon (1/((n:ℝ)+1)) hpos (1/((n:ℝ)+1)) hpos
    exact ⟨s, Y, by simpa using hs, hY, by simpa using hdist, hne, by simpa using hle⟩
  choose s Y hs hY hdist hne hle using hchoice
  have hB : Configuration bipyramid := bipyramid_configuration
  have hs_tend : Tendsto s atTop (𝓝 1) := by
    have hδ0 : Tendsto (fun n : ℕ => (1 : ℝ)/(n+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsub : Tendsto (fun n : ℕ => s n - 1) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => ?_) hδ0
      rw [Real.norm_eq_abs]
      exact (hs n).le
    have h := (tendsto_const_nhds (x := (1:ℝ))).add hsub
    simpa using h
  choose Z hZ hmin hortho using fun n : ℕ => nearest_horizontal (Y n)
  have hEq (n : ℕ) : shape (Z n) = shape (Y n) :=
    (shape_eq_iff _ _).mpr (hZ n)
  let ρ (n : ℕ) := ‖Z n - bipyramid‖
  have hρ (n : ℕ) : 0 < ρ n := by
    apply norm_pos_iff.mpr
    intro h
    apply hne n
    rw [← hEq n, sub_eq_zero.mp h]
  let v (n : ℕ) : Points 7 := (ρ n)⁻¹ • (Z n - bipyramid)
  have hunit (n : ℕ) : ‖v n‖ = 1 := by
    rw [show v n = (ρ n)⁻¹ • (Z n - bipyramid) by rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hρ n))]
    exact inv_mul_cancel₀ (hρ n).ne'
  have hZv (n : ℕ) : Z n = bipyramid + ρ n • v n := by
    dsimp [v]
    rw [smul_inv_smul₀ (hρ n).ne', add_comm bipyramid, sub_add_cancel]
  have hZc (n : ℕ) : Configuration (Z n) := aligned_cfg (hZ n) (hY n)
  have he (n : ℕ) : Qenergy (rieszFamily (s n)) bipyramid (ρ n, v n) ≤ 0 := by
    have hS : Stationary (rieszFamily (s n)) bipyramid := stationary_bipyramid _
    have h := Qenergy_identity (f := rieszFamily (s n)) (v := v n) (ρ n)
      bipyramid_unit (by rw [← hZv]; exact (hZc n).2) hS
    rw [← hZv, same_energy (rieszFamily (s n)) (hEq n)] at h
    by_contra! hz
    have hpos : 0 < (ρ n)^2 * Qenergy (rieszFamily (s n)) bipyramid (ρ n, v n) :=
      mul_pos (sq_pos_of_pos (hρ n)) hz
    have hE := hle n
    linarith only [h, hE, hpos]
  have hρ_lim : Tendsto ρ atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n : ℕ => 3 * ((1:ℝ)/(n+1))) (fun n => (hρ n).le)
      (fun n => ?_) ?_
    · have hd : dist (shape (Y n)) (shape bipyramid) ≤ (1:ℝ)/(n+1) := (hdist n).le
      have h := sqdist_near (Y := Y n) (Z := Z n) (r := (1:ℝ)/(n+1)) (by positivity)
        (by exact hd) (hmin n)
      simpa [ρ, Real.norm_eq_abs] using h
    · simpa using (tendsto_const_nhds (x := (3:ℝ))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : IsCompact (Metric.sphere (0 : Points 7) 1) := isCompact_sphere _ _
  obtain ⟨w, hw, φ, hφ, hwlim⟩ := hc.tendsto_subseq (x := v) (fun n => by simp [hunit n])
  have hρ0 := hρ_lim.comp hφ.tendsto_atTop
  have ht := hρ0.prodMk_nhds hwlim
  have hW : w ∈ sliceUnit := by
    refine ⟨⟨?_, ?_⟩, by simpa using hw⟩
    · intro i
      have hh (n : ℕ) : 2*⟪bipyramid i, v n i⟫ + ρ n*‖v n i‖^2 = 0 := by
        have h := radial_unit (v := v n) (ρ n) bipyramid_unit (by rw [← hZv]; exact (hZc n).2) i
        have hF : ρ n * (2*⟪bipyramid i,v n i⟫+ρ n*‖v n i‖^2) = 0 := by
          nlinarith only [h]
        exact (mul_eq_zero.mp hF).resolve_left (hρ n).ne'
      have hcont : Continuous (fun p : ℝ × Points 7 =>
          2*⟪bipyramid i,p.2 i⟫ + p.1*‖p.2 i‖^2) := by fun_prop
      have hlim := hcont.continuousAt.tendsto.comp ht
      have heq : (fun n => 2*⟪bipyramid i,v (φ n) i⟫+ρ (φ n)*‖v (φ n) i‖^2) =
          fun _ : ℕ => 0 := funext fun n => hh (φ n)
      change Tendsto (fun n => 2*⟪bipyramid i,v (φ n) i⟫+ρ (φ n)*‖v (φ n) i‖^2)
        atTop (𝓝 (2*⟪bipyramid i,w i⟫+0*‖w i‖^2)) at hlim
      rw [heq] at hlim
      have hz := tendsto_nhds_unique hlim tendsto_const_nhds
      linarith
    · intro a ha
      let T (u : Points 7) : ℝ := ∑ i, ⟪u i, a i⟫
      have hh (n : ℕ) : T (v n) = 0 := by
        dsimp [T, v]
        have hz : (∑ i, ⟪Z n i - bipyramid i, a i⟫) = 0 := hortho n a ha
        simp only [real_inner_smul_left, ← Finset.mul_sum, hz, mul_zero]
      have hcT : Continuous T := by unfold T; fun_prop
      have hl : Tendsto (fun n => T (v (φ n))) atTop (𝓝 (T w)) :=
        hcT.continuousAt.tendsto.comp hwlim
      rw [show (fun n => T (v (φ n))) = fun _ : ℕ => 0 from funext (fun n => hh (φ n))] at hl
      exact tendsto_nhds_unique hl tendsto_const_nhds
  have hQl : Tendsto (fun n => Qenergy (rieszFamily (s (φ n))) bipyramid (ρ (φ n), v (φ n))) atTop
      (𝓝 (Qenergy (rieszFamily 1) bipyramid (0, w))) :=
    Qenergy_tendsto_family (hs_tend.comp hφ.tendsto_atTop) hρ0 hwlim
  have hnpos : Qenergy (rieszFamily 1) bipyramid (0, w) ≤ 0 :=
    le_of_tendsto' hQl (fun n => he (φ n))
  rw [Qenergy_zero] at hnpos
  have hwne : w ≠ 0 := by
    intro h0; have := hW.2; rw [h0, norm_zero] at this; norm_num at this
  exact hnpos.not_gt (hP1 w hW.1 hwne)

end Sphere.Proofs.M609Local

/- Consolidated from SphereWork/M609/Main.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 800000
namespace Sphere.Proofs.M609Main
open Sphere.Tasks
open Sphere.Proofs.M609Param
open Sphere.Proofs.M609Reduce
open Sphere.Proofs.M609M3
open Sphere.Proofs.M609Gap
open Sphere.Proofs.M609Local

theorem verifiedM609_reduce (hM608 : M608) (hM130 : M130)
    (hpos1 : ∀ v, inPentSlice v → v ≠ 0 → 0 < secondVar (rieszFamily 1) bipyramid v) : M609 := by
  classical
  obtain ⟨L, rL, δL, hLinj, hLrange, hrL, hδL, hchart⟩ :=
    hM130 7 bipyramid bipyramid_configuration fullRank_bipyramid
  let L11 : Vec 11 →ₗ[ℝ] Points 7 := L
  have hLinj11 : Function.Injective L11 := hLinj
  have hLrange11 : Set.range L11 = {v | normalSlice bipyramid v} := hLrange
  have hslice_of_range : ∀ z : Vec 11, inPentSlice (L11 z) := by
    intro z
    have hmem : L11 z ∈ {v | normalSlice bipyramid v} := by
      rw [← hLrange11]; exact ⟨z, rfl⟩
    exact ⟨hmem.1, fun w hw => hmem.2 w hw⟩
  have hposL : ∀ z : Vec 11, z ≠ 0 → 0 < secondVar (rieszFamily 1) bipyramid (L11 z) := by
    intro z hz
    apply hpos1 (L11 z) (hslice_of_range z)
    intro hzero
    apply hz
    apply hLinj11
    simpa using hzero
  have hinner_lt : ∀ i j : Fin 7, i < j → ⟪bipyramid i, bipyramid j⟫ < 1 := by
    intro i j hij
    exact (inner_lt_one_iff_real_of_norm_eq_one (bipyramid_unit i) (bipyramid_unit j)).mpr
      (bipyramid_configuration.1.ne (ne_of_lt hij))
  obtain ⟨δ1, hδ1, lam, hlam, hpersist⟩ :=
    secondVar_pos_persists bipyramid bipyramid_unit hinner_lt L11 hposL
  have hslice_s : ∀ s : ℝ, |s - 1| < δ1 → ∀ v ∈ sliceUnit, 0 < secondVar (rieszFamily s) bipyramid v := by
    intro s hs v hv
    have hvmem : v ∈ Set.range L11 := by
      rw [hLrange11]
      exact ⟨hv.1.1, fun w hw => hv.1.2 w hw⟩
    obtain ⟨z, rfl⟩ := hvmem
    have hz : z ≠ 0 := by
      intro hz0
      have hnorm := hv.2
      rw [show L11 z = 0 by rw [hz0]; simp] at hnorm
      norm_num at hnorm
    have hpos := hpersist s hs z
    have hzn : 0 < ‖z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    exact lt_of_lt_of_le (mul_pos hlam hzn) hpos
  obtain ⟨rloc, hrloc, δloc, hδloc, hloc⟩ := config_local_strict_family hpos1
  obtain ⟨δgap, hδgap, εgap, hεgap, hgap⟩ := family_outer_gap hM608 rloc hrloc
  let δ : ℝ := min δ1 (min δloc δgap)
  have hδpos : 0 < δ := lt_min hδ1 (lt_min hδloc hδgap)
  refine ⟨δ, hδpos, fun s hs => ?_⟩
  have hs1 : |s - 1| < δ1 := lt_of_lt_of_le hs (min_le_left _ _)
  have hsloc : |s - 1| < δloc := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _))
  have hsgap : |s - 1| < δgap := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _))
  have hslice := hslice_s s hs1
  have hstat : Stationary (rieszFamily s) bipyramid := stationary_bipyramid _
  have hstrict : ∀ Y : Points 7, Configuration Y → shape Y ≠ shape bipyramid →
      Energy (dot (rieszFamily s)) bipyramid < Energy (dot (rieszFamily s)) Y := by
    intro Y hY hNY
    by_cases h : dist (shape Y) (shape bipyramid) < rloc
    · exact hloc s hsloc Y hY h hNY
    · have hge : rloc ≤ dist (shape Y) (shape bipyramid) := le_of_not_gt h
      have hgapY := hgap s hsgap Y hY hge
      linarith [hεgap, hgapY]
  refine ⟨⟨⟨bipyramid_configuration, fun Y hY => ?_⟩, fun Y hY => ?_⟩,
    positive_nondeg hstat bipyramid_unit hslice⟩
  · by_cases hshape : shape Y = shape bipyramid
    · exact (same_energy (rieszFamily s) hshape).symm.le
    · exact (hstrict Y hY hshape).le
  · by_contra hne
    have hstrictY := hstrict Y hY.1 hne
    have hle := hY.2 bipyramid bipyramid_configuration
    linarith

end Sphere.Proofs.M609Main

/- Consolidated from SphereWork/M609/Hpos.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
set_option maxHeartbeats 800000
namespace Sphere.Proofs.M609Hpos
open Sphere.Tasks
open Sphere.Proofs.M609Aux
open Sphere.Proofs.M609Reduce

def Bmap : (Fin 11 → ℝ) →ₗ[ℝ] Points 7 where
  toFun c := ∑ i, c i • Bfun i
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

def S : Submodule ℝ (Points 7) where
  carrier := {v | normalSlice bipyramid v}
  zero_mem' := by
    refine ⟨fun i => ?_, fun r hr => ?_⟩ <;> simp
  add_mem' := by
    intro v w hv hw
    refine ⟨fun i => ?_, fun r hr => ?_⟩
    · simp only [Pi.add_apply, inner_add_right, hv.1 i, hw.1 i, add_zero]
    · simp only [Pi.add_apply, inner_add_left, Finset.sum_add_distrib,
        hv.2 r hr, hw.2 r hr, add_zero]
  smul_mem' := by
    intro a v hv
    refine ⟨fun i => ?_, fun r hr => ?_⟩
    · simp only [Pi.smul_apply, real_inner_smul_right, hv.1 i, mul_zero]
    · simp only [Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum,
        hv.2 r hr, mul_zero]

lemma Bmap_mem_S (c : Fin 11 → ℝ) : Bmap c ∈ S := by
  dsimp [Bmap]
  exact S.sum_mem fun i _ => S.smul_mem (c i) (Bfun_normalSlice i)

def BmapS : (Fin 11 → ℝ) →ₗ[ℝ] S := Bmap.codRestrict S Bmap_mem_S

lemma Bmap_injective : Function.Injective Bmap := by
  intro c d hcd
  by_contra hne
  have hne' : c - d ≠ 0 := sub_ne_zero.mpr hne
  have hsub : Bmap (c - d) = 0 := by
    rw [map_sub, hcd, sub_self]
  have hpos := secondVar_riesz1_sum_pos (c - d) hne'
  have hzero : secondVar (rieszFamily 1) bipyramid (∑ i, (c - d) i • Bfun i) = 0 := by
    have : (∑ i, (c - d) i • Bfun i) = 0 := hsub
    rw [this]
    simp [secondVar, edgeD]
  linarith

lemma finrank_S_eq (L : Vec 11 →ₗ[ℝ] Points 7) (hLinj : Function.Injective L)
    (hLrange : Set.range L = {v | normalSlice bipyramid v}) :
    Module.finrank ℝ S = 11 := by
  have hLmem : ∀ z : Vec 11, L z ∈ S := by
    intro z
    have hz : L z ∈ Set.range L := ⟨z, rfl⟩
    rw [hLrange] at hz
    exact hz
  let Ls : Vec 11 →ₗ[ℝ] S := L.codRestrict S hLmem
  have hbij : Function.Bijective Ls := by
    constructor
    · intro z w hzw
      exact hLinj (congrArg Subtype.val hzw)
    · intro v
      have hv : (v : Points 7) ∈ Set.range L := by
        rw [hLrange]; exact v.2
      obtain ⟨z, hz⟩ := hv
      exact ⟨z, Subtype.ext hz⟩
  let e := LinearEquiv.ofBijective Ls hbij
  have h := e.finrank_eq
  rw [← h]
  simp [Vec, Module.finrank_fin_fun]

lemma range_BmapS_eq_top (L : Vec 11 →ₗ[ℝ] Points 7) (hLinj : Function.Injective L)
    (hLrange : Set.range L = {v | normalSlice bipyramid v}) :
    LinearMap.range BmapS = ⊤ := by
  have hinj : Function.Injective BmapS := by
    intro c d hcd
    exact Bmap_injective (congrArg Subtype.val hcd)
  have hfr : Module.finrank ℝ (LinearMap.range BmapS) = Module.finrank ℝ S := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_S_eq L hLinj hLrange]
    simp [Vec, Module.finrank_fin_fun]
  exact Submodule.eq_top_of_finrank_eq hfr

theorem hpos1_from_L (L : Vec 11 →ₗ[ℝ] Points 7) (hLinj : Function.Injective L)
    (hLrange : Set.range L = {v | normalSlice bipyramid v}) :
    ∀ v, inPentSlice v → v ≠ 0 → 0 < secondVar (rieszFamily 1) bipyramid v := by
  intro v hv hv0
  have hvS : v ∈ S := ⟨hv.1, fun w hw => hv.2 w hw⟩
  have hmem : (⟨v, hvS⟩ : S) ∈ LinearMap.range BmapS := by
    rw [range_BmapS_eq_top L hLinj hLrange]
    simp
  obtain ⟨c, hc⟩ := hmem
  have hvc : v = ∑ i, c i • Bfun i := by
    have := congrArg Subtype.val hc
    simpa [BmapS, Bmap] using this.symm
  have hc0 : c ≠ 0 := by
    intro h0
    apply hv0
    rw [hvc, h0]
    simp [Bmap]
  have hpos := secondVar_riesz1_sum_pos c hc0
  simpa [hvc] using hpos

end Sphere.Proofs.M609Hpos

/- Consolidated from SphereWork/M609/Final.lean. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Sphere.Tasks

namespace Sphere.Proofs

theorem verifiedM609 (hM608 : M608) (hM125 : M125) (hM130 : M130) : M609 := by
  obtain ⟨L, rL, δL, hLinj, hLrange, hrL, hδL, hchart⟩ :=
    hM130 7 bipyramid Sphere.Proofs.M609M3.bipyramid_configuration Sphere.Proofs.M609M3.fullRank_bipyramid
  exact Sphere.Proofs.M609Main.verifiedM609_reduce hM608 hM130
    (Sphere.Proofs.M609Hpos.hpos1_from_L L hLinj hLrange)


end Sphere.Proofs
