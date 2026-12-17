import SphereTasks.Part1B
import SphereTasks.Part5
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

set_option maxHeartbeats 1600000

namespace M521Work

-- The radial identity and angular simplifications below are adapted from
-- M517Aux in SphereProofs/M517.lean (project contributors, CC BY-NC 4.0).
private lemma depth_rels {m : ℝ} (hm : isCodeRoot m) :
    let b := gapDepth m (2 * Real.pi / 3)
    0 < b ∧ b < 1 ∧ (3 * b ^ 2 - 1) / 2 = m ∧
      Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - b ^ 2) / 2 = m * (1 + b) := by
  obtain ⟨hl, hu, hp⟩ := hm
  have hm₀ : 0 < m := by linarith
  have hm₁ : m < 1 / 4 := by linarith
  have hm₂ : m ^ 2 ≤ 1 / 16 := by nlinarith
  let b := gapDepth m (2 * Real.pi / 3)
  have hd : 0 < 1 + 3 * m ^ 2 := by positivity
  have hb : b * (1 + 3 * m ^ 2) = 1 - 5 * m ^ 2 := by
    apply (eq_div_iff hd.ne').mp
    dsimp only [b, gapDepth]
    rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    apply (div_eq_div_iff (by nlinarith) hd.ne').mpr
    ring
  have hb_pos : 0 < b := by nlinarith
  have hb_lt : b < 1 := by nlinarith
  have hb₂ : 3 * b ^ 2 = 1 + 2 * m := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd.ne')
    calc
      3 * b ^ 2 * (1 + 3 * m ^ 2) ^ 2 = 3 * (b * (1 + 3 * m ^ 2)) ^ 2 := by ring
      _ = (1 + 2 * m) * (1 + 3 * m ^ 2) ^ 2 -
            2 * (m - 1) * (3 * m + 1) * (3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1) := by
        rw [hb]; ring
      _ = (1 + 2 * m) * (1 + 3 * m ^ 2) ^ 2 := by rw [hp]; ring
  refine ⟨hb_pos, hb_lt, by linarith, ?_⟩
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - m ^ 2),
    Real.sq_sqrt (by nlinarith : 0 ≤ 1 - b ^ 2)]
  nlinarith [hb, hb₂]

private lemma optSeven_0 : optSeven 0 = xyz 0 0 1 := by
  simp [optSeven, gapPoints]

private lemma optSeven_1 : optSeven 1 = polar codeM 0 := by
  simp [optSeven, gapPoints]

private lemma optSeven_2 :
    optSeven 2 = polar (-gapDepth codeM (2 * Real.pi / 3)) (Real.pi / 3) := by
  simp [optSeven, gapPoints]
  ring_nf

private lemma optSeven_3 : optSeven 3 = polar codeM (2 * Real.pi / 3) := by
  simp [optSeven, gapPoints]

private lemma optSeven_4 :
    optSeven 4 = polar (-gapDepth codeM (2 * Real.pi / 3)) Real.pi := by
  simp [optSeven, gapPoints]
  ring_nf

private lemma optSeven_5 : optSeven 5 = polar codeM (4 * Real.pi / 3) := by
  simp [optSeven, gapPoints]
  ring_nf

private lemma optSeven_6 :
    optSeven 6 = polar (-gapDepth codeM (2 * Real.pi / 3)) (5 * Real.pi / 3) := by
  simp [optSeven, gapPoints]
  ring_nf

private structure Frame (X : Points 7) (m b r R : ℝ) : Prop where
  north : X 0 = xyz 0 0 1
  u : X 1 = xyz r 0 m
  v : X 3 = xyz (-r/2) (r*Real.sqrt 3/2) m
  w : X 5 = xyz (-r/2) (-r*Real.sqrt 3/2) m
  a : X 4 = xyz (-R) 0 (-b)
  c : X 6 = xyz (R/2) (-R*Real.sqrt 3/2) (-b)
  e : X 2 = xyz (R/2) (R*Real.sqrt 3/2) (-b)

private lemma coordinates :
    let b := gapDepth codeM (2 * Real.pi / 3)
    Frame optSeven codeM b (Real.sqrt (1-codeM^2)) (Real.sqrt (1-b^2)) := by
  have eq3 : 2*Real.pi/3 = Real.pi - Real.pi/3 := by ring
  have eq4 : 4*Real.pi/3 = 2*Real.pi - (Real.pi - Real.pi/3) := by ring
  have eq5 : 5*Real.pi/3 = 2*Real.pi - Real.pi/3 := by ring
  refine ⟨optSeven_0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [optSeven_1, optSeven_2, optSeven_3, optSeven_4, optSeven_5, optSeven_6,
      polar, neg_sq, eq3, eq4, eq5, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_pi, Real.cos_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three, Real.sin_zero, Real.cos_zero]
    congr 1 <;> ring

private structure Rings (X : Points 7) (m b x y : ℝ) : Prop where
  upper : X 1 + X 3 + X 5 = (3*m) • X 0
  lower : X 4 + X 6 + X 2 = (-3*b) • X 0
  opp1 : X 4 + x • X 1 = (m*x-b) • X 0
  opp3 : X 6 + x • X 3 = (m*x-b) • X 0
  opp5 : X 2 + x • X 5 = (m*x-b) • X 0
  rev1 : X 1 + y • X 4 = (m-b*y) • X 0
  rev3 : X 3 + y • X 6 = (m-b*y) • X 0
  rev5 : X 5 + y • X 2 = (m-b*y) • X 0

private lemma Frame.rings {X : Points 7} {m b r R : ℝ} (H : Frame X m b r R)
    (hr : 0 < r) (hR : 0 < R) : Rings X m b (R/r) (r/R) := by
  constructor
  all_goals
    rw [H.north]
    simp only [H.u, H.v, H.w, H.a, H.c, H.e]
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp [xyz, PiLp.add_apply, PiLp.smul_apply] <;> field_simp <;> ring

private lemma inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u * x + v * y + w * z = _
  ring

private structure Table (X : Points 7) (m b : ℝ) : Prop where
  h01 : ⟪X 0, X 1⟫ = m
  h02 : ⟪X 0, X 2⟫ = -b
  h03 : ⟪X 0, X 3⟫ = m
  h04 : ⟪X 0, X 4⟫ = -b
  h05 : ⟪X 0, X 5⟫ = m
  h06 : ⟪X 0, X 6⟫ = -b
  h12 : ⟪X 1, X 2⟫ = m
  h13 : ⟪X 1, X 3⟫ = (3*m^2-1)/2
  h14 : ⟪X 1, X 4⟫ = -m*b - 2*m*(1+b)
  h15 : ⟪X 1, X 5⟫ = (3*m^2-1)/2
  h16 : ⟪X 1, X 6⟫ = m
  h23 : ⟪X 2, X 3⟫ = m
  h24 : ⟪X 2, X 4⟫ = m
  h25 : ⟪X 2, X 5⟫ = -m*b - 2*m*(1+b)
  h26 : ⟪X 2, X 6⟫ = m
  h34 : ⟪X 3, X 4⟫ = m
  h35 : ⟪X 3, X 5⟫ = (3*m^2-1)/2
  h36 : ⟪X 3, X 6⟫ = -m*b - 2*m*(1+b)
  h45 : ⟪X 4, X 5⟫ = m
  h46 : ⟪X 4, X 6⟫ = m
  h56 : ⟪X 5, X 6⟫ = m

private lemma Frame.table {X : Points 7} {m b r R : ℝ} (H : Frame X m b r R)
    (hr : r^2 = 1-m^2) (hR : R^2 = 1-b^2) (hb : (3*b^2-1)/2 = m)
    (hc : r*R/2 = m*(1+b)) : Table X m b := by
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · rw [H.north, H.u, inner_xyz]
    ring
  · rw [H.north, H.e, inner_xyz]
    ring
  · rw [H.north, H.v, inner_xyz]
    ring
  · rw [H.north, H.a, inner_xyz]
    ring
  · rw [H.north, H.w, inner_xyz]
    ring
  · rw [H.north, H.c, inner_xyz]
    ring
  · rw [H.u, H.e, inner_xyz]
    linear_combination hc
  · rw [H.u, H.v, inner_xyz]
    linear_combination - (1/2) * hr
  · rw [H.u, H.a, inner_xyz]
    linear_combination - 2 * hc
  · rw [H.u, H.w, inner_xyz]
    linear_combination - (1/2) * hr
  · rw [H.u, H.c, inner_xyz]
    linear_combination hc
  · rw [H.e, H.v, inner_xyz]
    linear_combination hc + R * r / 4 * h3
  · rw [H.e, H.a, inner_xyz]
    linear_combination - (1/2) * hR + hb
  · rw [H.e, H.w, inner_xyz]
    linear_combination - 2 * hc - R * r / 4 * h3
  · rw [H.e, H.c, inner_xyz]
    linear_combination - (1/2) * hR + hb - R * R / 4 * h3
  · rw [H.v, H.a, inner_xyz]
    linear_combination hc
  · rw [H.v, H.w, inner_xyz]
    linear_combination - (1/2) * hr - r * r / 4 * h3
  · rw [H.v, H.c, inner_xyz]
    linear_combination - 2 * hc - r * R / 4 * h3
  · rw [H.a, H.w, inner_xyz]
    linear_combination hc
  · rw [H.a, H.c, inner_xyz]
    linear_combination - (1/2) * hR + hb
  · rw [H.w, H.c, inner_xyz]
    linear_combination hc + r * R / 4 * h3

private structure Window (m b x y : ℝ) : Prop where
  ml : 0.21 < m
  mu : m < 0.22
  bl : 0.68 < b
  bu : b < 0.70
  xl : 0.72 < x
  xu : x < 0.76
  yl : 1.32 < y
  yu : y < 1.38

private lemma assembly (hM : M517) :
    ∃ b x y r R, Window codeM b x y ∧ Frame optSeven codeM b r R ∧ 0 < r ∧
      Rings optSeven codeM b x y ∧ Table optSeven codeM b := by
  let b := gapDepth codeM (2*Real.pi/3)
  let r := Real.sqrt (1-codeM^2)
  let R := Real.sqrt (1-b^2)
  have hm : isCodeRoot codeM := hM.1
  have hm1 : 0.21 < codeM := by linarith [hm.1]
  have hm2 : codeM < 0.22 := by linarith [hm.2.1]
  obtain ⟨hb0, hb1, hb, hc⟩ := depth_rels hm
  change (3*b^2-1)/2 = codeM at hb
  change 0 < b at hb0
  have hb2 : 0.68 < b := by nlinarith
  have hb3 : b < 0.70 := by nlinarith
  have hr : r^2 = 1-codeM^2 := Real.sq_sqrt (by nlinarith)
  have hR : R^2 = 1-b^2 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by nlinarith)
  have hR0 : 0 < R := Real.sqrt_pos.2 (by nlinarith)
  have hr1 : 0.975 < r := by nlinarith
  have hr2 : r < 0.98 := by nlinarith
  have hR1 : 0.715 < R := by nlinarith
  have hR2 : R < 0.734 := by nlinarith
  have H : Frame optSeven codeM b r R := coordinates
  refine ⟨b, R/r, r/R, r, R, ?_, H, hr0, H.rings hr0 hR0, H.table hr hR hb hc⟩
  refine ⟨hm1, hm2, hb2, hb3, (lt_div_iff₀ hr0).mpr ?_, (div_lt_iff₀ hr0).mpr ?_,
    (lt_div_iff₀ hR0).mpr ?_, (div_lt_iff₀ hR0).mpr ?_⟩ <;> linarith

private noncomputable def northRow (X v : Points 7) :=
  edgeD X v 0 1 +
    edgeD X v 0 3 +
    edgeD X v 0 5

private noncomputable def lowerRow (X v : Points 7) :=
  edgeD X v 2 4 +
    edgeD X v 2 6 +
    edgeD X v 4 6

private noncomputable def crossRow (X v : Points 7) :=
  edgeD X v 1 2 +
    edgeD X v 1 6 +
    edgeD X v 2 3 +
    edgeD X v 3 4 +
    edgeD X v 4 5 +
    edgeD X v 5 6

private noncomputable def poleRow (X v : Points 7) :=
  edgeD X v 0 2 +
    edgeD X v 0 4 +
    edgeD X v 0 6

private noncomputable def farRow (X v : Points 7) :=
  edgeD X v 1 4 +
    edgeD X v 2 5 +
    edgeD X v 3 6

private noncomputable def upperRow (X v : Points 7) :=
  edgeD X v 1 3 +
    edgeD X v 1 5 +
    edgeD X v 3 5

private lemma Rings.upperD {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    upperRow X v = 3*m * northRow X v := by
  have upper1 := congrArg (fun z : E => ⟪z, v 1⟫) H.upper
  have upper3 := congrArg (fun z : E => ⟪z, v 3⟫) H.upper
  have upper5 := congrArg (fun z : E => ⟪z, v 5⟫) H.upper
  have upper0 := congrArg (fun z : E => ⟪z, v 0⟫) H.upper
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at upper1 upper3 upper5 upper0
  simp only [upperRow, northRow, edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination upper1 + upper3 + upper5 - 3*m * upper0

private lemma Rings.lowerD {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    lowerRow X v = -3*b * poleRow X v := by
  have lower4 := congrArg (fun z : E => ⟪z, v 4⟫) H.lower
  have lower6 := congrArg (fun z : E => ⟪z, v 6⟫) H.lower
  have lower2 := congrArg (fun z : E => ⟪z, v 2⟫) H.lower
  have lower0 := congrArg (fun z : E => ⟪z, v 0⟫) H.lower
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at lower4 lower6 lower2 lower0
  simp only [lowerRow, poleRow, edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination lower4 + lower6 + lower2 + 3*b * lower0

private lemma Rings.allD {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    crossRow X v + farRow X v = -3*b * northRow X v + 3*m * poleRow X v := by
  have lower1 := congrArg (fun z : E => ⟪z, v 1⟫) H.lower
  have lower3 := congrArg (fun z : E => ⟪z, v 3⟫) H.lower
  have lower5 := congrArg (fun z : E => ⟪z, v 5⟫) H.lower
  have upper4 := congrArg (fun z : E => ⟪z, v 4⟫) H.upper
  have upper6 := congrArg (fun z : E => ⟪z, v 6⟫) H.upper
  have upper2 := congrArg (fun z : E => ⟪z, v 2⟫) H.upper
  have upper0 := congrArg (fun z : E => ⟪z, v 0⟫) H.upper
  have lower0 := congrArg (fun z : E => ⟪z, v 0⟫) H.lower
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at lower1 lower3 lower5 upper4 upper6 upper2 upper0 lower0
  simp only [crossRow, farRow, northRow, poleRow, edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination lower1 + lower3 + lower5 + upper4 + upper6 + upper2 + 3*b * upper0 - 3*m * lower0

private lemma Rings.farD {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    farRow X v = (m*x-b) * northRow X v + (m-b*y) * poleRow X v := by
  have opp11 := congrArg (fun z : E => ⟪z, v 1⟫) H.opp1
  have opp33 := congrArg (fun z : E => ⟪z, v 3⟫) H.opp3
  have opp55 := congrArg (fun z : E => ⟪z, v 5⟫) H.opp5
  have rev14 := congrArg (fun z : E => ⟪z, v 4⟫) H.rev1
  have rev36 := congrArg (fun z : E => ⟪z, v 6⟫) H.rev3
  have rev52 := congrArg (fun z : E => ⟪z, v 2⟫) H.rev5
  have upper0 := congrArg (fun z : E => ⟪z, v 0⟫) H.upper
  have lower0 := congrArg (fun z : E => ⟪z, v 0⟫) H.lower
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at opp11 opp33 opp55 rev14 rev36 rev52 upper0 lower0
  simp only [farRow, northRow, poleRow, edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination opp11 + opp33 + opp55 + rev14 + rev36 + rev52 - (m*x-b) * upper0 - (m-b*y) * lower0

private lemma Rings.crossD {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    crossRow X v = -(2*b+m*x)*northRow X v + (2*m+b*y)*poleRow X v := by
  linear_combination H.allD hv - H.farD hv

-- Both shorter noncontact levels lie to the left of the midpoint of
-- the two outer levels. Supporting lines to exp replace a subdivision in s.
private lemma midpoint (s m f t : ℝ) (hs : 0 < s) (ht : 2*t ≤ m+f) :
    2 * Real.exp (s*t) ≤ Real.exp (s*m) + Real.exp (s*f) := by
  have h (u : ℝ) : (s*u-s*t+1)*Real.exp (s*t) ≤ Real.exp (s*u) := by
    simpa only [← Real.exp_add, sub_add_cancel] using
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s*u-s*t)) (Real.exp_pos (s*t)).le
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hs.le)
    (Real.exp_pos (s*t)).le
  linarith only [h m, h f, h']

private noncomputable def up (s m b x : ℝ) :=
  (1-2*b-m*x)*Real.exp (s*m) + 3*m*Real.exp (s*((3*m^2-1)/2)) +
    (m*x-b)*Real.exp (s*(-m*b - 2*m*(1+b)))

private noncomputable def down (s m b y : ℝ) :=
  (-3*b+2*m+b*y)*Real.exp (s*m) + Real.exp (s*(-b)) +
    (m-b*y)*Real.exp (s*(-m*b - 2*m*(1+b)))

private lemma signs {m b x y s : ℝ} (W : Window m b x y) (hs : 0 < s) :
    up s m b x < 0 ∧ down s m b y < 0 := by
  obtain ⟨hm, hm', hb, hb', hx, hx', hy, hy'⟩ := W
  let f := -m*b - 2*m*(1+b)
  let t := (3*m^2-1)/2
  have hu := midpoint s m f t hs (by unfold t f; nlinarith)
  have hp := midpoint s m f (-b) hs (by unfold f; nlinarith)
  have ha : 1-2*b-m*x < -(1/2) := by nlinarith
  have hd : m*x-b < -(1/2) := by nlinarith
  have hc : -3*b+2*m+b*y < -(1/2) := by nlinarith
  have he : m-b*y < -(1/2) := by nlinarith
  have hg : 3*m < 1 := by linarith
  have eq (a c t : ℝ) (ha : a < -(1/2)) (hc : c < -(1/2))
      (ht : 2 * Real.exp (s*t) ≤ Real.exp (s*m) + Real.exp (s*f)) :
      a*Real.exp (s*m) + Real.exp (s*t) + c*Real.exp (s*f) < 0 := by
    linarith only [ht, mul_lt_mul_of_pos_right ha (Real.exp_pos (s*m)),
      mul_lt_mul_of_pos_right hc (Real.exp_pos (s*f))]
  refine ⟨?_, eq _ _ _ hc he hp⟩
  unfold up
  linarith only [eq _ _ _ ha hd hu, mul_lt_mul_of_pos_right hg (Real.exp_pos (s*t))]

private lemma edgeSym (X v : Points 7) (i j : Fin 7) : edgeD X v j i = edgeD X v i j := by
  unfold edgeD
  rw [real_inner_comm (X i) (v j), real_inner_comm (v i) (X j), add_comm]

private lemma deriveSoft {s : ℝ} (hs : 0 < s) (t : ℝ) :
    deriv (softExp s) t = Real.exp (s*t) := by
  have h := ((((hasDerivAt_id' t).const_mul s).exp).sub_const 1).div_const s
  unfold softExp
  simpa only [mul_one, mul_div_cancel_right₀ _ hs.ne'] using h.deriv

private lemma Table.expand {X v : Points 7} {m b s : ℝ} (T : Table X m b) (hs : 0 < s) :
    firstVar (softExp s) X v =
      Real.exp (s*m) * (northRow X v + crossRow X v + lowerRow X v) +
      Real.exp (s*((3*m^2-1)/2)) * upperRow X v + Real.exp (s*(-b)) * poleRow X v +
      Real.exp (s*(-m*b - 2*m*(1+b))) * farRow X v := by
  norm_num [firstVar, Finset.sum_filter, Fin.sum_univ_succ, Fin.succ]
  simp only [deriveSoft hs, T.h01, T.h02, T.h03, T.h04, T.h05, T.h06, T.h12,
    T.h13, T.h14, T.h15, T.h16, T.h23, T.h24, T.h25,
    T.h26, T.h34, T.h35, T.h36, T.h45, T.h46, T.h56]
  unfold northRow crossRow lowerRow upperRow poleRow farRow
  ring

private lemma splitForce {X v : Points 7} {m b x y s : ℝ} (T : Table X m b)
    (H : Rings X m b x y) (hs : 0 < s) (hv : Tangent X v) :
    firstVar (softExp s) X v = up s m b x * northRow X v + down s m b y * poleRow X v := by
  rw [T.expand hs, H.upperD hv, H.lowerD hv, H.crossD hv, H.farD hv]
  unfold up down
  ring

end M521Work
open M521Work

theorem verifiedM521 (hM517 : M517) (hM125 : M125) : M521 := by
  clear hM125
  intro s hs
  obtain ⟨b, x, y, _, _, W, _, _, H, T⟩ := assembly hM517
  obtain ⟨hu, hd⟩ := signs W hs
  have hm : 0 < codeM := by linarith [W.ml]
  have hb : 0 < b := by linarith [W.bl]
  have hx : 0 < x := by linarith [W.xl]
  have hy : 0 < y := by linarith [W.yl]
  let β := -down s codeM b y / (2*codeM+b*y)
  have hq : 0 < 2*codeM+b*y := by positivity
  have hβ : 0 < β := div_pos (neg_pos.mpr hd) hq
  have hβ' : β * (2*codeM+b*y) = -down s codeM b y :=
    div_mul_cancel₀ _ hq.ne'
  refine ⟨(2*b+codeM*x)*β - up s codeM b x, β, sub_pos.2 (lt_trans hu (by positivity)),
    hβ, ?_⟩
  intro v hv
  have hC : edgeD optSeven v 1 2 + edgeD optSeven v 3 2 + edgeD optSeven v 3 4 +
      edgeD optSeven v 5 4 + edgeD optSeven v 5 6 + edgeD optSeven v 1 6 =
      crossRow optSeven v := by
    rw [edgeSym _ _ 2 3, edgeSym _ _ 4 5]
    unfold crossRow
    ring
  unfold sevenForce
  rw [hC, splitForce T H hs hv, H.crossD hv]
  unfold northRow
  linear_combination poleRow optSeven v * hβ'

end Sphere.Proofs
