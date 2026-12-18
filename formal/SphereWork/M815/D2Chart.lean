import SphereTasks.Part5
import SphereTasks.Part8AB
import SphereWork.M815.V811.Arc
import SphereWork.M815.V814.Symmetry
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Sphere Sphere.Tasks

namespace Sphere.Work.M815

abbrev V6 := Vec 6

/-- Canonical mirror-symmetric configuration with mirror normal `e₃`, fixed point `(1,0,0)`,
and three pairs over the three planar projections `(r 0,r 1),(r 2,r 3),(r 4,r 5)`. -/
def canon (r : V6) : Points 7 :=
  ![ xyz 1 0 0,
     pairPoint (r 0) (r 1), pairBack (r 0) (r 1),
     pairPoint (r 2) (r 3), pairBack (r 2) (r 3),
     pairPoint (r 4) (r 5), pairBack (r 4) (r 5) ]

/-- Raw projection coordinates of the design arc. -/
def rawOfArc (v : ℝ) : V6 :=
  ![ V811.ax v 0, V811.ay v 0, V811.ax v 1, V811.ay v 1, V811.ax v 2, V811.ay v 2 ]

/-- The five moment coordinates (mean, diagonalized planar frame deviation) and the phase
coordinate `y₀` of the first pair. -/
def mm (r : V6) : V6 :=
  ![ 1 + 2 * (r 0 + r 2 + r 4),
     2 * (r 1 + r 3 + r 5),
     Real.sqrt (3 / 2) * ((2 * (r 0 ^ 2 + r 2 ^ 2 + r 4 ^ 2) - 4 / 3) +
       (2 * (r 1 ^ 2 + r 3 ^ 2 + r 5 ^ 2) - 7 / 3)),
     ((2 * (r 0 ^ 2 + r 2 ^ 2 + r 4 ^ 2) - 4 / 3) -
       (2 * (r 1 ^ 2 + r 3 ^ 2 + r 5 ^ 2) - 7 / 3)) / Real.sqrt 2,
     Real.sqrt 2 * (2 * (r 0 * r 1 + r 2 * r 3 + r 4 * r 5)),
     r 1 ]

lemma canon_arc (v : ℝ) : canon (rawOfArc v) = designArc v := by
  funext i
  fin_cases i <;> simp [canon, rawOfArc, designArc, V811.ax, V811.ay, V811.ang, V811.back_eq]
  all_goals congr 1 <;> push_cast <;> ring

lemma mm_arc (v : ℝ) : mm (rawOfArc v) = ![0, 0, 0, 0, 0, V811.ay v 0] := by
  obtain ⟨sx, sy, sxx, syy, sxy⟩ := V811.sums v
  funext i
  fin_cases i <;> simp [mm, rawOfArc]
  · ring_nf at sx ⊢; linarith
  · ring_nf at sy ⊢; linarith
  · ring_nf at sxx syy ⊢; linarith
  · ring_nf at sxx syy ⊢; linarith
  · ring_nf at sxy ⊢; linarith

def rawP : V6 := rawOfArc 0

lemma mm_rawP : mm rawP = 0 := by
  rw [rawP, mm_arc]
  funext i; fin_cases i <;> simp [V811.ay, V811.ang, Real.sin_pi]

lemma rawP_0 : rawP 0 = -((1 + Real.sqrt 14) / 6) := by
  have hc : Real.cos (V811.ang 0 0) = -1 := by rw [V811.ang00, Real.cos_pi]
  simp [rawP, rawOfArc, V811.ax, hc]; ring

lemma rawP_1 : rawP 1 = 0 := by
  have hs : Real.sin (V811.ang 0 0) = 0 := by rw [V811.ang00, Real.sin_pi]
  simp [rawP, rawOfArc, V811.ay, hs]

lemma rawP_2 : rawP 2 = (Real.sqrt 14 - 2) / 12 := by
  obtain ⟨c1, _⟩ := V811.cs1 0
  have hc0 : Real.cos (V811.ang 0 0) = -1 := by rw [V811.ang00, Real.cos_pi]
  have hs0 : Real.sin (V811.ang 0 0) = 0 := by rw [V811.ang00, Real.sin_pi]
  rw [hc0, hs0] at c1
  simp [rawP, rawOfArc, V811.ax, c1]; ring

lemma rawP_3 : rawP 3 = -Real.sqrt 21 / 6 := by
  obtain ⟨_, s1⟩ := V811.cs1 0
  have hc0 : Real.cos (V811.ang 0 0) = -1 := by rw [V811.ang00, Real.cos_pi]
  have hs0 : Real.sin (V811.ang 0 0) = 0 := by rw [V811.ang00, Real.sin_pi]
  rw [hc0, hs0] at s1
  have h21 : (Real.sqrt 21) ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h3s : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs7 : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg _
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hs21 : 0 ≤ Real.sqrt 21 := Real.sqrt_nonneg _
  have hprod : Real.sqrt 7 * Real.sqrt 3 = Real.sqrt 21 := by
    apply (sq_eq_sq₀ (by positivity) hs21).mp
    rw [mul_pow, h7, h3s, h21]; norm_num
  simp [rawP, rawOfArc, V811.ay, s1]
  rw [← hprod]; ring

lemma rawP_4 : rawP 4 = (Real.sqrt 14 - 2) / 12 := by
  obtain ⟨c2, _⟩ := V811.cs2 0
  have hc0 : Real.cos (V811.ang 0 0) = -1 := by rw [V811.ang00, Real.cos_pi]
  have hs0 : Real.sin (V811.ang 0 0) = 0 := by rw [V811.ang00, Real.sin_pi]
  rw [hc0, hs0] at c2
  simp [rawP, rawOfArc, V811.ax, c2]
  field_simp
  ring

lemma rawP_5 : rawP 5 = Real.sqrt 21 / 6 := by
  obtain ⟨_, s2⟩ := V811.cs2 0
  have hc0 : Real.cos (V811.ang 0 0) = -1 := by rw [V811.ang00, Real.cos_pi]
  have hs0 : Real.sin (V811.ang 0 0) = 0 := by rw [V811.ang00, Real.sin_pi]
  rw [hc0, hs0] at s2
  have h21 : (Real.sqrt 21) ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h3s : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs7 : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg _
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hs21 : 0 ≤ Real.sqrt 21 := Real.sqrt_nonneg _
  have hprod : Real.sqrt 7 * Real.sqrt 3 = Real.sqrt 21 := by
    apply (sq_eq_sq₀ (by positivity) hs21).mp
    rw [mul_pow, h7, h3s, h21]; norm_num
  simp [rawP, rawOfArc, V811.ay, s2]
  rw [← hprod]; ring

abbrev Pj (i : Fin 6) : V6 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i

private lemma hasFDerivAt_sq (raw : V6) (i : Fin 6) :
    HasFDerivAt (fun r : V6 => r i * r i) ((2 * raw i) • Pj i) raw := by
  have hi : HasFDerivAt (fun r : V6 => r i) (Pj i) raw := hasFDerivAt_apply i raw
  convert hi.mul hi using 1
  all_goals first
    | (apply ContinuousLinearMap.ext; intro v; simp [Pj]; try ring)
    | (funext r; simp [Pj, div_eq_mul_inv, Pi.sub_apply]; try ring)

private lemma hasFDerivAt_prod (raw : V6) (i j : Fin 6) :
    HasFDerivAt (fun r : V6 => r i * r j) ((raw j) • Pj i + (raw i) • Pj j) raw := by
  have hi : HasFDerivAt (fun r : V6 => r i) (Pj i) raw := hasFDerivAt_apply i raw
  have hj : HasFDerivAt (fun r : V6 => r j) (Pj j) raw := hasFDerivAt_apply j raw
  convert hi.mul hj using 1
  all_goals first
    | (apply ContinuousLinearMap.ext; intro v; simp [Pj]; try ring)
    | (funext r; simp [Pj, div_eq_mul_inv, Pi.sub_apply]; try ring)

lemma rawP_3_ne : rawP 3 ≠ 0 := by
  rw [rawP_3]
  have h : 0 < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
  linarith

lemma rawP_2_sub_0 : rawP 2 - rawP 0 = Real.sqrt 14 / 4 := by
  rw [rawP_2, rawP_0]; ring

lemma rawP_2_ne_0 : rawP 2 - rawP 0 ≠ 0 := by
  rw [rawP_2_sub_0]
  exact div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)

def Dcoord (i : Fin 6) : V6 →L[ℝ] ℝ :=
  match i with
  | 0 => (2 : ℝ) • (Pj 0 + Pj 2 + Pj 4)
  | 1 => (2 : ℝ) • (Pj 1 + Pj 3 + Pj 5)
  | 2 => Real.sqrt (3 / 2) •
      ((4 * rawP 0) • Pj 0 + (4 * rawP 2) • Pj 2 + (4 * rawP 4) • Pj 4 +
        ((4 * rawP 1) • Pj 1 + (4 * rawP 3) • Pj 3 + (4 * rawP 5) • Pj 5))
  | 3 => (1 / Real.sqrt 2) •
      (((4 * rawP 0) • Pj 0 + (4 * rawP 2) • Pj 2 + (4 * rawP 4) • Pj 4) -
        ((4 * rawP 1) • Pj 1 + (4 * rawP 3) • Pj 3 + (4 * rawP 5) • Pj 5))
  | 4 => Real.sqrt 2 • ((2 : ℝ) • ((rawP 1) • Pj 0 + (rawP 0) • Pj 1 +
      (rawP 3) • Pj 2 + (rawP 2) • Pj 3 + (rawP 5) • Pj 4 + (rawP 4) • Pj 5))
  | 5 => Pj 1

/-- Explicit derivative of the moment map at the reference raw point. -/
def Dmm : V6 →L[ℝ] V6 := ContinuousLinearMap.pi Dcoord

lemma hasFDerivAt_mm_dcoord (i : Fin 6) :
    HasFDerivAt (fun r : V6 => mm r i) (Dcoord i) rawP := by
  fin_cases i
  · -- 0
    change HasFDerivAt (fun r : V6 => 1 + 2 * (r 0 + r 2 + r 4))
      ((2 : ℝ) • (Pj 0 + Pj 2 + Pj 4)) rawP
    have h0 : HasFDerivAt (fun r : V6 => r 0) (Pj 0) rawP := hasFDerivAt_apply 0 rawP
    have h2 : HasFDerivAt (fun r : V6 => r 2) (Pj 2) rawP := hasFDerivAt_apply 2 rawP
    have h4 : HasFDerivAt (fun r : V6 => r 4) (Pj 4) rawP := hasFDerivAt_apply 4 rawP
    have h := (((h0.add h2).add h4).const_mul (2 : ℝ)).const_add (1 : ℝ)
    have hfun : (fun x : V6 => 1 + 2 * (((fun r : V6 => r 0) + fun r : V6 => r 2) + fun r : V6 => r 4) x)
        = (fun r : V6 => 1 + 2 * (r 0 + r 2 + r 4)) := by
      funext r; simp only [Pi.add_apply]; try ring
    rw [hfun] at h
    exact h
  · -- 1
    simp [mm, Dcoord]
    have h1 : HasFDerivAt (fun r : V6 => r 1) (Pj 1) rawP := hasFDerivAt_apply 1 rawP
    have h3 : HasFDerivAt (fun r : V6 => r 3) (Pj 3) rawP := hasFDerivAt_apply 3 rawP
    have h5 : HasFDerivAt (fun r : V6 => r 5) (Pj 5) rawP := hasFDerivAt_apply 5 rawP
    have h := ((h1.add h3).add h5).const_mul (2 : ℝ)
    convert h using 1
    all_goals first
      | (apply ContinuousLinearMap.ext; intro v; simp [Pj]; try ring)
      | (funext r; simp [Pj]; try ring)
  · -- 2
    simp [mm, Dcoord]
    have h0 := hasFDerivAt_sq rawP (0 : Fin 6)
    have h2 := hasFDerivAt_sq rawP (2 : Fin 6)
    have h4 := hasFDerivAt_sq rawP (4 : Fin 6)
    have h1 := hasFDerivAt_sq rawP (1 : Fin 6)
    have h3 := hasFDerivAt_sq rawP (3 : Fin 6)
    have h5 := hasFDerivAt_sq rawP (5 : Fin 6)
    have hx : HasFDerivAt (fun r : V6 => r 0 ^ 2 + r 2 ^ 2 + r 4 ^ 2)
        ((2 * rawP 0) • Pj 0 + (2 * rawP 2) • Pj 2 + (2 * rawP 4) • Pj 4) rawP := by
      have h024 := (h0.add h2).add h4
      convert h024 using 1
      all_goals first
        | (apply ContinuousLinearMap.ext; intro v; simp [Pj]; try ring)
        | (funext r; simp [Pj]; try ring)
    have hy : HasFDerivAt (fun r : V6 => r 1 ^ 2 + r 3 ^ 2 + r 5 ^ 2)
        ((2 * rawP 1) • Pj 1 + (2 * rawP 3) • Pj 3 + (2 * rawP 5) • Pj 5) rawP := by
      have h135 := (h1.add h3).add h5
      convert h135 using 1
      all_goals first
        | (apply ContinuousLinearMap.ext; intro v; simp [Pj]; try ring)
        | (funext r; simp [Pj]; try ring)
    have hx' : HasFDerivAt (fun r : V6 => 2 * (r 0 ^ 2 + r 2 ^ 2 + r 4 ^ 2) - 4 / 3)
        ((2 : ℝ) • ((2 * rawP 0) • Pj 0 + (2 * rawP 2) • Pj 2 + (2 * rawP 4) • Pj 4)) rawP := by
      simpa [sub_eq_add_neg] using (hx.const_mul (2 : ℝ)).const_add (-4 / 3 : ℝ)
    have hy' : HasFDerivAt (fun r : V6 => 2 * (r 1 ^ 2 + r 3 ^ 2 + r 5 ^ 2) - 7 / 3)
        ((2 : ℝ) • ((2 * rawP 1) • Pj 1 + (2 * rawP 3) • Pj 3 + (2 * rawP 5) • Pj 5)) rawP := by
      simpa [sub_eq_add_neg] using (hy.const_mul (2 : ℝ)).const_add (-7 / 3 : ℝ)
    have h := (hx'.add hy').const_mul (Real.sqrt (3 / 2))
    convert h using 1
    all_goals first
      | (apply ContinuousLinearMap.ext; intro v; simp [Pj]; try ring)
      | (funext r; simp [Pj]; try ring)
  · -- 3
    simp [mm, Dcoord]
    have h0 := hasFDerivAt_sq rawP (0 : Fin 6)
    have h2 := hasFDerivAt_sq rawP (2 : Fin 6)
    have h4 := hasFDerivAt_sq rawP (4 : Fin 6)
    have h1 := hasFDerivAt_sq rawP (1 : Fin 6)
    have h3 := hasFDerivAt_sq rawP (3 : Fin 6)
    have h5 := hasFDerivAt_sq rawP (5 : Fin 6)
    have hx : HasFDerivAt (fun r : V6 => r 0 ^ 2 + r 2 ^ 2 + r 4 ^ 2)
        ((2 * rawP 0) • Pj 0 + (2 * rawP 2) • Pj 2 + (2 * rawP 4) • Pj 4) rawP := by
      have h024 := (h0.add h2).add h4
      convert h024 using 1
      all_goals first
        | (apply ContinuousLinearMap.ext; intro v; simp [Pj]; try ring)
        | (funext r; simp [Pj]; try ring)
    have hy : HasFDerivAt (fun r : V6 => r 1 ^ 2 + r 3 ^ 2 + r 5 ^ 2)
        ((2 * rawP 1) • Pj 1 + (2 * rawP 3) • Pj 3 + (2 * rawP 5) • Pj 5) rawP := by
      have h135 := (h1.add h3).add h5
      convert h135 using 1
      all_goals first
        | (apply ContinuousLinearMap.ext; intro v; simp [Pj]; try ring)
        | (funext r; simp [Pj]; try ring)
    have hx' : HasFDerivAt (fun r : V6 => 2 * (r 0 ^ 2 + r 2 ^ 2 + r 4 ^ 2) - 4 / 3)
        ((2 : ℝ) • ((2 * rawP 0) • Pj 0 + (2 * rawP 2) • Pj 2 + (2 * rawP 4) • Pj 4)) rawP := by
      simpa [sub_eq_add_neg] using (hx.const_mul (2 : ℝ)).const_add (-4 / 3 : ℝ)
    have hy' : HasFDerivAt (fun r : V6 => 2 * (r 1 ^ 2 + r 3 ^ 2 + r 5 ^ 2) - 7 / 3)
        ((2 : ℝ) • ((2 * rawP 1) • Pj 1 + (2 * rawP 3) • Pj 3 + (2 * rawP 5) • Pj 5)) rawP := by
      simpa [sub_eq_add_neg] using (hy.const_mul (2 : ℝ)).const_add (-7 / 3 : ℝ)
    have h := (hx'.sub hy').const_mul ((Real.sqrt 2)⁻¹)
    convert h using 1
    all_goals first
      | (apply ContinuousLinearMap.ext; intro v; simp [Pj]; try ring)
      | (funext r; simp [Pj, div_eq_mul_inv, Pi.sub_apply]; try ring)
  · -- 4
    simp [mm, Dcoord]
    have h0 := hasFDerivAt_prod rawP (0 : Fin 6) (1 : Fin 6)
    have h2 := hasFDerivAt_prod rawP (2 : Fin 6) (3 : Fin 6)
    have h4 := hasFDerivAt_prod rawP (4 : Fin 6) (5 : Fin 6)
    have h := ((h0.add h2).add h4).const_mul (2 : ℝ)
    have h' := h.const_mul (Real.sqrt 2)
    convert h' using 1
    all_goals first
      | (apply ContinuousLinearMap.ext; intro v; simp [Pj]; try ring)
      | (funext r; simp [Pj]; try ring)
  · -- 5
    simp [mm, Dcoord]
    exact hasFDerivAt_apply 1 rawP

lemma hasFDerivAt_mm : HasFDerivAt mm Dmm rawP := by
  rw [Dmm, hasFDerivAt_pi]
  intro i
  simpa [Dcoord] using hasFDerivAt_mm_dcoord i

lemma Dmm_injective : Function.Injective Dmm := by
  intro v w h
  let d : V6 := v - w
  have hd : Dmm d = 0 := by
    simp only [d, map_sub, h, sub_self]
  have h0 : d 0 + d 2 + d 4 = 0 := by
    have e := congrFun hd 0
    simp [Dmm, Dcoord, Pj] at e
    linarith
  have h1 : d 1 = 0 := by
    have e := congrFun hd 5
    simpa [Dmm, Dcoord, Pj] using e
  have h2 : d 3 + d 5 = 0 := by
    have e := congrFun hd 1
    simp [Dmm, Dcoord, Pj] at e
    linarith
  have hA : (4 * rawP 0 * d 0 + 4 * rawP 2 * d 2 + 4 * rawP 4 * d 4) +
      (4 * rawP 1 * d 1 + 4 * rawP 3 * d 3 + 4 * rawP 5 * d 5) = 0 := by
    have e := congrFun hd 2
    have e' : Real.sqrt (3 / 2) *
        ((4 * rawP 0 * d 0 + 4 * rawP 2 * d 2 + 4 * rawP 4 * d 4) +
         (4 * rawP 1 * d 1 + 4 * rawP 3 * d 3 + 4 * rawP 5 * d 5)) = 0 := by
      simpa [Dmm, Dcoord, Pj, mul_add, mul_sub, add_mul, sub_mul] using e
    exact (mul_eq_zero.mp e').resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hB : (4 * rawP 0 * d 0 + 4 * rawP 2 * d 2 + 4 * rawP 4 * d 4) -
      (4 * rawP 1 * d 1 + 4 * rawP 3 * d 3 + 4 * rawP 5 * d 5) = 0 := by
    have e := congrFun hd 3
    have e' : (1 / Real.sqrt 2) *
        ((4 * rawP 0 * d 0 + 4 * rawP 2 * d 2 + 4 * rawP 4 * d 4) -
         (4 * rawP 1 * d 1 + 4 * rawP 3 * d 3 + 4 * rawP 5 * d 5)) = 0 := by
      simpa [Dmm, Dcoord, Pj, mul_add, mul_sub, add_mul, sub_mul] using e
    exact (mul_eq_zero.mp e').resolve_left (by positivity)
  have hX : rawP 0 * d 0 + rawP 2 * d 2 + rawP 4 * d 4 = 0 := by linarith
  have hY : rawP 1 * d 1 + rawP 3 * d 3 + rawP 5 * d 5 = 0 := by linarith
  have h3 : d 3 = 0 := by
    have hy := hY
    rw [rawP_1, rawP_3, rawP_5] at hy
    have hm : Real.sqrt 21 / 6 ≠ 0 := by positivity
    have hprod : (Real.sqrt 21 / 6) * (d 3 - d 5) = 0 := by linarith
    have hd35 : d 3 - d 5 = 0 := (mul_eq_zero.mp hprod).resolve_left hm
    linarith
  have h5 : d 5 = 0 := by linarith
  have hcross : d 4 = d 2 := by
    have e := congrFun hd 4
    have e' : Real.sqrt 2 * (2 * (rawP 1 * d 0 + rawP 0 * d 1 + rawP 3 * d 2 +
        rawP 2 * d 3 + rawP 5 * d 4 + rawP 4 * d 5)) = 0 := by
      simpa [Dmm, Dcoord, Pj, mul_add, mul_sub, add_mul, sub_mul] using e
    have hs := (mul_eq_zero.mp e').resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsum : rawP 1 * d 0 + rawP 0 * d 1 + rawP 3 * d 2 +
        rawP 2 * d 3 + rawP 5 * d 4 + rawP 4 * d 5 = 0 := by linarith
    rw [rawP_1, rawP_0, rawP_3, rawP_2, rawP_5, rawP_4, h1, h3, h5] at hsum
    ring_nf at hsum
    have hm : Real.sqrt 21 / 6 ≠ 0 := by positivity
    have hprod : (Real.sqrt 21 / 6) * (d 4 - d 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hm)
  have hd24 : d 2 + d 4 = 0 := by
    have h24 : rawP 2 = rawP 4 := by rw [rawP_2, rawP_4]
    have hcoef : (rawP 0 - rawP 2) * d 0 = 0 := by
      have hz : d 2 + d 4 = - d 0 := by linarith
      have hX' := hX
      rw [← h24] at hX'
      calc (rawP 0 - rawP 2) * d 0
          = rawP 0 * d 0 + rawP 2 * (d 2 + d 4) := by rw [hz]; ring
        _ = 0 := by linarith
    have hne : rawP 0 - rawP 2 ≠ 0 := by
      intro h
      have h' := rawP_2_sub_0
      have hs : (0 : ℝ) < Real.sqrt 14 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hd0 : d 0 = 0 := (mul_eq_zero.mp hcoef).resolve_left hne
    linarith
  have h4 : d 4 = 0 := by linarith
  have h2' : d 2 = 0 := by linarith
  have h0' : d 0 = 0 := by linarith
  have hlast : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 0 ∧ d 4 = 0 ∧ d 5 = 0 :=
    ⟨h0', h1, h2', h3, h4, h5⟩
  have : d = 0 := by
    funext i; fin_cases i <;> simp [hlast.1, hlast.2.1, hlast.2.2.1, hlast.2.2.2.1,
      hlast.2.2.2.2.1, hlast.2.2.2.2.2]
  exact sub_eq_zero.mp this

end Sphere.Work.M815
