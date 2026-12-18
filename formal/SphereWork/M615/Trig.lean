import SphereWork.M615.Second
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

namespace Sphere.Proofs.M615Work

open Sphere.Tasks Real

noncomputable section

private lemma cosStep : cos step = (sqrt 5-1)/4 := by
  rw [show step = 2*(π/5) by unfold step; ring, cos_two_mul]
  have h := sin_sq_add_cos_sq (π/5)
  rw [cos_pi_div_five] at h ⊢
  nlinarith only [h, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private lemma cosFar : cos (2*step) = -(sqrt 5+1)/4 := by
  rw [show 2*step = π-π/5 by unfold step; ring,cos_pi_sub,cos_pi_div_five]
  ring

private lemma cosCoeffs (k : ℕ) (hk : k = 1 ∨ k = 2) :
    let d := (k:ℝ)*step
    (cos d, cos (2*d), cos (3*d)) =
      if k=1 then ((sqrt 5-1)/4,-(sqrt 5+1)/4,-(sqrt 5+1)/4)
      else (-(sqrt 5+1)/4,(sqrt 5-1)/4,(sqrt 5-1)/4) := by
  rcases hk with rfl|rfl
  · norm_num
    rw [cosStep,cosFar,show 3*step = 2*π - 2*step by unfold step; ring,
      cos_two_pi_sub,cosFar]
    exact ⟨rfl, by ring, by ring⟩
  · norm_num
    rw [cosFar,show 2*(2*step) = 2*π - step by unfold step; ring,
      cos_two_pi_sub,cosStep,show 3*(2*step) = step + 2*π by unfold step; ring,
      cos_add_two_pi,cosStep]
    exact ⟨by ring, rfl, rfl⟩

private lemma cosCosExpand (x y : ℝ) :
    2*cos x*cos y = cos (x+y) + cos (x-y) := by
  simp [cos_add,cos_sub]
  ring

private lemma squareCosExpand (x : ℝ) : 2*cos x^2 = 1+cos (2*x) := by
  rw [cos_two_mul]
  nlinarith only [sin_sq_add_cos_sq x]

private lemma sinDiffExpand (a b : ℝ) :
    sin (a+b)-sin (a-b) = 2*cos a*sin b := by
  simp [sin_add,sin_sub]
  ring

private lemma ampPair (k : ℕ) (hk : k = 1 ∨ k = 2) :
    let d := (k:ℝ)*step
    2*(cos (2*d)-cos d) = (if k=1 then -sqrt 5 else sqrt 5) ∧
      2 - 2*cos d*cos (2*d) + 4*responseCoefficient*sin (2*d)*sin d = pentAmp k := by
  dsimp only
  let d := (k:ℝ)*step
  have hx : 2*sin (2*d)*sin d = cos d - cos (3*d) := by
    have hminus := cos_sub (2*d) d
    have hplus := cos_add (2*d) d
    rw [show 2*d-d = d by ring] at hminus
    rw [show 2*d+d = 3*d by ring] at hplus
    rw [hminus,hplus]
    ring
  have c := cosCoeffs k hk
  change (cos d,cos (2*d),cos (3*d)) = _ at c
  rcases hk with rfl|rfl
  · norm_num at c ⊢
    rcases c with ⟨h1,h2,h3⟩
    rw [h1,h3] at hx
    have hd : d = step := by norm_num [d]
    rw [hd] at h1 h2 hx
    constructor
    · rw [h1,h2]; ring
    · rw [h1,h2]
      norm_num [responseCoefficient,pentAmp]
      nlinarith only [hx, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  · norm_num at c ⊢
    rcases c with ⟨h1,h2,h3⟩
    rw [h1,h3] at hx
    have hd : d = 2*step := by norm_num [d]
    rw [hd] at h1 h2 hx
    constructor
    · rw [h1,h2]; ring
    · rw [h1,h2]
      norm_num [responseCoefficient,pentAmp]
      nlinarith only [hx, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem ringClosedForm (j k : ℕ) (hk : k = 1 ∨ k = 2) (φ : ℝ) :
    let a := θ j
    let d := (k:ℝ)*step
    let x := 2*a-φ
    let y := 2*(a+d)-φ
    4*cos x*cos y - 2*cos d*(cos x^2+cos y^2) +
      2*responseCoefficient*(sin (2*φ-4*a)-sin (2*φ-4*(a+d)))*sin d =
        ringSecond j k φ := by
  dsimp only
  let a := θ j
  let d := (k:ℝ)*step
  let x := 2*a-φ
  let y := 2*(a+d)-φ
  let m := x+y
  change 4*cos x*cos y - 2*cos d*(cos x^2+cos y^2) +
    2*responseCoefficient*(sin (2*φ-4*a)-sin (2*φ-4*(a+d)))*sin d =
      ringSecond j k φ
  have h1 : 2*cos x*cos y = cos m + cos (2*d) := by
    rw [cosCosExpand, show x-y = -(2*d) by dsimp only [x,y]; ring, cos_neg]
  have h2 : cos x^2+cos y^2 = 1+cos m*cos (2*d) := by
    have h := cosCosExpand m (x-y)
    rw [show m+(x-y)=2*x by dsimp only [m]; ring,
        show m-(x-y)=2*y by dsimp only [m]; ring,
        show x-y=-(2*d) by dsimp only [x,y]; ring, cos_neg] at h
    linarith only [squareCosExpand x,squareCosExpand y,h]
  have h3 : sin (2*φ-4*a)-sin (2*φ-4*(a+d)) = 2*cos m*sin (2*d) := by
    rw [show 2*φ-4*a = -m+2*d by dsimp only [m,x,y]; ring,
        show 2*φ-4*(a+d) = -m-2*d by dsimp only [m,x,y]; ring,
        sinDiffExpand, cos_neg]
  have ⟨e1,e2⟩ := ampPair k hk
  change 2*(cos (2*d)-cos d) = _ at e1
  change 2-2*cos d*cos (2*d)+4*responseCoefficient*sin (2*d)*sin d = _ at e2
  rw [h2,h3]
  calc
    4*cos x*cos y - 2*cos d*(1+cos m*cos (2*d)) +
        2*responseCoefficient*(2*cos m*sin (2*d))*sin d =
        2*(cos (2*d)-cos d) +
          (2-2*cos d*cos (2*d)+4*responseCoefficient*sin (2*d)*sin d)*cos m := by
      linear_combination 2*h1
    _ = ringSecond j k φ := by
      rw [e1,e2]
      have hm : m = 4*θ j + 2*((k:ℝ)*step) - 2*φ := by
        dsimp only [m,x,y,a,d]
        ring
      rw [hm] <;> rfl

end

end Sphere.Proofs.M615Work
