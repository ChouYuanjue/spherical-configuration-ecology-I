import SphereTasks.Part4
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

namespace Sphere.Proofs
open Sphere.Tasks
open scoped BigOperators
noncomputable section

private theorem parameter_bounds (A B : ℝ) (hA : (1:ℝ)/3 < A) (hA1 : A ≤ 23/25)
    (hB : 0 < B) (hBmax : B < (1-A)/(1+3*A)) :
    0 < A-B ∧ B < 1/3 ∧ 0 < 1-A-B-A*B ∧ A*B ≤ (1-A-B-A*B)/2 := by
  have hd : 0 < 1+3*A := by linarith
  have hh := (lt_div_iff₀ hd).1 hBmax
  have hApos : 0 < A := by linarith
  have hab : A*B < 1/3 := by nlinarith [mul_pos hApos hB]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

private theorem alpha_beta (A B : ℝ) (hA : (1:ℝ)/3 < A) (hA1 : A ≤ 23/25)
    (hB : 0 < B) (hBmax : B < (1-A)/(1+3*A)) :
    0 < (3*A-1)/(A-B) ∧ 0 < (1-3*B)/(A-B) ∧
    (3*A-1)/(A-B)+(1-3*B)/(A-B)=3 ∧
    ((3*A-1)/(A-B))*((A-1)/2)+((1-3*B)/(A-B))*((B-1)/2) = (3*(A+B))/2-2 := by
  obtain ⟨hab,hb,_,_⟩ := parameter_bounds A B hA hA1 hB hBmax
  have hn : A-B ≠ 0 := ne_of_gt hab
  refine ⟨div_pos (by linarith) hab, div_pos (by linarith) hab, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring

private theorem endpoint_zero (A : ℝ) (hA : (1:ℝ)/3 ≤ A) (hA1 : A ≤ 23/25) :
    0 < 3*A/2-2+4*Real.sqrt ((1-A)/2) := by
  have h0 : 0 ≤ (1-A)/2 := by linarith
  have hr := Real.sq_sqrt h0
  have hrpos := Real.sqrt_nonneg ((1-A)/2)
  have ha : 0 ≤ A*((23:ℝ)/25-A) := mul_nonneg (by linarith) (by linarith)
  nlinarith

private theorem endpoint_upper (A : ℝ) (hA : (1:ℝ)/3 < A) (hA1 : A ≤ 23/25) :
    let C := (1-A)/(1+3*A)
    0 < 3*(A+C)/2-2+5*Real.sqrt (A*C) := by
  let C : ℝ := (1-A)/(1+3*A)
  let P : ℝ := Real.sqrt (A*C)
  have hden : 0 < 1+3*A := by linarith
  have hc : 0 < C := by dsimp [C]; exact div_pos (by linarith) hden
  have hp : 0 < P := Real.sqrt_pos.mpr (mul_pos (by linarith) hc)
  have hp2 : P^2 = A*C := Real.sq_sqrt (mul_nonneg (by linarith) hc.le)
  have hCeq : C*(1+3*A) = 1-A := by dsimp [C]; field_simp
  have hrel : A+C = 1-3*P^2 := by nlinarith [hp2,hCeq]
  have hsum : 2*P ≤ A+C := by nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt C), Real.sq_sqrt (show 0 ≤ A by linarith), Real.sq_sqrt hc.le, Real.sqrt_nonneg A, Real.sqrt_nonneg C, Real.sqrt_mul (show 0 ≤ A by linarith) C]
  have hpupper : P ≤ 1/3 := by nlinarith
  have hAprod : 0 ≤ (A-1/3)*((23:ℝ)/25-A) := mul_nonneg (by linarith) (by linarith)
  have hnum : (23:ℝ)/1175*(1+3*A) ≤ A*(1-A) := by nlinarith
  have hpeq : P^2*(1+3*A) = A*(1-A) := by
    rw [hp2]
    nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg C)]
  have hbound : (23:ℝ)/1175 ≤ P^2 := by
    by_contra hh
    have hlt : P^2 < (23:ℝ)/1175 := lt_of_not_ge hh
    have hm := mul_lt_mul_of_pos_right hlt hden
    nlinarith
  have hlow : (1:ℝ)/9 < P := by nlinarith
  have hP1 : 0 < 1-P := by linarith
  have hP9 : 0 < 9*P-1 := by linarith
  have hf : 0 < (1-P)*(9*P-1)/2 := by positivity
  change 0 < 3*(A+C)/2-2+5*P
  nlinarith

private theorem sqrt_chord (x y u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    u*Real.sqrt x + v*Real.sqrt y ≤ Real.sqrt (u*x+v*y) := by
  have hh := Real.strictConcaveOn_sqrt.concaveOn.2 (show x ∈ Set.Ici 0 from hx)
    (show y ∈ Set.Ici 0 from hy) hu hv huv
  simpa only [smul_eq_mul] using hh

private theorem moment_positive (A B : ℝ) (hA : (1:ℝ)/3 < A) (hA1 : A ≤ 23/25)
    (hB : 0 < B) (hBmax : B < (1-A)/(1+3*A)) :
    0 < 3*(A+B)/2-2 + Real.sqrt (A*B) + 4*Real.sqrt ((1-A-B-A*B)/2) := by
  let C : ℝ := (1-A)/(1+3*A)
  let t : ℝ := B/C
  let P : ℝ := Real.sqrt (A*C)
  let R : ℝ := Real.sqrt ((1-A)/2)
  have hden : 0 < 1+3*A := by linarith
  have hc : 0 < C := by dsimp [C]; exact div_pos (by linarith) hden
  have hbC : B < C := hBmax
  have ht : 0 ≤ t := div_nonneg hB.le hc.le
  have ht1 : t ≤ 1 := (div_le_one hc).2 hbC.le
  have htc : t*C = B := by dsimp [t]; field_simp
  have hCeq : C*(1+3*A)=1-A := by dsimp [C]; field_simp
  have hA0 : 0 ≤ A := by linarith
  have hR0 : 0 ≤ (1-A)/2 := by linarith
  have hP0 : 0 ≤ A*C := mul_nonneg hA0 hc.le
  have hR := sqrt_chord ((1-A)/2) (A*C) (1-t) t hR0 hP0 (by linarith) ht (by ring)
  have hP := sqrt_chord 0 (A*C) (1-t) t (by norm_num) hP0 (by linarith) ht (by ring)
  have hRarg : (1-t)*((1-A)/2) + t*(A*C) = (1-A-B-A*B)/2 := by nlinarith [hCeq,htc]
  have hParg : (1-t)*0+t*(A*C) = A*B := by rw [← htc]; ring
  rw [hRarg] at hR
  rw [hParg] at hP
  simp only [Real.sqrt_zero, mul_zero, zero_add] at hP
  have hM0 := endpoint_zero A hA.le hA1
  have hM1 := endpoint_upper A hA hA1
  change 0 < 3*(A+C)/2-2+5*P at hM1
  change 0 < 3*A/2-2+4*R at hM0
  have hprod0 : 0 ≤ (1-t)*(3*A/2-2+4*R) := mul_nonneg (by linarith) hM0.le
  have hprod1 : 0 < t*(3*(A+C)/2-2+5*P) := mul_pos (by dsimp [t]; positivity) hM1
  change (1-t)*R+t*P ≤ Real.sqrt ((1-A-B-A*B)/2) at hR
  change t*P ≤ Real.sqrt (A*B) at hP
  nlinarith [htc]

private theorem root_bounds (A B : ℝ) (hA : (1:ℝ)/3 < A) (hA1 : A ≤ 23/25)
    (hB : 0 < B) (hBmax : B < (1-A)/(1+3*A)) :
    let p := Real.sqrt (A*B)
    let r := Real.sqrt ((1-A-B-A*B)/2)
    0 < p ∧ p ≤ r ∧ p ≤ 1/3 ∧ 0 < (1-A)/2 ∧ 0 < (1-B)/2 := by
  obtain ⟨hab,hb,hr0,hpr⟩ := parameter_bounds A B hA hA1 hB hBmax
  have hA0 : 0 < A := by linarith
  have hp : 0 < Real.sqrt (A*B) := Real.sqrt_pos.mpr (mul_pos hA0 hB)
  have hpr' : Real.sqrt (A*B) ≤ Real.sqrt ((1-A-B-A*B)/2) := Real.sqrt_le_sqrt hpr
  have hp2 := Real.sq_sqrt (mul_nonneg hA0.le hB.le)
  have hbprod : 0 ≤ (1/3-A)*(B-1/3) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have habmax : A*B ≤ 1/9 := by nlinarith
  have hpmax : Real.sqrt (A*B) ≤ 1/3 := by nlinarith
  exact ⟨hp,hpr',hpmax,by linarith,by linarith⟩

private theorem root_ge_c (A B : ℝ) (hA : (1:ℝ)/3 < A) (hA1 : A ≤ 23/25)
    (hB : 0 < B) (hBmax : B < (1-A)/(1+3*A))
    (hpc : Real.sqrt (A*B) ≤ (1-A)/2) :
    (1-A)/2 ≤ Real.sqrt ((1-A-B-A*B)/2) := by
  obtain ⟨_,_,hr0,_⟩ := parameter_bounds A B hA hA1 hB hBmax
  have hp2 := Real.sq_sqrt (mul_nonneg (show 0 ≤ A by linarith) hB.le)
  have hr2 := Real.sq_sqrt (show 0 ≤ (1-A-B-A*B)/2 by linarith)
  have hp0 := Real.sqrt_nonneg (A*B)
  have hr0' := Real.sqrt_nonneg ((1-A-B-A*B)/2)
  have hc : 0 ≤ (1-A)/2 := by linarith
  have hbound : B ≤ (1-A)/2 := by
    by_contra hn
    have hh : (1-A)/2 < B := lt_of_not_ge hn
    have hm := mul_pos (show 0 < A by linarith) (show 0 < B-(1-A)/2 by linarith)
    have hn' := mul_nonneg (show 0 ≤ 1-A by linarith) (show 0 ≤ 3*A-1 by linarith)
    nlinarith
  have hm := mul_nonneg (show 0 ≤ 1+A by linarith) (show 0 ≤ (1-A)/2-B by linarith)
  nlinarith

private theorem bound_u (A B : ℝ) (hA : (1:ℝ)/3 < A) (hA1 : A ≤ 23/25)
    (hB : 0 < B) (hBmax : B < (1-A)/(1+3*A)) :
    let p := Real.sqrt (A*B)
    let r := Real.sqrt ((1-A-B-A*B)/2)
    let c := (1-A)/2
    (max 0 (2*p-r+c))^2 ≤ 2*p*(p+c) := by
  obtain ⟨hp,hpr,_,hc,_⟩ := root_bounds A B hA hA1 hB hBmax
  dsimp only
  by_cases hpc : Real.sqrt (A*B) ≤ (1-A)/2
  · have hrc := root_ge_c A B hA hA1 hB hBmax hpc
    have hmax : max 0 (2*Real.sqrt (A*B)-Real.sqrt ((1-A-B-A*B)/2)+(1-A)/2) ≤ 2*Real.sqrt (A*B) := by
      apply max_le <;> linarith
    have h0 := le_max_left (0:ℝ) (2*Real.sqrt (A*B)-Real.sqrt ((1-A-B-A*B)/2)+(1-A)/2)
    nlinarith
  · have hcp : (1-A)/2 ≤ Real.sqrt (A*B) := le_of_not_ge hpc
    have hmax : max 0 (2*Real.sqrt (A*B)-Real.sqrt ((1-A-B-A*B)/2)+(1-A)/2) ≤ Real.sqrt (A*B)+(1-A)/2 := by
      apply max_le <;> linarith
    have h0 := le_max_left (0:ℝ) (2*Real.sqrt (A*B)-Real.sqrt ((1-A-B-A*B)/2)+(1-A)/2)
    have hh := mul_nonneg (show 0 ≤ Real.sqrt (A*B)+(1-A)/2 by linarith) (show 0 ≤ Real.sqrt (A*B)-(1-A)/2 by linarith)
    nlinarith

private theorem endpoint_margin (A : ℝ) (hA : (1:ℝ)/3 < A) (hA1 : A ≤ 23/25) :
    let C := (1-A)/(1+3*A)
    let P := Real.sqrt (A*C)
    3*(1-A)/2-C ≤ 2*P := by
  let C : ℝ := (1-A)/(1+3*A)
  let P : ℝ := Real.sqrt (A*C)
  let K : ℝ := 3*(1-A)/2-C
  have hden : 0 < 1+3*A := by linarith
  have hc : 0 < C := by dsimp [C]; exact div_pos (by linarith) hden
  have hp0 : 0 ≤ P := Real.sqrt_nonneg _
  have hp2 : P^2 = A*C := Real.sq_sqrt (mul_nonneg (by linarith) hc.le)
  have hK : 0 < K := by
    dsimp [K,C]
    rw [sub_pos, div_lt_iff₀ hden]
    nlinarith
  have h1 : 0 < 1-A := by linarith
  have h2 : 0 < 3*A-1 := by linarith
  have h3 : 0 < 27*A^2+4*A+1 := by positivity
  have hfactor : 0 < (1-A)*(3*A-1)*(27*A^2+4*A+1) := by positivity
  have hid : (4*P^2-K^2) * (4*(1+3*A)^2) = (1-A)*(3*A-1)*(27*A^2+4*A+1) := by
    rw [hp2]
    dsimp [K,C]
    field_simp
    ring
  have hsq : 0 < 4*P^2-K^2 := by
    have hd : 0 < 4*(1+3*A)^2 := by positivity
    by_contra hh
    have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) hd.le
    nlinarith
  change K ≤ 2*P
  nlinarith

private theorem root_margin (A B : ℝ) (hA : (1:ℝ)/3 < A) (hA1 : A ≤ 23/25)
    (hB : 0 < B) (hBmax : B < (1-A)/(1+3*A)) :
    0 ≤ 3*Real.sqrt ((1-A-B-A*B)/2)-Real.sqrt (A*B)+B-3*(1-A)/2 := by
  let C : ℝ := (1-A)/(1+3*A)
  let P : ℝ := Real.sqrt (A*C)
  let p : ℝ := Real.sqrt (A*B)
  let r : ℝ := Real.sqrt ((1-A-B-A*B)/2)
  have hden : 0 < 1+3*A := by linarith
  have hc : 0 < C := by dsimp [C]; exact div_pos (by linarith) hden
  have hBlt : B < C := hBmax
  have hApos : 0 < A := by linarith
  have hp : 0 < p := Real.sqrt_pos.mpr (mul_pos hApos hB)
  have hP : 0 < P := Real.sqrt_pos.mpr (mul_pos hApos hc)
  have hp2 : p^2 = A*B := Real.sq_sqrt (mul_nonneg hApos.le hB.le)
  have hP2 : P^2 = A*C := Real.sq_sqrt (mul_nonneg hApos.le hc.le)
  have hCeq : C*(1+3*A)=1-A := by dsimp [C]; field_simp
  have hr0 := (parameter_bounds A B hA hA1 hB hBmax).2.2.1
  have hr2 : r^2 = (1-A-B-A*B)/2 := Real.sq_sqrt (by linarith)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hpP : p ≤ P := by nlinarith [mul_nonneg hApos.le (show 0 ≤ C-B by linarith)]
  have hdiff : r^2 - P^2 = (1+A)*(C-B)/2 := by nlinarith [hCeq,hP2,hr2]
  have hrP : P ≤ r := by
    have := mul_nonneg (show 0 ≤ 1+A by linarith) (show 0 ≤ C-B by linarith)
    nlinarith
  have hP1 : P ≤ 1 := by
    have hs := mul_nonneg (show 0 ≤ A by linarith) (show 0 ≤ 1-A by linarith)
    nlinarith [hCeq,hP2]
  have hr1 : r ≤ 1 := by nlinarith [hr2, mul_nonneg hApos.le hB.le]
  have hD : 0 ≤ C-B := by linarith
  have hmul1 := mul_nonneg hD (show 0 ≤ 3*(1+A)/2-2 by linarith)
  have hmul2 := mul_nonneg hD (show 0 ≤ 2-(r+P) by linarith)
  have hprod : (C-B)*(r+P) ≤ 3*(r-P)*(r+P) := by nlinarith
  have hdiff' : C-B ≤ 3*(r-P) := by
    by_contra hh
    have hh' : 3*(r-P) < C-B := lt_of_not_ge hh
    have hh'' := mul_lt_mul_of_pos_right hh' (show 0 < r+P by linarith)
    linarith
  have hmargin := endpoint_margin A hA hA1
  change 3*(1-A)/2-C ≤ 2*P at hmargin
  change 0 ≤ 3*r-p+B-3*(1-A)/2
  linarith

private theorem bound_v (A B : ℝ) (hA : (1:ℝ)/3 < A) (hA1 : A ≤ 23/25)
    (hB : 0 < B) (hBmax : B < (1-A)/(1+3*A))
    (hinside : (1-B)/2 < Real.sqrt ((1-A-B-A*B)/2)+2*Real.sqrt (A*B)) :
    let p := Real.sqrt (A*B)
    let r := Real.sqrt ((1-A-B-A*B)/2)
    let d := (1-B)/2
    let mm := (3*A-1)/2
    (max 0 (2*p-r+d))^2 ≤ 2*p*(p+d+mm) := by
  obtain ⟨hp,hpr,hp1,hc,hd⟩ := root_bounds A B hA hA1 hB hBmax
  have hb3 : B < 1/3 := (parameter_bounds A B hA hA1 hB hBmax).2.1
  have hdp : Real.sqrt (A*B) ≤ (1-B)/2 := by linarith
  have hm : 0 < (3*A-1)/2 := by linarith
  dsimp only
  by_cases h : (1-B)/2 ≤ Real.sqrt ((1-A-B-A*B)/2)
  · have hmax : max 0 (2*Real.sqrt (A*B)-Real.sqrt ((1-A-B-A*B)/2)+(1-B)/2) ≤ 2*Real.sqrt (A*B) := by
      apply max_le <;> linarith
    have h0 := le_max_left (0:ℝ) (2*Real.sqrt (A*B)-Real.sqrt ((1-A-B-A*B)/2)+(1-B)/2)
    nlinarith
  · have hpos : 0 < (1-B)/2 - Real.sqrt ((1-A-B-A*B)/2) := by linarith
    have hq : (1-B)/2 - Real.sqrt ((1-A-B-A*B)/2) ≤ 2*Real.sqrt (A*B) := by linarith
    have hmax : max 0 (2*Real.sqrt (A*B)-Real.sqrt ((1-A-B-A*B)/2)+(1-B)/2) =
        2*Real.sqrt (A*B)-Real.sqrt ((1-A-B-A*B)/2)+(1-B)/2 := max_eq_right (by linarith)
    rw [hmax]
    have hmargin := root_margin A B hA hA1 hB hBmax
    have hqprod := mul_nonneg hpos.le (show 0 ≤ 2*Real.sqrt (A*B) - ((1-B)/2 - Real.sqrt ((1-A-B-A*B)/2)) by linarith)
    have hterm : 0 ≤ 2*Real.sqrt (A*B)*(3*Real.sqrt ((1-A-B-A*B)/2)-Real.sqrt (A*B)+B-3*(1-A)/2) :=
      mul_nonneg (by linarith) hmargin
    nlinarith

private def atomGap (L U w s : ℝ) :=
  (U-L)*max 0 (s-w) - (U-w)*max 0 (s-L) - (w-L)*max 0 (s-U)

private theorem atomGap_zero (L U w s : ℝ) (hL : L ≤ w) (hU : w ≤ U)
    (hs : s ≤ L ∨ U ≤ s) : atomGap L U w s = 0 := by
  unfold atomGap
  rcases hs with hs | hs
  · rw [max_eq_left (by linarith : s-w ≤ 0), max_eq_left (by linarith : s-L ≤ 0), max_eq_left (by linarith : s-U ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : 0 ≤ s-w), max_eq_right (by linarith : 0 ≤ s-L), max_eq_right (by linarith : 0 ≤ s-U)]
    ring

private def quadraticGap (p R α β u v z : ℝ) : ℝ :=
  α*max 0 (u-z) + β*max 0 (v-z) + max 0 (p-z) - (2*p-R-z)^2/(2*p)

private theorem piece_nonneg (p R α β u v L U w : ℝ) (hp : 0 < p) (hLU : L < U)
    (hLw : L ≤ w) (hwU : w ≤ U) (hpu : U ≤ p)
    (hu : u ≤ L ∨ U ≤ u) (hv : v ≤ L ∨ U ≤ v)
    (hL : 0 ≤ quadraticGap p R α β u v L) (hU : 0 ≤ quadraticGap p R α β u v U) :
    0 ≤ quadraticGap p R α β u v w := by
  have h1 := atomGap_zero L U w u hLw hwU hu
  have h2 := atomGap_zero L U w v hLw hwU hv
  have h3 := atomGap_zero L U w p hLw hwU (Or.inr hpu)
  have hq : (U-L)*(2*p-R-w)^2 - (U-w)*(2*p-R-L)^2 - (w-L)*(2*p-R-U)^2 =
      -(U-L)*(w-L)*(U-w) := by ring
  have hid : (U-L)*quadraticGap p R α β u v w - (U-w)*quadraticGap p R α β u v L -
      (w-L)*quadraticGap p R α β u v U = (U-L)*(w-L)*(U-w)/(2*p) := by
    dsimp [quadraticGap,atomGap] at *
    linear_combination α*h1 + β*h2 + h3 - (1/(2*p))*hq
  have hpos : 0 ≤ (U-L)*(w-L)*(U-w)/(2*p) := by positivity
  have hleft := mul_nonneg (show 0 ≤ U-w by linarith) hL
  have hright := mul_nonneg (show 0 ≤ w-L by linarith) hU
  nlinarith

private theorem interval_nonneg (p R α β u v l0 u0 : ℝ) (hp : 0 < p) (hl0u0 : l0 ≤ u0) (hpu : u0 ≤ p)
    (hl : 0 ≤ quadraticGap p R α β u v l0) (hu : 0 ≤ quadraticGap p R α β u v u0)
    (hucheck : u ∈ Set.Ioo l0 u0 → 0 ≤ quadraticGap p R α β u v u)
    (hvcheck : v ∈ Set.Ioo l0 u0 → 0 ≤ quadraticGap p R α β u v v) :
    ∀ w ∈ Set.Icc l0 u0, 0 ≤ quadraticGap p R α β u v w := by
  classical
  let T : Finset ℝ := {l0,u0} ∪ ({u,v} : Finset ℝ).filter (fun s => l0 < s ∧ s < u0)
  have hTl : l0 ∈ T := by simp [T]
  have hTu : u0 ∈ T := by simp [T]
  have hTb (s : ℝ) (hs : s ∈ T) : l0 ≤ s ∧ s ≤ u0 := by
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hs
    rcases hs with (rfl | rfl) | ⟨_,h1,h2⟩
    · exact ⟨le_rfl,hl0u0⟩
    · exact ⟨hl0u0,le_rfl⟩
    · exact ⟨h1.le,h2.le⟩
  have hTg (s : ℝ) (hs : s ∈ T) : 0 ≤ quadraticGap p R α β u v s := by
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hs
    rcases hs with (rfl | rfl) | ⟨(rfl | rfl),h1,h2⟩
    · exact hl
    · exact hu
    · exact hucheck ⟨h1,h2⟩
    · exact hvcheck ⟨h1,h2⟩
  intro w hw
  by_cases hwT : w ∈ T
  · exact hTg w hwT
  let left := T.filter (fun s => s ≤ w)
  let right := T.filter (fun s => w ≤ s)
  have hlne : left.Nonempty := ⟨l0, Finset.mem_filter.mpr ⟨hTl, hw.1⟩⟩
  have hrne : right.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨hTu, hw.2⟩⟩
  let L := left.max' hlne
  let U := right.min' hrne
  have hLm : L ∈ left := Finset.max'_mem left hlne
  have hUm : U ∈ right := Finset.min'_mem right hrne
  have hLT : L ∈ T := (Finset.mem_filter.mp hLm).1
  have hUT : U ∈ T := (Finset.mem_filter.mp hUm).1
  have hLw : L ≤ w := (Finset.mem_filter.mp hLm).2
  have hwU : w ≤ U := (Finset.mem_filter.mp hUm).2
  have hLw' : L < w := lt_of_le_of_ne hLw (by intro h; exact hwT (h ▸ hLT))
  have hwU' : w < U := lt_of_le_of_ne hwU (by intro h; exact hwT (h.symm ▸ hUT))
  have houtside (s : ℝ) (hs : s = u ∨ s = v) : s ≤ L ∨ U ≤ s := by
    by_contra hh
    have hsL : L < s := by push_neg at hh; exact hh.1
    have hsU : s < U := by push_neg at hh; exact hh.2
    have hls : l0 < s := lt_of_le_of_lt (hTb L hLT).1 hsL
    have hsu : s < u0 := lt_of_lt_of_le hsU (hTb U hUT).2
    have hsT : s ∈ T := by
      apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨?_,hls,hsu⟩
      simp [hs]
    by_cases hsw : s ≤ w
    · have hh' : s ≤ L := Finset.le_max' left s (Finset.mem_filter.mpr ⟨hsT,hsw⟩)
      linarith
    · have hh' : U ≤ s := Finset.min'_le right s (Finset.mem_filter.mpr ⟨hsT, le_of_not_ge hsw⟩)
      linarith
  exact piece_nonneg p R α β u v L U w hp (lt_trans hLw' hwU') hLw hwU
    (le_trans (hTb U hUT).2 hpu) (houtside u (Or.inl rfl)) (houtside v (Or.inr rfl)) (hTg L hLT) (hTg U hUT)

set_option maxHeartbeats 4000000 in
theorem verifiedM455 : M455 := by
  intro A B hA hA1 hB hBmax
  dsimp only
  let p := Real.sqrt (A*B)
  let R := Real.sqrt ((1-A-B-A*B)/2)
  let c := (1-A)/2
  let d := (1-B)/2
  let α := (3*A-1)/(A-B)
  let β := (1-3*B)/(A-B)
  let l0 := -R-2*p
  let u0 := 2*p-R
  obtain ⟨hp,hpr,hp3,hc,hd⟩ := root_bounds A B hA hA1 hB hBmax
  change 0 < p at hp
  change p ≤ R at hpr
  change p ≤ 1/3 at hp3
  change 0 < c at hc
  change 0 < d at hd
  obtain ⟨hα,hβ,hαβ,hlinear⟩ := alpha_beta A B hA hA1 hB hBmax
  change 0 < α at hα
  change 0 < β at hβ
  change α+β=3 at hαβ
  have hcd : c < d := by
    have hh := (parameter_bounds A B hA hA1 hB hBmax).1
    dsimp [c,d]; linarith
  have hlU : l0 < u0 := by dsimp [l0,u0]; linarith
  have hUp : u0 ≤ p := by dsimp [u0]; linarith
  have hmoment := moment_positive A B hA hA1 hB hBmax
  have hM : 0 < α*(-c)+β*(-d)+p+4*R := by
    change α*((A-1)/2)+β*((B-1)/2) = 3*(A+B)/2-2 at hlinear
    dsimp [c,d]
    linarith
  have hc_eq : (A-1)/2 = -c := by dsimp [c]; ring
  have hd_eq : (B-1)/2 = -d := by dsimp [d]; ring
  rw [hc_eq, hd_eq]
  constructor
  · change 0 < α*(-c)+β*(-d)+p+4*R
    exact hM
  · intro z
    change ((max 0 (u0-z))^2-(max 0 (l0-z))^2)/(2*p) ≤ α*max 0 (-c-z)+β*max 0 (-d-z)+max 0 (p-z)
    have hdiv : 0 < 2*p := by linarith
    have hquadL : (2*p-R-l0)^2/(2*p) = 8*p := by
      dsimp [l0]
      field_simp
      ring
    have hleft : 0 ≤ quadraticGap p R α β (-c) (-d) l0 := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (-c-l0)) hα.le
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (-d-l0)) hβ.le
      have h3 := le_max_right (0:ℝ) (p-l0)
      have hcoeff : (α+β+1)*l0 = 4*l0 := by rw [hαβ]; ring
      unfold quadraticGap
      rw [hquadL]
      dsimp [l0] at *
      nlinarith
    have hright : 0 ≤ quadraticGap p R α β (-c) (-d) u0 := by
      have h1 := mul_nonneg hα.le (le_max_left (0:ℝ) (-c-u0))
      have h2 := mul_nonneg hβ.le (le_max_left (0:ℝ) (-d-u0))
      have h3 := le_max_left (0:ℝ) (p-u0)
      unfold quadraticGap
      have hq : 2*p-R-u0=0 := by dsimp [u0]; ring
      rw [hq]
      norm_num only [zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div, sub_zero]
      linarith
    have hcheckc : -c ∈ Set.Ioo l0 u0 → 0 ≤ quadraticGap p R α β (-c) (-d) (-c) := by
      intro hcinside
      have hb := bound_u A B hA hA1 hB hBmax
      change (max 0 (2*p-R+c))^2 ≤ 2*p*(p+c) at hb
      unfold quadraticGap
      have hzero1 : max 0 (-c - -c) = 0 := by simp
      have hzero2 : max 0 (-d - -c) = 0 := max_eq_left (by linarith)
      have hpos : max 0 (p - -c) = p+c := by rw [max_eq_right (by linarith : 0 ≤ p - -c)]; ring
      rw [hzero1,hzero2,hpos]
      have heq : 2*p-R - -c = 2*p-R+c := by ring
      rw [heq]
      have hh : (max 0 (2*p-R+c))^2/(2*p) ≤ p+c := (div_le_iff₀ hdiv).2 (by nlinarith [hb])
      have harg : 0 ≤ 2*p-R+c := by dsimp [u0] at hcinside; linarith [hcinside.2]
      rw [max_eq_right harg] at hh
      linarith
    have hcheckd : -d ∈ Set.Ioo l0 u0 → 0 ≤ quadraticGap p R α β (-c) (-d) (-d) := by
      intro hdinside
      have hinside : d < R+2*p := by dsimp [l0] at hdinside; linarith [hdinside.1]
      have hb := bound_v A B hA hA1 hB hBmax hinside
      change (max 0 (2*p-R+d))^2 ≤ 2*p*(p+d+(3*A-1)/2) at hb
      have hαdiff : α*(d-c) = (3*A-1)/2 := by
        dsimp [α,c,d]
        have hne : A-B ≠ 0 := ne_of_gt (parameter_bounds A B hA hA1 hB hBmax).1
        field_simp
        ring
      unfold quadraticGap
      have hpos1 : max 0 (-c - -d) = d-c := by rw [max_eq_right (by linarith : 0 ≤ -c - -d)]; ring
      have hzero : max 0 (-d - -d) = 0 := by simp
      have hpos2 : max 0 (p - -d) = p+d := by rw [max_eq_right (by linarith : 0 ≤ p - -d)]; ring
      rw [hpos1,hzero,hpos2,hαdiff]
      have heq : 2*p-R - -d = 2*p-R+d := by ring
      rw [heq]
      have hh : (max 0 (2*p-R+d))^2/(2*p) ≤ p+d+(3*A-1)/2 := (div_le_iff₀ hdiv).2 (by nlinarith [hb])
      have harg : 0 ≤ 2*p-R+d := by dsimp [u0] at hdinside; linarith [hdinside.2]
      rw [max_eq_right harg] at hh
      linarith
    have hsegment := interval_nonneg p R α β (-c) (-d) l0 u0 hp hlU.le hUp hleft hright hcheckc hcheckd
    by_cases hzL : z ≤ l0
    · rw [max_eq_right (by linarith : 0 ≤ u0-z), max_eq_right (by linarith : 0 ≤ l0-z)]
      have hrat : ((u0-z)^2-(l0-z)^2)/(2*p) = -4*(R+z) := by
        dsimp [u0,l0]
        field_simp
        ring
      rw [hrat]
      have h1 := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (-c-z)) hα.le
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (-d-z)) hβ.le
      have h3 := le_max_right (0:ℝ) (p-z)
      have hcoeff : (α+β+1)*z = 4*z := by rw [hαβ]; ring
      nlinarith
    · by_cases hzU : u0 ≤ z
      · rw [max_eq_left (by linarith : u0-z ≤ 0), max_eq_left (by linarith : l0-z ≤ 0)]
        have h1 := mul_nonneg hα.le (le_max_left (0:ℝ) (-c-z))
        have h2 := mul_nonneg hβ.le (le_max_left (0:ℝ) (-d-z))
        have h3 := le_max_left (0:ℝ) (p-z)
        norm_num only [zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, sub_self, zero_div]
        linarith
      · have hz1 : l0 ≤ z := le_of_lt (lt_of_not_ge hzL)
        have hz2 : z ≤ u0 := le_of_lt (lt_of_not_ge hzU)
        have hh := hsegment z ⟨hz1,hz2⟩
        rw [max_eq_right (by linarith : 0 ≤ u0-z), max_eq_left (by linarith : l0-z ≤ 0)]
        norm_num only [zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero]
        unfold quadraticGap at hh
        change 0 ≤ α*max 0 (-c-z)+β*max 0 (-d-z)+max 0 (p-z)-(u0-z)^2/(2*p) at hh
        linarith
end
end Sphere.Proofs
