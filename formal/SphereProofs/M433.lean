import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Sphere.Proofs
open Sphere.Tasks

namespace M433Work

private lemma liftPos {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hz : f 0 = 0) (hp : ∀ x, 0 < x → 0 < g x) :
    ∀ x, 0 < x → 0 < f x := by
  intro x hx
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g hx
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
  have h := hp c hc.1
  rw [he,hz,sub_zero,sub_zero] at h
  simpa using (lt_div_iff₀ hx).mp h

private lemma third (x : ℝ) (hx : 0 < x) :
    0 < (x-1)*Real.exp (2*x)+(x+1) := by
  let f := fun x : ℝ => (x-1)*Real.exp (2*x)+(x+1)
  let g := fun x : ℝ => (2*x-1)*Real.exp (2*x)+1
  have h (x : ℝ) : HasDerivAt f (g x) x := by
    have d := hasDerivAt_id' x
    exact (((d.sub_const 1).mul (d.const_mul 2).exp).add
      (d.add_const 1)).congr_deriv (by unfold g; ring)
  have k (x : ℝ) : HasDerivAt g (4*x*Real.exp (2*x)) x := by
    have d := (hasDerivAt_id' x).const_mul 2
    exact (((d.sub_const 1).mul d.exp).add_const 1).congr_deriv (by ring)
  exact liftPos h (by simp [f]) (liftPos k (by simp [g]) (fun x hx => by positivity)) x hx

private noncomputable def F (A C d q D x : ℝ) :=
  (A*x-3)*Real.exp (d*x) + (C*x+3) - D*x^2*Real.exp (q*x)
private noncomputable def G (A C d q D x : ℝ) :=
  (A+d*(A*x-3))*Real.exp (d*x)+C - D*(2*x+q*x^2)*Real.exp (q*x)
private noncomputable def H (A d q D x : ℝ) :=
  (2*d*A+d^2*(A*x-3))*Real.exp (d*x) - D*(2+4*q*x+q^2*x^2)*Real.exp (q*x)
private noncomputable def J (A d q D x : ℝ) :=
  (3*d^2*A+d^3*(A*x-3))*Real.exp (d*x) - D*(6*q+6*q^2*x+q^3*x^2)*Real.exp (q*x)

private lemma dF (A C d q D x : ℝ) : HasDerivAt (F A C d q D) (G A C d q D x) x := by
  have t := hasDerivAt_id' x
  have u := (((t.const_mul A).sub_const 3).mul (t.const_mul d).exp).add ((t.const_mul C).add_const 3)
  have v := ((hasDerivAt_pow 2 x).const_mul D).mul (t.const_mul q).exp
  exact (u.sub v).congr_deriv (by unfold G; norm_num; ring)

private lemma dG (A C d q D x : ℝ) : HasDerivAt (G A C d q D) (H A d q D x) x := by
  have t := hasDerivAt_id' x
  have u := (((((t.const_mul A).sub_const 3).const_mul d).const_add A).mul
    (t.const_mul d).exp).add_const C
  have v := (((t.const_mul 2).add ((hasDerivAt_pow 2 x).const_mul q)).const_mul D).mul
    (t.const_mul q).exp
  exact (u.sub v).congr_deriv (by unfold H; norm_num; ring)

private lemma dH (A d q D x : ℝ) : HasDerivAt (H A d q D) (J A d q D x) x := by
  have t := hasDerivAt_id' x
  have u := ((((t.const_mul A).sub_const 3).const_mul (d^2)).const_add (2*d*A)).mul (t.const_mul d).exp
  have v := ((((t.const_mul (4*q)).const_add 2).add ((hasDerivAt_pow 2 x).const_mul (q^2))).const_mul D).mul
    (t.const_mul q).exp
  exact (u.sub v).congr_deriv (by unfold J; norm_num; ring)

/-- After clearing the smaller exponential, the third derivative admits
    a linear exponential minorant. Its remaining margin is 80 r x (1+3x). -/
private lemma second (r : ℝ) (hr : r^2 = 5) (hp : 1 < r) (x : ℝ) (hx : 0 < x) :
    0 < F (5+3*r) (3*r-5) (2*r) (r+1) (10*r) x := by
  have r₃ : r^3 = 5*r := by rw [pow_succ,hr]
  have r₄ : r^4 = 25 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,hr]; norm_num
  refine liftPos (dF (5+3*r) (3*r-5) (2*r) (r+1) (10*r)) (by simp [F]) (liftPos (dG (5+3*r) (3*r-5) (2*r) (r+1) (10*r)) (by simp [G]; ring) ?_) x hx
  refine liftPos (dH (5+3*r) (2*r) (r+1) (10*r)) (by simp [H]; ring) ?_
  intro y hy
  have h0 : 0 < r := by linarith
  unfold J
  rw [show 2*r*y = (r-1)*y + (r+1)*y by ring,Real.exp_add,←mul_assoc,←sub_mul]
  apply mul_pos _ (Real.exp_pos _)
  have h1 : 3*(2*r)^2*(5+3*r)+(2*r)^3*((5+3*r)*y-3)
      = (300+60*r)+(600+200*r)*y := by
    ring_nf
    rw [r₄,r₃,hr]
    ring
  rw [h1]
  refine lt_of_lt_of_le ?_ (sub_le_sub
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((r-1)*y)) (by positivity)) le_rfl)
  have e : ((300+60*r)+(600+200*r)*y)*((r-1)*y+1)
      - 10*r*(6*(r+1)+6*(r+1)^2*y+(r+1)^3*y^2) = 80*r*y*(1+3*y) := by
    ring_nf
    rw [r₄,r₃,hr]
    ring
  rw [e]
  positivity

private noncomputable def A (r t P Q : ℝ) := t/r*((r+1)*P+(r-1)*Q)
private noncomputable def B (r t P Q : ℝ) := (((5+3*r)*t-3)*P+((3*r-5)*t+3)*Q)/(5*r)
private noncomputable def D (r t P Q : ℝ) := 2/(5*r)*((r*t-1)*P+(r*t+1)*Q)

private lemma coefficients (r t : ℝ) (hr : r^2 = 5) (hp : 1 < r) (ht : 0 < t) :
    let P := Real.exp ((r-1)*t)
    let Q := Real.exp (-(r+1)*t)
    4*t/2 ≤ A r t P Q ∧ (4*t)^2/8 ≤ B r t P Q ∧ 0 < D r t P Q := by
  intro P Q
  have hr' : 0 < r := by linarith
  have eq : P = Real.exp (2*r*t)*Q := by
    unfold P Q
    rw [←Real.exp_add]
    congr 1
    ring
  have hQ : 0 < Q := Real.exp_pos _
  refine ⟨?_,?_,?_⟩
  · have bound : 2*r ≤ (r+1)*P+(r-1)*Q := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((r-1)*t)) (by linarith : 0 ≤ r+1)
      have k := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(r+1)*t)) (by linarith : 0 ≤ r-1)
      unfold P Q
      linarith only [h,k]
    unfold A
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ t/r))
    exact le_of_eq (by field_simp; ring)
  · have h := mul_pos (second r hr hp t ht) hQ
    unfold F at h
    rw [sub_mul,add_mul,mul_assoc,←eq,mul_assoc,show Real.exp ((r+1)*t)*Q = 1 by
      unfold Q; rw [←Real.exp_add]; ring_nf; simp] at h
    unfold B
    rw [le_div_iff₀ (by positivity)]
    linarith only [h]
  · unfold D
    apply mul_pos (by positivity)
    have h := mul_pos (third (r*t) (by positivity)) hQ
    rw [add_mul,mul_assoc,←mul_assoc 2 r t,←eq] at h
    exact h

private lemma interpolate (r t : ℝ) (hr : r^2 = 5) (hp : 1 < r) :
    let P := Real.exp ((r-1)*t)
    let Q := Real.exp (-(r+1)*t)
    let f := cubicAt (expPot (4*t)) ((-1-r)/4) ((-1+r)/4)
    ∀ x, f x = f 0 + 2*B r t P Q +
      2*(A r t P Q*x+B r t P Q*(2*x^2-1)+D r t P Q*(4*x^3-3*x)) := by
  intro P Q f x
  have hr' : 0 < r := by linarith
  have gd (x : ℝ) : deriv (expPot (4*t)) x = expPot (4*t) x * (4*t) := by
    simpa only [expPot,mul_one] using! (((hasDerivAt_id' x).const_mul (4*t)).exp).deriv
  have ep : expPot (4*t) ((-1+r)/4) = P := by unfold expPot P; congr 1; ring
  have eq : expPot (4*t) ((-1-r)/4) = Q := by unfold expPot Q; congr 1; ring
  have hd : (-1+r)/4 - (-1-r)/4 = r/2 := by ring
  have hd' : (r/2)^2 = 5/4 := by rw [div_pow,hr]; norm_num
  unfold f cubicAt A B D
  dsimp only
  rw [gd,gd,ep,eq,hd,hd']
  have r₃ : r^3 = 5*r := by rw [pow_succ,hr]
  have r₄ : r^4 = 25 := by rw [pow_succ,r₃,mul_assoc,←sq,hr]; norm_num
  have r₅ : r^5 = 25*r := by rw [pow_succ,r₄]
  have r₆ : r^6 = 125 := by rw [pow_succ,r₅,mul_assoc,←sq,hr]; norm_num
  field_simp
  ring_nf
  rw [r₆,r₅,r₄,r₃,hr]
  ring

end M433Work

open M433Work

theorem verifiedM433 (hM407 : M407) : M433 := by
  intro s hs
  let r := Real.sqrt 5
  have hr : r^2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 1 < r := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  obtain ⟨t,ht,rfl⟩ : ∃ t, 0 < t ∧ s = 4*t := ⟨s/4,by positivity,by ring⟩
  let P := Real.exp ((r-1)*t)
  let Q := Real.exp (-(r+1)*t)
  let f := cubicAt (expPot (4*t)) ((-1-r)/4) ((-1+r)/4)
  obtain ⟨ha,hb,hd⟩ := coefficients r t hr hp ht
  refine ⟨f 0+2*B r t P Q,A r t P Q,B r t P Q,D r t P Q,ha,hb,hd,fun θ => ?_⟩
  rw [Real.cos_two_mul,Real.cos_three_mul]
  exact interpolate r t hr hp (Real.cos θ)

end Sphere.Proofs
