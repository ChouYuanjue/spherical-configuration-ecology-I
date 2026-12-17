import SphereTasks.Part1B
import SphereTasks.Part4
import SphereTasks.Part8AB
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M803

private theorem hermite_data (r s : ℝ) (hr : 0 ≤ 1+r) (hs : 0 ≤ 1+s) (k : ℕ) :
    let F := fun x : ℝ => (1+x)^k
    ∃ A B C D : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧
      F r = A ∧ deriv F r = B ∧ F s = A+(s-r)*B+(s-r)^2*C ∧
      deriv F s = B + 2*(s-r)*C + (s-r)^2*D := by
  induction k with
  | zero =>
    exact ⟨1,0,0,0,by norm_num,le_rfl,le_rfl,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨A,B,C,D,hA,hB,hC,hD,fr,dr,fs,ds⟩ := ih
    let F := fun x : ℝ => (1+x)^k
    have dd (t : ℝ) : deriv (fun x : ℝ => (1+x)^(k+1)) t = F t+(1+t)*deriv F t := by
      simp only [pow_succ]
      rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
      simp [F]
      ring
    refine ⟨(1+r)*A,A+(1+r)*B,B+(1+s)*C,C+(1+s)*D,
      mul_nonneg hr hA,add_nonneg hA (mul_nonneg hr hB),
      add_nonneg hB (mul_nonneg hs hC),add_nonneg hC (mul_nonneg hs hD),?_,?_,?_,?_⟩
    · dsimp only at fr ⊢
      rw [pow_succ,fr,mul_comm]
    · rw [dd,show F r = A from fr, show deriv F r = B from dr]
    · dsimp only at fs ⊢
      rw [pow_succ,fs]
      ring
    · rw [dd,show F s = _ from fs,show deriv F s = _ from ds]
      ring

private theorem interpolant (k : ℕ) (r s : ℝ) (hr : -1 ≤ r) (hrs : r < s)
    (hr0 : r ≤ 0) (h1 : r+2*s ≤ 0) :
    let F := fun x : ℝ => (1+x)^k
    ∃ a b c d : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
      let P := fun t : ℝ => a+b*t+c*t^2+d*t^3
      P = cubicAt F r s ∧ P r = F r ∧ P s = F s ∧
        deriv P r = deriv F r ∧ deriv P s = deriv F s := by
  intro F
  obtain ⟨A,B,C,D,_,hB,hC,hD,fr,dr,fs,ds⟩ :=
    hermite_data r s (by linarith) (by linarith) k
  let a := A-r*B+r^2*C-r^2*s*D
  let b := B-2*r*C+r*(r+2*s)*D
  let c := C-(2*r+s)*D
  let P := fun t : ℝ => a+b*t+c*t^2+D*t^3
  have hb : 0 ≤ b := add_nonneg
    (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (by linarith : 2*r ≤ 0) hC).trans hB))
    (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hr0 h1) hD)
  have hc : 0 ≤ c :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (by linarith : 2*r+s ≤ 0) hD).trans hC)
  have hne : (s-r)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hrs.ne')
  have f1 : (F s-F r-(s-r)*deriv F r)/(s-r)^2 = C := by
    rw [div_eq_iff hne,show F r = _ from fr,show F s = _ from fs,show deriv F r = _ from dr]
    ring
  have f2 : (deriv F s-deriv F r-2*(s-r)*C)/(s-r)^2 = D := by
    rw [div_eq_iff hne,show deriv F s = _ from ds,show deriv F r = _ from dr]
    ring
  have der (x : ℝ) : deriv P x = b+2*c*x+3*D*x^2 := by
    dsimp [P]
    rw [deriv_fun_add (by fun_prop) (by fun_prop),
        deriv_fun_add (by fun_prop) (by fun_prop), deriv_const_add]
    rw [deriv_const_mul _ (by fun_prop),deriv_const_mul _ (by fun_prop),
      deriv_const_mul _ (by fun_prop)]
    rw [(hasDerivAt_pow 2 x).deriv, (hasDerivAt_pow 3 x).deriv]
    norm_num
    ring
  refine ⟨a,b,c,D,hb,hc,hD,?_,?_,?_,?_,?_⟩
  · funext t
    simp only [cubicAt,f1,f2]
    rw [show F r = A from fr,show deriv F r = B from dr]
    dsimp [a,b,c]
    ring
  · rw [show F r = A from fr]
    dsimp [a,b,c]; ring
  · rw [show F s = _ from fs]
    dsimp [a,b,c]; ring
  · change deriv P r = deriv F r
    rw [der,show deriv F r = _ from dr]
    dsimp [b,c]; ring
  · change deriv P s = deriv F s
    rw [der,show deriv F s = _ from ds]
    dsimp [b,c]; ring

private theorem weights (r s w a b c d : ℝ) (rr : r^2+r/2-1/6 = 0)
    (ss : s^2+s/2-1/6 = 0) (m : w*(s-r) = 28*s+4) :
    w*(a+b*r+c*r^2+d*r^3) + (28-w)*(a+b*s+c*s^2+d*s^3) =
      28*a+b*(-4)+c*(20/3)+d*(-4) := by
  have m1 : w*r+(28-w)*s = -4 := by linarith
  have m2 : w*r^2+(28-w)*s^2 = 20/3 := by
    linear_combination w*rr + (28-w)*ss - 1/2*m1
  have m3 : w*r^3+(28-w)*s^3 = -4 := by
    linear_combination w*r*rr + (28-w)*s*ss - 1/2*m2 + 1/6*m1
  linear_combination b*m1 + c*m2 + d*m3

private theorem poly_sum (X : Points 8) (a b c d : ℝ) :
    Energy (dot (fun t : ℝ => a+b*t+c*t^2+d*t^3)) X =
      28*a + b*moment X 1 + c*moment X 2 + d*moment X 3 := by
  have n : (∑ i : Fin 8, (Finset.univ.filter (fun j => i < j)).card) = 28 := by decide
  have h : (∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j => i < j), a) = 28*a := by
    simp only [Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,← Nat.cast_sum,n,Nat.cast_ofNat]
  simp only [moment,Energy,dot,pow_one,Finset.sum_add_distrib,← Finset.mul_sum,h]

private theorem moment_bounds (hM121 : M121) (hM122 : M122)
    (X : Points 8) (hx : Configuration X) :
    -4 ≤ moment X 1 ∧ 20/3 ≤ moment X 2 ∧ -4 ≤ moment X 3 := by
  obtain ⟨m1,m2⟩ := hM122 8 X hx.2
  have m3 := hM121 8 3 X hx.2
  have hfr : 0 ≤ frameError X :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hten : 0 ≤ tensorSq X 3 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  norm_num at m1 m2 m3
  exact ⟨by linarith [sq_nonneg (‖∑ i, X i‖)],by linarith,by linarith⟩

private theorem tail_bound (X : Points 8) (hx : Configuration X)
    (R : ℝ → ℝ) (s u : ℝ) (hu : s < u)
    (hR : ∀ t, -1 ≤ t → 0 ≤ R t) (hmono : Monotone (fun t => R (max t s))) :
    (countAtLeast X u : ℝ)*R u ≤ Energy (dot R) X := by
  have hcount : (countAtLeast X u : ℝ) =
      ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        if u ≤ ⟪X i,X j⟫ then (1:ℝ) else 0 := by
    simp only [countAtLeast,Nat.cast_sum,Finset.sum_boole,Finset.filter_filter]
  rw [hcount,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold dot
  split_ifs with ht
  · rw [one_mul]
    have := hmono ht
    simpa only [max_eq_left hu.le, max_eq_left (hu.le.trans ht)] using this
  · rw [zero_mul]
    apply hR
    simpa [hx.2] using neg_le_of_abs_le (abs_real_inner_le_norm (X i) (X j))

end M803

theorem verifiedM803 (hM121 : M121) (hM122 : M122) (hM407 : M407) : M803 := by
  intro k hk r s w F
  have sq33 := Real.sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)
  have pos : 0 < Real.sqrt 33 := Real.sqrt_pos.2 (by norm_num)
  have lt : Real.sqrt 33 < 9 := by nlinarith
  have hr : -1 ≤ r := by dsimp [r]; linarith
  have hrs : r < s := by dsimp [r,s]; linarith
  obtain ⟨a,b,c,d,hb,hc,hd,hp,hpr,hps,hdr,hds⟩ :=
    M803.interpolant k r s hr hrs (by dsimp [r]; linarith)
      (by dsimp [r,s]; linarith)
  let P := fun t : ℝ => a+b*t+c*t^2+d*t^3
  change P = cubicAt F r s at hp
  change P r = F r at hpr
  change P s = F s at hps
  refine ⟨a,b,c,d,?_,?_⟩
  · rintro t (hr'|hs')
    · rw [hr']; exact ⟨hpr,hdr⟩
    · rw [Set.mem_singleton_iff.mp hs']; exact ⟨hps,hds⟩
  intro X hx u hu
  have rr : r^2+r/2-1/6 = 0 := by dsimp [r]; nlinarith only [sq33]
  have ss : s^2+s/2-1/6 = 0 := by dsimp [s]; nlinarith only [sq33]
  have hw : w*(s-r) = 28*s+4 := div_mul_cancel₀ _ (sub_ne_zero.mpr hrs.ne')
  have low : w*F r+(28-w)*F s ≤ Energy (dot P) X := by
    obtain ⟨m1,m2,m3⟩ := M803.moment_bounds hM121 hM122 X hx
    rw [← hpr,← hps]
    unfold P
    rw [M803.weights r s w a b c d rr ss hw, M803.poly_sum]
    exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left m1 hb))
      (mul_le_mul_of_nonneg_left m2 hc)) (mul_le_mul_of_nonneg_left m3 hd)
  have rem : remPower k 1 r s = fun t => F t - P t := by
    funext t
    simp only [hp,remPower,one_mul,F]
  obtain ⟨hR,hmono,_⟩ := hM407 k 1 r s hk zero_lt_one hr hrs
  rw [rem] at hR hmono
  have ht := M803.tail_bound X hx _ s u hu.1 hR hmono
  have he : Energy (dot (fun t => F t-P t)) X = shiftSum X k - Energy (dot P) X := by
    simp only [Energy,shiftSum,dot,F,Finset.sum_sub_distrib]
  rw [he] at ht
  exact (add_le_add low ht).trans_eq (by ring)

end Sphere.Proofs
