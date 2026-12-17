import SphereTasks.Part2
import SphereTasks.Part4
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Sphere.Proofs
open Sphere.Tasks
open Filter Topology

namespace M450Proof

private lemma forces (hM201 : M201) (hM202 : M202) {f : ℝ → ℝ} (hf : Spectrum f) :
    ∃ g : ℝ → ℝ, (∀ x < 1, HasDerivAt f (g x) x) ∧ (∀ x < 1, 0 < g x) ∧
      MonotoneOn g (Set.Iio 1) ∧ ConvexOn ℝ (Set.Iio 1) g := by
  obtain ⟨μ, k, hp, e⟩ := (hM201 f).mp hf
  let g := deriv (Laplace μ)
  have df (x : ℝ) (hx : x < 1) : HasDerivAt f (g x) x := by
    have d : DifferentiableAt ℝ (Laplace μ) x := by
      simpa only [iteratedDeriv_zero] using (hM202 μ hp 0 x hx).1
    apply (d.hasDerivAt.const_add k).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact e t ht
  have dg (x : ℝ) (hx : x < 1) : DifferentiableAt ℝ g x := by
    simpa only [iteratedDeriv_one] using (hM202 μ hp 1 x hx).1
  have hg : StrictMonoOn g (Set.Iio 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio _)
      (fun x hx => (dg x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have h := (hM202 μ hp 2 x (interior_subset hx)).2.2
    rw [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  have c1 : StrictConvexOn ℝ (Set.Iio 1) g := by
    refine strictConvexOn_of_deriv2_pos (convex_Iio _)
      (fun x hx => (dg x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have h := (hM202 μ hp 3 x (interior_subset hx)).2.2
    rw [show 3 = (1+1)+1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  refine ⟨g,df,?_,hg.monotoneOn,c1.convexOn⟩
  intro x hx
  simpa only [g,iteratedDeriv_one] using (hM202 μ hp 1 x hx).2.2

private lemma roots : ∃! x, firstRingRoot x := by
  let P := fun t : ℝ => 3*t^3-9*t^2-3*t+1
  have ant : StrictAntiOn P (Set.Ioo 0.21013 0.21014) := by
    intro x hx y hy e
    obtain ⟨a,b⟩ := hx
    obtain ⟨c,d⟩ := hy
    have q : 3*x^2+3*x*y+3*y^2-9*x-9*y-3 < 0 := by nlinarith
    unfold P
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr e) q]
  have lo : 0 < P 0.21013 := by norm_num [P]
  have hi : P 0.21014 < 0 := by norm_num [P]
  have co : Continuous P := by unfold P; fun_prop
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' (by norm_num : (0.21013:ℝ) ≤ 0.21014)
    co.continuousOn ⟨hi.le,lo.le⟩
  have mem : x ∈ Set.Ioo (0.21013:ℝ) 0.21014 := by
    refine ⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩
    · intro e;rw [← e] at h;exact lo.ne' h
    · intro e;rw [e] at h;exact hi.ne h
  refine ⟨x,⟨mem.1,mem.2,h⟩,?_⟩
  intro y hy
  exact ant.injOn ⟨hy.1,hy.2.1⟩ mem (hy.2.2.trans h.symm)

/-- Squaring the upper cross-ring inequality and using the endpoint
polynomial puts the opposite ring past its critical latitude. -/
private lemma upper {a b x r s : ℝ} (h : firstRingRoot x)
    (ax : a ≤ x) (a0 : 0.21 ≤ a) (b0 : 0.58 ≤ b)
    (r2 : r^2 = 1-a^2) (s2 : s^2 = 1-b^2) (w : 0 < r*s)
    (cc : -a*b + r*s/2 < a) : 0.68 < b ∧ a < (3*b^2-1)/2 := by
  obtain ⟨l,u,p⟩ := h
  have e : r*s < 2*a*(1+b) := by linarith
  have lt : 1-b < a^2*(5+3*b) := by
    have t := pow_lt_pow_left₀ e w.le (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow r,r2,s2] at t
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_left bad (show 0 ≤ 1+b by linarith)]
  have lt' := lt.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ a by linarith) ax 2) (show 0 ≤ 5+3*b by linarith))
  have x2 : x^2 < 0.045 := by nlinarith
  have m : 1-5*x^2 < b*(1+3*x^2) := by linarith
  have s0 : 0 < 1-5*x^2 := by linarith
  have id : 3*(1-5*x^2)^2 = (2*x+1)*(1+3*x^2)^2 := by
    linear_combination 2*(1-x)*(3*x+1)*p
  constructor
  · by_contra! bad
    linarith [mul_le_mul_of_nonneg_right bad (show 0 ≤ 1+3*x^2 by positivity)]
  · have gt := pow_lt_pow_left₀ m s0.le (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow b] at gt
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_right (show 3*b^2 ≤ 2*x+1 by linarith)
      (sq_nonneg (1+3*x^2))]


private noncomputable def rad450 (x : ℝ) := Real.sqrt (1-x^2)

private noncomputable def ringU (x : ℝ) := (3*x^2-1)/2

private noncomputable def ringC (x y : ℝ) := -x*y+rad450 x*rad450 y/2

private noncomputable def ringD (x y : ℝ) := -x*y-rad450 x*rad450 y

private lemma dr {x : ℝ} (h : 0 < 1-x^2) : HasDerivAt rad450 (-x / rad450 x) x := by
  unfold rad450
  convert (((hasDerivAt_id' x).fun_pow 2).const_sub 1).sqrt h.ne' using 1
  norm_num
  ring

set_option maxHeartbeats 600000 in
private lemma partialRing {f g o : ℝ → ℝ} (df : ∀ t < 1, HasDerivAt f (g t) t)
    {x y z : ℝ} (h : 0 < 1-x^2) (hu : ringU x < 1) (hc : ringC x y < 1)
    (hd : ringD x y < 1) (ho : HasDerivAt o z x) (k : ℝ) :
    HasDerivAt (fun t => 3*(o t+k+f (ringU t)+2*f (ringC t y)+f (ringD t y)))
      (3*(z+3*x*g (ringU x) - (2*y+x*rad450 y/rad450 x)*g (ringC x y) - (y-x*rad450 y/rad450 x)*g (ringD x y))) x := by
  have i := hasDerivAt_id' x
  have u : HasDerivAt ringU (3*x) x := by
    unfold ringU
    convert ((((i.fun_pow 2).const_mul 3).sub_const 1).div_const 2) using 1
    norm_num;ring
  have w := (dr h).mul_const (rad450 y)
  have c : HasDerivAt (fun t => ringC t y) (-y + (-x/rad450 x*rad450 y)/2) x := by
    convert (i.neg.mul_const y).add (w.div_const 2) using 1
    · rfl
    · ring
  have d : HasDerivAt (fun t => ringD t y) (-y - (-x/rad450 x*rad450 y)) x := by
    convert (i.neg.mul_const y).sub w using 1
    · rfl
    · ring
  convert ((((ho.add_const k).add ((df _ hu).comp x u)).add
    (((df _ hc).comp x c).const_mul 2)).add ((df _ hd).comp x d)).const_mul 3 using 1
  · rfl
  · ring

private lemma stationary {f g : ℝ → ℝ} {a b : ℝ} (df : ∀ t < 1, HasDerivAt f (g t) t)
    (ha : a < 1) (hb : -b < 1) (ha' : 0 < 1-a^2) (hb' : 0 < 1-b^2)
    (hu : ringU a < 1) (hv : ringU b < 1) (hc : ringC a b < 1) (hd : ringD a b < 1)
    (stat : ringStationary f a b) :
    g a+3*a*g (ringU a) - (2*b+a*rad450 b/rad450 a)*g (ringC a b) - (b-a*rad450 b/rad450 a)*g (ringD a b) = 0 ∧
    -g (-b)+3*b*g (ringU b) - (2*a+b*rad450 a/rad450 b)*g (ringC a b) - (a-b*rad450 a/rad450 b)*g (ringD a b) = 0 := by
  constructor
  · have E : (fun t => ringEnergy f t (-b)) =
        fun t => 3*(f t+(f (-b)+f (ringU b))+f (ringU t)+2*f (ringC t b)+f (ringD t b)) := by
      funext t
      unfold ringEnergy ringC ringD ringU rad450
      simp only [neg_sq,mul_neg,neg_mul]
      ring
    have e := stat.1
    rw [E] at e
    linarith [(partialRing df ha' hu hc hd (df _ ha) (f (-b)+f (ringU b))).unique e]
  · have E : (fun t => ringEnergy f a (-t)) =
        fun t => 3*(f (-t)+(f a+f (ringU a))+f (ringU t)+2*f (ringC t a)+f (ringD t a)) := by
      funext t
      unfold ringEnergy ringC ringD ringU rad450
      simp only [neg_sq,mul_neg,neg_mul,mul_comm t a,
        mul_comm (Real.sqrt (1-t^2)) (Real.sqrt (1-a^2))]
      ring
    have e := stat.2
    rw [E] at e
    have d : HasDerivAt (fun t => f (-t)) (-g (-b)) b := by
      convert (df _ hb).comp b (hasDerivAt_id' b).neg using 1
      · rfl
      · simp
    have ec : ringC b a = ringC a b := by unfold ringC;ring
    have ed : ringD b a = ringD a b := by unfold ringD;ring
    have t := (partialRing (y := a) df hb' hv (ec.symm ▸ hc) (ed.symm ▸ hd) d
      (f a+f (ringU a))).unique e
    rw [ec,ed] at t
    linarith


private lemma chord {g : ℝ → ℝ} (gm : MonotoneOn g (Set.Iio 1))
    (gc : ConvexOn ℝ (Set.Iio 1) g) {x y u p q : ℝ} (hx : x < 1) (hy : y < 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (sum : p+q = 1) (le : u ≤ p*x+q*y) :
    g u ≤ p*g x+q*g y := by
  have h : p*x+q*y < 1 := (convex_Iio (𝕜 := ℝ) (1:ℝ)) hx hy hp hq sum
  have e := gc.2 (show x ∈ Set.Iio (1:ℝ) from hx) (show y ∈ Set.Iio (1:ℝ) from hy)
    hp hq sum
  exact (gm (le.trans_lt h) h le).trans e

private lemma first {a b r s : ℝ} {g : ℝ → ℝ}
    (a0 : 0.21 ≤ a) (a1 : a < 0.211) (b0 : 0.58 ≤ b) (b1 : b ≤ 0.69)
    (r0 : 0.97 < r) (r1 : r < 0.98) (s0 : 0.72 < s) (s1 : s < 0.82)
    (gm : MonotoneOn g (Set.Iio 1)) (gc : ConvexOn ℝ (Set.Iio 1) g)
    (gp : ∀ x < 1, 0 < g x) (c d : ℝ) (ec : c = -a*b+r*s/2) (ed : d = -a*b-r*s)
    (hc : c < 1) (hd : d < 1) (ac : a ≤ c) :
    g a+3*a*g (ringU a) - (2*b+a*s/r)*g c - (b-a*s/r)*g d < 0 := by
  have pr : 0 < r := by linarith
  have p : 0.15 < a*s/r := (lt_div_iff₀ pr).mpr (by nlinarith)
  have q : a*s/r < 0.18 := (div_lt_iff₀ pr).mpr (by nlinarith)
  have hu : ringU a ≤ 0.45*c+0.55*d := by
    unfold ringU
    nlinarith [show a*b < 0.146 by nlinarith,show r*s < 0.804 by nlinarith]
  have gu := chord gm gc hc hd (by norm_num) (by norm_num) (by norm_num) hu
  have ga := gm (ac.trans_lt hc) hc ac
  have t := mul_le_mul_of_nonneg_left gu (show 0 ≤ 3*a by linarith)
  have i := mul_lt_mul_of_pos_right
    (show 1+3*a*0.45 < 2*b+a*s/r by linarith) (gp c hc)
  have j := mul_lt_mul_of_pos_right
    (show 3*a*0.55 < b-a*s/r by linarith) (gp d hd)
  linarith only [ga,t,i,j]

private lemma second {a b r s : ℝ} {g : ℝ → ℝ}
    (a0 : 0.21 ≤ a) (a1 : a < 0.211) (b0 : 0.68 < b) (b1 : b ≤ 0.69)
    (r0 : 0.97 < r) (r1 : r < 0.98) (s0 : 0.72 < s) (s1 : s < 0.82)
    (gm : MonotoneOn g (Set.Iio 1)) (gc : ConvexOn ℝ (Set.Iio 1) g)
    (gp : ∀ x < 1, 0 < g x) (c d : ℝ) (ed : d = -a*b-r*s)
    (hv : ringU b < 1) (hd : d < 1) (cv : c ≤ ringU b) (s2 : s^2 = 1-b^2) :
    0 < -g (-b)+3*b*g (ringU b) - (2*a+b*r/s)*g c - (a-b*r/s)*g d := by
  have ps : 0 < s := by linarith
  have su : s < 0.74 := by nlinarith
  have p : 0.88 < b*r/s := (lt_div_iff₀ ps).mpr (by nlinarith)
  have q : b*r/s < 0.95 := (div_lt_iff₀ ps).mpr (by nlinarith)
  have hu : -b ≤ 0.4*ringU b+0.6*d := by
    unfold ringU
    nlinarith [show a*b < 0.146 by nlinarith,show r*s < 0.804 by nlinarith]
  have gu := chord gm gc hv hd (by norm_num) (by norm_num) (by norm_num) hu
  have ga : g c ≤ g (ringU b) := gm (cv.trans_lt hv) hv cv
  have t := mul_le_mul_of_nonneg_left ga (show 0 ≤ 2*a+b*r/s by linarith)
  have i := mul_lt_mul_of_pos_right
    (show 0.4+2*a+b*r/s < 3*b by linarith) (gp _ hv)
  have j := mul_lt_mul_of_pos_right
    (show 0.6 < b*r/s-a by linarith) (gp d hd)
  linarith only [gu,t,i,j]

end M450Proof

open M450Proof

theorem verifiedM450 (hM202 : M202) (hM201 : M201) : M450 := by
  refine ⟨roots,?_⟩
  intro f a b x hf box stat root
  by_contra! bad
  obtain ⟨g,df,gp,gm,gc⟩ := forces hM201 hM202 hf
  obtain ⟨⟨a0,_⟩,b0,b1⟩ := box
  have a1 : a < 0.211 := by linarith [root.2.1]
  have ha : 0 < 1-a^2 := by nlinarith
  have hb : 0 < 1-b^2 := by nlinarith
  have r2 : rad450 a ^ 2 = 1-a^2 := Real.sq_sqrt ha.le
  have s2 : rad450 b ^ 2 = 1-b^2 := Real.sq_sqrt hb.le
  have r0 : 0.97 < rad450 a := by nlinarith [show 0 ≤ rad450 a from Real.sqrt_nonneg _]
  have r1 : rad450 a < 0.98 := by nlinarith
  have s0 : 0.72 < rad450 b := by nlinarith [show 0 ≤ rad450 b from Real.sqrt_nonneg _]
  have s1 : rad450 b < 0.82 := by nlinarith
  have hu : ringU a < 1 := by unfold ringU;nlinarith
  have hv : ringU b < 1 := by unfold ringU;nlinarith
  have hc : ringC a b < 1 := by unfold ringC;nlinarith
  have hd : ringD a b < 1 := by unfold ringD;nlinarith
  obtain ⟨ea,eb⟩ := stationary df (by linarith : a < 1) (by linarith : -b < 1)
    ha hb hu hv hc hd stat
  rcases le_or_gt a (ringC a b) with e | e
  · exact (M450Proof.first a0 a1 b0 b1 r0 r1 s0 s1 gm gc gp (ringC a b) (ringD a b) rfl rfl
      hc hd e).ne ea
  · obtain ⟨b',av⟩ := upper root bad a0 b0 r2 s2 (by nlinarith) e
    exact (M450Proof.second a0 a1 b' b1 r0 r1 s0 s1 gm gc gp (ringC a b) (ringD a b) rfl
      hv hd (e.trans av).le s2).ne' eb

end Sphere.Proofs
