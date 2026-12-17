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

namespace Sphere.Proofs
open Sphere.Tasks
open Filter Topology

namespace M446Proof

noncomputable def rho := Real.sqrt 2 / 2

private lemma rho_bounds : 7/10 < rho ∧ rho < 3/4 ∧ 2*rho^2 = 1 := by
  have h : 2*rho^2 = 1 := by
    unfold rho
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h0 : 0 < rho := by unfold rho; positivity
  exact ⟨by nlinarith, by nlinarith, h⟩

private lemma inv : 1 / Real.sqrt 2 = rho := by
  rw [div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)]
  unfold rho
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- A quadratic vanishing correction has positive extrapolation error
    to the right of its three interpolation nodes. -/
private lemma extrapolate {g : ℝ → ℝ} (hg : ∀ x < 1, DifferentiableAt ℝ g x)
    (hconv : StrictConvexOn ℝ (Set.Iio 1) (deriv g))
    (u v w : ℝ) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 1)
    (ha : g a = u*a^2 + v*a + w)
    (hb : g b = u*b^2 + v*b + w)
    (hc : g c = u*c^2 + v*c + w) :
    u*d^2 + v*d + w < g d := by
  let F := fun x => g x - (u*x^2 + v*x + w)
  have diff (x : ℝ) (hx : x < 1) :
      HasDerivAt F (deriv g x - (2*u*x + v)) x := by
    have id := hasDerivAt_id' x
    unfold F
    convert (hg x hx).hasDerivAt.sub
      ((((id.fun_pow 2).const_mul u).add (id.const_mul v)).add_const w) using 1
    norm_num
    ring
  have cont {s t : ℝ} (ht : t < 1) : ContinuousOn F (Set.Icc s t) :=
    fun x hx => (diff x (lt_of_le_of_lt hx.2 ht)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, ex⟩ := exists_deriv_eq_zero hab (cont (by linarith)) (by simp [F, ha, hb])
  obtain ⟨y, hy, ey⟩ := exists_deriv_eq_zero hbc (cont (by linarith)) (by simp [F, hb, hc])
  obtain ⟨z, hz, ez⟩ := exists_deriv_eq_slope F hcd (cont hd)
    (fun t ht => (diff t (ht.2.trans hd)).differentiableAt.differentiableWithinAt)
  have xy := hx.2.trans hy.1
  have yz := hy.2.trans hz.1
  have z1 := hz.2.trans hd
  have y1 := yz.trans z1
  have x1 := xy.trans y1
  rw [(diff x x1).deriv, sub_eq_zero] at ex
  rw [(diff y y1).deriv, sub_eq_zero] at ey
  rw [(diff z z1).deriv] at ez
  have h := hconv.secant_strict_mono (a := x) (x := y) (y := z) x1 y1 z1
    xy.ne' (xy.trans yz).ne' yz
  rw [ex, ey, show (2*u*y+v-(2*u*x+v))/(y-x) = 2*u from
    (div_eq_iff (sub_ne_zero.mpr xy.ne')).mpr (by ring)] at h
  have hpos : 0 < (F d - F c) / (d - c) := by
    rw [← ez]
    linarith [(lt_div_iff₀ (sub_pos.mpr (xy.trans yz))).mp h]
  have hsub := (lt_div_iff₀ (sub_pos.mpr hcd)).mp hpos
  simpa [F, hc, sub_pos] using hsub

noncomputable def slope (g : ℝ → ℝ) (q : ℝ) : ℝ :=
  g q + g (2*q-1) - (1+rho)*g (-q+(1-q)*rho) - (1-rho)*g (-q-(1-q)*rho)

private lemma upper {g : ℝ → ℝ} (hg : ∀ x < 1, DifferentiableAt ℝ g x)
    (hconv : StrictConvexOn ℝ (Set.Iio 1) (deriv g)) :
    0 < slope g (1/3) := by
  obtain ⟨hr, hr', eq⟩ := rho_bounds
  let a : ℝ := -1/3-(1-1/3)*rho
  let b : ℝ := -1/3
  let c : ℝ := -1/3+(1-1/3)*rho
  let U := (g c + g a - 2*g b) / 4
  let V := rho*(g c - g a) / 2
  let u := 9*U
  let v := 6*U+3*V
  let w := U+V+g b
  have rep (x : ℝ) : u*x^2 + v*x + w = U*(3*x+1)^2 + V*(3*x+1) + g b := by
    unfold u v w
    ring
  have h := extrapolate hg hconv u v w (a := a) (b := b) (c := c) (d := 1/3)
    (by unfold a b; linarith) (by unfold b c; linarith)
    (by unfold c; linarith) (by norm_num)
    (by
      rw [rep, show 3*a+1 = -2*rho by unfold a; ring]
      unfold U V
      linear_combination (g b - g a) * eq)
    (by rw [rep, show 3*b+1 = 0 by unfold b; ring]; ring)
    (by
      rw [rep, show 3*c+1 = 2*rho by unfold c; ring]
      unfold U V
      linear_combination (g b - g c) * eq)
  rw [rep] at h
  unfold U V at h
  unfold slope
  rw [show 2*(1/3:ℝ)-1 = b by unfold b; ring,
    show -(1/3:ℝ)+(1-1/3)*rho = c by unfold c; ring,
    show -(1/3:ℝ)-(1-1/3)*rho = a by unfold a; ring]
  linarith

private lemma left : 0 < sqMin ∧ sqMin < 1/3 ∧ (1-sqMin)*rho = 2*sqMin := by
  obtain ⟨hr, hr', eq⟩ := rho_bounds
  have p : 0 < sqMin := by unfold sqMin; positivity
  have h : sqMin * (1+4*rho) = 1 := by
    rw [show 1+4*rho = 1+2*Real.sqrt 2 by unfold rho; ring]
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨p, by nlinarith, ?_⟩
  linear_combination -rho * h + 2*sqMin * eq

private lemma lower {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Iio 1))
    (hc : ConvexOn ℝ (Set.Iio 1) g) : slope g sqMin < 0 := by
  obtain ⟨hr, hr', eq⟩ := rho_bounds
  obtain ⟨hp, hq, e⟩ := left
  have h : g (2*sqMin-1) < g (rho*sqMin+(1-rho)*(-3*sqMin)) := by
    apply hg
    · change 2*sqMin-1 < 1
      linarith
    · change rho*sqMin + (1-rho)*(-3*sqMin) < (1:ℝ)
      nlinarith
    · nlinarith
  have k := hc.2 (show sqMin ∈ Set.Iio (1:ℝ) from show sqMin < 1 by linarith)
    (show -3*sqMin ∈ Set.Iio (1:ℝ) from show -3*sqMin < 1 by linarith)
    (show 0 ≤ rho by linarith) (show 0 ≤ 1-rho by linarith) (by ring)
  simp only [smul_eq_mul] at k
  unfold slope
  rw [e, show -sqMin+2*sqMin = sqMin by ring, show -sqMin-2*sqMin = -3*sqMin by ring]
  linarith

private lemma args {q : ℝ} (hq : q ∈ Set.Ico (0:ℝ) 1) :
    2*q-1 < 1 ∧ -q+(1-q)*rho < 1 ∧ -q-(1-q)*rho < 1 := by
  obtain ⟨a,b,_⟩ := rho_bounds
  obtain ⟨hq, hq'⟩ := hq
  exact ⟨by linarith, by nlinarith, by nlinarith⟩

private lemma increasing {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Iio 1)) :
    StrictMonoOn (slope g) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  obtain ⟨a,b,_⟩ := rho_bounds
  obtain ⟨x₁,x₂,x₃⟩ := args hx
  obtain ⟨y₁,y₂,y₃⟩ := args hy
  unfold slope
  apply sub_lt_sub
  · apply sub_lt_sub
    · exact add_lt_add (hg hx.2 hy.2 hxy) (hg x₁ y₁ (show 2*x-1 < 2*y-1 by linarith))
    · exact mul_lt_mul_of_pos_left (hg y₂ x₂ (show -y+(1-y)*rho < -x+(1-x)*rho by nlinarith)) (by linarith)
  · exact mul_lt_mul_of_pos_left (hg y₃ x₃ (show -y-(1-y)*rho < -x-(1-x)*rho by nlinarith)) (by linarith)

private lemma dsquare (f g : ℝ → ℝ) (hf : ∀ x < 1, HasDerivAt f (g x) x)
    (q : ℝ) (hq : q ∈ Set.Ico (0:ℝ) 1) :
    HasDerivAt (squareEnergy f) (8*slope g q) q := by
  obtain ⟨hB,hC,hD⟩ := args hq
  have id := hasDerivAt_id' q
  have h := ((id.const_mul 2).sub_const 1)
  have k := (id.const_sub 1).mul_const rho
  have b := (hf _ hB).comp q h
  have c := (hf _ hC).comp q (id.neg.add k)
  have d := (hf _ hD).comp q (id.neg.sub k)
  have E : squareEnergy f = fun u => 8*f u + 4*f (2*u-1) +
      8*f (-u+(1-u)*rho) + 8*f (-u-(1-u)*rho) := by
    funext u
    unfold squareEnergy
    rw [← inv, show (1-u)*(1/Real.sqrt 2) = (1-u)/Real.sqrt 2 by ring]
  rw [E]
  convert ((((hf _ hq.2).const_mul 8).add (b.const_mul 4)).add
    (c.const_mul 8)).add (d.const_mul 8) using 1
  · rfl
  · unfold slope
    ring

end M446Proof

theorem verifiedM446 (hM405 : M405) (hM406 : M406) (hM201 : M201) (hM202 : M202) : M446 := by
  intro f hf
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
  have ddg (x : ℝ) (hx : x < 1) : DifferentiableAt ℝ (deriv g) x := by
    simpa only [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero] using
      (hM202 μ hp 2 x hx).1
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
  have c2 : StrictConvexOn ℝ (Set.Iio 1) (deriv g) := by
    refine strictConvexOn_of_deriv2_pos (convex_Iio _)
      (fun x hx => (ddg x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have h := (hM202 μ hp 4 x (interior_subset hx)).2.2
    rw [show 4 = ((1+1)+1)+1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  obtain ⟨hp0, hq, _⟩ := M446Proof.left
  have neg := M446Proof.lower hg c1.convexOn
  have pos := M446Proof.upper dg c2
  have cont : ContinuousOn (M446Proof.slope g) (Set.Icc sqMin (1/3)) := by
    intro x hx
    have hx' : x ∈ Set.Ico (0:ℝ) 1 := ⟨hp0.le.trans hx.1, hx.2.trans_lt (by norm_num)⟩
    obtain ⟨a,b,c⟩ := M446Proof.args hx'
    apply ContinuousAt.continuousWithinAt
    unfold M446Proof.slope
    apply ContinuousAt.sub
    · apply ContinuousAt.sub
      · exact (dg _ hx'.2).continuousAt.add
          ((dg _ a).continuousAt.comp (f := fun y : ℝ => 2*y-1) (by fun_prop))
      · exact continuousAt_const.mul
          ((dg _ b).continuousAt.comp (f := fun y : ℝ => -y+(1-y)*M446Proof.rho) (by fun_prop))
    · exact continuousAt_const.mul
        ((dg _ c).continuousAt.comp (f := fun y : ℝ => -y-(1-y)*M446Proof.rho) (by fun_prop))
  obtain ⟨h, hh, root⟩ := intermediate_value_Icc hq.le cont ⟨neg.le, pos.le⟩
  have ha := hh.1.lt_of_ne (by intro eq; rw [← eq] at root; exact neg.ne root)
  have hb := hh.2.lt_of_ne (by intro eq; rw [eq] at root; exact pos.ne' root)
  have hmem : h ∈ Set.Ico (0:ℝ) 1 := ⟨(hp0.trans ha).le, hb.trans (by norm_num)⟩
  refine ⟨h, ha, hb, ?_, ?_⟩
  · simpa only [root, mul_zero] using M446Proof.dsquare f g df h hmem
  have mvt {a b : ℝ} (aa : 0 ≤ a) (bb : b < 1) (ab : a < b) :
      ∃ t ∈ Set.Ioo a b, 8 * M446Proof.slope g t =
        (squareEnergy f b - squareEnergy f a)/(b-a) := by
    apply exists_hasDerivAt_eq_slope _ (fun t => 8 * M446Proof.slope g t) ab
    · exact fun t ht => (M446Proof.dsquare f g df t
        ⟨aa.trans ht.1, ht.2.trans_lt bb⟩).continuousAt.continuousWithinAt
    · exact fun t ht => M446Proof.dsquare f g df t
        ⟨aa.trans ht.1.le, ht.2.trans bb⟩
  intro u hu hu' ne
  rcases lt_or_gt_of_ne ne with e' | e'
  · obtain ⟨t, ht, E⟩ := mvt hu hmem.2 e'
    have H := M446Proof.increasing hg ⟨hu.trans ht.1.le, ht.2.trans hmem.2⟩ hmem ht.2
    have hh' : (squareEnergy f h - squareEnergy f u)/(h-u) < 0 := by linarith
    linarith [(div_lt_iff₀ (sub_pos.mpr e')).mp hh']
  · obtain ⟨t, ht, E⟩ := mvt hmem.1 hu' e'
    have H := M446Proof.increasing hg hmem ⟨hmem.1.trans ht.1.le, ht.2.trans hu'⟩ ht.1
    have hh' : 0 < (squareEnergy f u - squareEnergy f h)/(u-h) := by linarith
    linarith [(lt_div_iff₀ (sub_pos.mpr e')).mp hh']

end Sphere.Proofs
