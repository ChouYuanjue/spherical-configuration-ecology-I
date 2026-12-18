import SphereWork.M624.Coordinates
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A lower Taylor polynomial valid at every displacement

The cubic Taylor polynomial of the exponential is a global lower bound.
At a bipyramid edge all coefficients of this polynomial for the perturbation
tend to zero, even on the five edges at the largest inner product.
For the inverse kernel we retain the exact fourth-order remainder.
-/

namespace Sphere.Proofs.M624
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology
noncomputable section

def perturb (L c : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  balancePent L c * Real.exp (2*u) * 2^k + c * steepPent L u * L^k

def cubic (L c u : ℝ) : ℝ := invOne u ^ 4 + perturb L c 3 u / 6

theorem tuned_eq (L c u : ℝ) : tunedPent L c 0 u = invOne u + perturb L c 0 u := by
  simp [tunedPent,perturb,add_assoc]

private theorem perturb_deriv (L c t : ℝ) (k : ℕ) :
    HasDerivAt (perturb L c k) (perturb L c (k+1) t) t := by
  have h := ((((hasDerivAt_id' t).const_mul 2).exp.const_mul (balancePent L c)).mul_const
    (2^k)).add (((((hasDerivAt_id' t).sub_const pentCos).const_mul L).exp.div_const
    (L^5)).const_mul c |>.mul_const (L^k))
  convert h using 1
  · rfl
  · unfold perturb steepPent
    rw [pow_succ,pow_succ L k]
    ring

theorem tuned_first (L c : ℝ) {u : ℝ} (hu : u < 1) :
    deriv (tunedPent L c 0) u = deriv invOne u + perturb L c 1 u := by
  rw [show tunedPent L c 0 = fun t => invOne t + perturb L c 0 t from funext (tuned_eq L c),
    deriv_invOne hu.ne]
  exact ((invOne_hasDerivAt hu.ne).add (perturb_deriv L c u 0)).deriv

theorem tuned_second (L c : ℝ) {u : ℝ} (hu : u < 1) :
    iteratedDeriv 2 (tunedPent L c 0) u = iteratedDeriv 2 invOne u + perturb L c 2 u := by
  have he : deriv (tunedPent L c 0) =ᶠ[𝓝 u] fun t => deriv invOne t + perturb L c 1 t := by
    filter_upwards [isOpen_Iio.mem_nhds hu] with t ht using tuned_first L c ht
  have hd : DifferentiableAt ℝ (deriv invOne) u := by
    have hh : deriv invOne =ᶠ[𝓝 u] fun t => 1 / (1-t)^2 := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with t ht using deriv_invOne (ne_of_lt ht)
    have hn : 1-u ≠ 0 := sub_ne_zero.mpr hu.ne'
    exact (show DifferentiableAt ℝ (fun t : ℝ => 1 / (1-t)^2) u by fun_prop (disch := exact pow_ne_zero 2 hn)).congr_of_eventuallyEq hh
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one,iteratedDeriv_succ (n := 1),iteratedDeriv_one,he.deriv_eq]
  exact (hd.hasDerivAt.add (perturb_deriv L c u 1)).deriv

private theorem exp_lower (x : ℝ) :
    1 + x + x^2/2 + x^3/6 ≤ Real.exp x := by
  let g (t : ℝ) := Real.exp t - 1 - t - t^2/2
  let f (t : ℝ) := g t - t^3/6
  have hg (t) : HasDerivAt g (Real.exp t - 1 - t) t := by
    convert (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)).sub
      (((hasDerivAt_id' t).pow 2).div_const 2) using 1
    norm_num
  have hf (t) : HasDerivAt f (g t) t := by
    convert (hg t).sub (((hasDerivAt_id' t).pow 3).div_const 6) using 1
    simp [g]
    ring
  have hm : Monotone g := monotone_of_deriv_nonneg (fun t => (hg t).differentiableAt)
    (fun t => by rw [(hg t).deriv]; linarith [Real.add_one_le_exp t])
  have hdf : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have h0 : g 0 = 0 := by simp [g]
  have hfx : f 0 ≤ f x := by
    rcases le_total x 0 with h|h
    · have hanti : AntitoneOn f (Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic _) hdf.continuous.continuousOn
          hdf.differentiableOn fun t ht => by
            rw [(hf t).deriv,← h0]
            exact hm (interior_subset ht)
      exact hanti h (Set.self_mem_Iic) h
    · have hmono : MonotoneOn f (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici _) hdf.continuous.continuousOn
          hdf.differentiableOn fun t ht => by
            rw [(hf t).deriv,← h0]
            exact hm (interior_subset ht)
      exact hmono (Set.self_mem_Ici) h h
  simp only [f,g,Real.exp_zero] at hfx
  linarith

private theorem exp_increment {a : ℝ} (ha : 0 ≤ a) (q δ : ℝ) :
    a * (q*δ + q^2*δ^2/2 + q^3*δ^3/6) ≤ a * Real.exp (q*δ) - a := by
  have h := mul_le_mul_of_nonneg_left (exp_lower (q*δ)) ha
  linarith

private theorem reciprocal_increment {u v : ℝ} (hu : u < 1) (hv : v < 1) :
    invOne v - invOne u =
      deriv invOne u * (v-u) + iteratedDeriv 2 invOne u * (v-u)^2/2 +
      invOne u^4 * (v-u)^3 + invOne u^4 * invOne v * (v-u)^4 := by
  rw [deriv_invOne hu.ne,deriv2_invOne hu]
  have h1 := sub_pos.mpr hu
  have h2 := sub_pos.mpr hv
  unfold invOne
  field_simp
  ring

theorem kernel_bound {L c u v : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hb : 0 < balancePent L c) (hu : u < 1) (hv : v < 1) :
    deriv (tunedPent L c 0) u * (v-u) +
      iteratedDeriv 2 (tunedPent L c 0) u * (v-u)^2/2 +
      cubic L c u * (v-u)^3 + invOne u^4 * invOne v * (v-u)^4 ≤
    tunedPent L c 0 v - tunedPent L c 0 u := by
  have h₁ := exp_increment (a := balancePent L c * Real.exp (2*u)) (by positivity) 2 (v-u)
  have h₂ := exp_increment (a := c * steepPent L u) (by unfold steepPent; positivity) L (v-u)
  have he : Real.exp (2*v) = Real.exp (2*u) * Real.exp (2*(v-u)) := by
    rw [← Real.exp_add]; ring_nf
  have hs : steepPent L v = steepPent L u * Real.exp (L*(v-u)) := by
    unfold steepPent
    rw [div_mul_eq_mul_div,← Real.exp_add]
    ring_nf
  rw [tuned_first L c hu,tuned_second L c hu,tuned_eq,tuned_eq]
  unfold cubic perturb
  rw [he,hs]
  linarith only [h₁,h₂,reciprocal_increment hu hv]

theorem perturb_nonneg {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hb : 0 < balancePent L c) (k : ℕ) (u : ℝ) : 0 ≤ perturb L c k u := by
  unfold perturb steepPent
  positivity

theorem perturb_limit (hM : M621) {a b : ℝ} (ha : 0 < a)
    {L c : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hc : ∀ n, c n ∈ Icc a b)
    {u : ℝ} (hu : u ≤ pentCos) {k : ℕ} (hk : k ≤ 3) :
    Tendsto (fun n => perturb (L n) (c n) k u) atTop (𝓝 0) := by
  obtain ⟨L₀,C,_,hC,h⟩ := hM
  have hlarge := hL.eventually (eventually_gt_atTop (max L₀ 1))
  apply squeeze_zero' _ _ (tendsto_const_nhds (x := C*b*Real.exp (2*u)*2^k+b) |>.div_atTop hL)
  · filter_upwards [hlarge] with n hn
    have hL' : 1 < L n := lt_of_le_of_lt (le_max_right _ _) hn
    have hc' := ha.trans_le (hc n).1
    exact perturb_nonneg (zero_lt_one.trans hL') hc'
      ((h _ (lt_of_le_of_lt (le_max_left _ _) hn)).2 _ hc').1 _ _
  · filter_upwards [hlarge] with n hn
    have hL' : 1 < L n := lt_of_le_of_lt (le_max_right _ _) hn
    have hL0 := zero_lt_one.trans hL'
    have hc' := ha.trans_le (hc n).1
    have hb' := (hc n).2
    have hb := hc'.trans_le hb'
    have hbal := ((h _ (lt_of_le_of_lt (le_max_left _ _) hn)).2 _ hc').2.1
    have hbl : balancePent (L n) (c n) ≤ C*b/L n := by
      refine hbal.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hb' hC.le)
        hL0 ?_)
      exact le_self_pow₀ hL'.le (by decide : 4 ≠ 0)
    have hst : steepPent (L n) u * L n ^ k ≤ 1 / L n := by
      have he : Real.exp (L n*(u-pentCos)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hL0.le (sub_nonpos.mpr hu))
      have hp : Real.exp (L n*(u-pentCos)) * L n^k ≤ L n^4 :=
        (mul_le_of_le_one_left (by positivity) he).trans
          (pow_le_pow_right₀ hL'.le (by omega))
      unfold steepPent
      field_simp
      exact hp
    unfold perturb
    calc
      _ ≤ C*b/L n * Real.exp (2*u)*2^k + b*(1/L n) := by
        apply add_le_add
        · gcongr
        · rw [mul_assoc]
          exact mul_le_mul hb' hst (by unfold steepPent; positivity) hb.le
      _ = _ := by ring

end
end Sphere.Proofs.M624
