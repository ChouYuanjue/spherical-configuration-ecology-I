import SphereTasks.Part2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Sphere.Proofs
open Sphere.Tasks
open Filter Topology
open scoped BigOperators

namespace M220Proof

noncomputable section

abbrev Data := ℕ → ℝ → ℝ

/-- Antiderivatives of x^j f⁽⁴⁾(x)/6.  Thus a two-point quadrature
    can be recovered from endpoint jets only. -/
def P (F : Data) (x : ℝ) : ℕ → ℝ
  | 0 => F 3 x / 6
  | 1 => (x*F 3 x - F 2 x) / 6
  | 2 => (x^2*F 3 x - 2*x*F 2 x + 2*F 1 x) / 6
  | _ => (x^3*F 3 x - 3*x^2*F 2 x + 6*x*F 1 x - 6*F 0 x) / 6

def J (F : Data) (x t : ℝ) : ℕ → ℝ
  | 1 => (F 2 x + (t-x)*F 3 x)/6
  | 2 => (F 1 x + (t-x)*F 2 x + (t-x)^2*F 3 x/2)/3
  | _ => F 0 x + (t-x)*F 1 x + (t-x)^2*F 2 x/2 + (t-x)^3*F 3 x/6

variable {F : Data}

private lemma anti (df : ∀ i x, x < 1 → HasDerivAt (F i) (F (i+1) x) x)
    (x : ℝ) (hx : x < 1) (i : ℕ) (hi : i ≤ 3) :
    HasDerivAt (fun y => P F y i) (x^i * (F 4 x / 6)) x := by
  have d0 := df 0 x hx
  have d1 := df 1 x hx
  have d2 := df 2 x hx
  have d3 := df 3 x hx
  have id := hasDerivAt_id' x
  interval_cases i
  · simpa only [P, pow_zero, one_mul] using d3.div_const 6
  · convert ((id.mul d3).sub d2).div_const 6 using 1
    · rfl
    · norm_num
      ring
  · convert ((((id.fun_pow 2).mul d3).sub ((id.const_mul 2).mul d2)).add
      (d1.const_mul 2)).div_const 6 using 1
    · rfl
    · norm_num
      ring
  · convert (((((id.fun_pow 3).mul d3).sub (((id.fun_pow 2).const_mul 3).mul d2)).add
      ((id.const_mul 6).mul d1)).sub (d0.const_mul 6)).div_const 6 using 1
    · rfl
    · norm_num
      ring

private lemma cone (df : ∀ i x, x < 1 → HasDerivAt (F i) (F (i+1) x) x)
    (pos : ∀ x < 1, 0 < F 4 x) {l r : ℝ} (hlr : l < r) (hr : r < 1) :
    momentCone l r (fun i => P F r i - P F l i) := by
  intro a b
  let A (x : ℝ) := a^2 * P F x 0 + 2*a*b * P F x 1 + b^2 * P F x 2
  let B (x : ℝ) := a^2 * P F x 1 + 2*a*b * P F x 2 + b^2 * P F x 3
  let W (x : ℝ) := (a+b*x)^2 * (F 4 x / 6)
  have cmp (u : ℝ) : ∃ x ∈ Set.Ioo l r, (x-u)*W x =
      (B r-u*A r-(B l-u*A l))/(r-l) := by
    have d (x : ℝ) (hx : x < 1) :
        HasDerivAt (fun y => B y-u*A y) ((x-u)*W x) x := by
      have a0 := anti df x hx 0 (by decide)
      have a1 := anti df x hx 1 (by decide)
      have a2 := anti df x hx 2 (by decide)
      have a3 := anti df x hx 3 (by decide)
      have dA := ((a0.const_mul (a^2)).add (a1.const_mul (2*a*b))).add (a2.const_mul (b^2))
      have dB := ((a1.const_mul (a^2)).add (a2.const_mul (2*a*b))).add (a3.const_mul (b^2))
      convert dB.sub (dA.const_mul u) using 1
      unfold W
      ring
    exact exists_hasDerivAt_eq_slope (fun x => B x-u*A x) (fun x => (x-u)*W x) hlr
      (fun x hx => (d x (hx.2.trans_lt hr)).continuousAt.continuousWithinAt)
      (fun x hx => d x (hx.2.trans hr))
  have nn (x : ℝ) (hx : x ∈ Set.Ioo l r) : 0 ≤ W x :=
    mul_nonneg (sq_nonneg _) (div_nonneg (pos x (hx.2.trans hr)).le (by norm_num))
  constructor
  · obtain ⟨x,hx,h⟩ := cmp l
    have k := (le_div_iff₀ (sub_pos.mpr hlr)).mp
      (le_trans (mul_nonneg (sub_nonneg.mpr hx.1.le) (nn x hx)) h.le)
    unfold A B at k
    linarith
  · obtain ⟨x,hx,h⟩ := cmp r
    have k := (div_le_iff₀ (sub_pos.mpr hlr)).mp
      (le_trans h.ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le) (nn x hx)))
    unfold A B at k
    linarith

private lemma interval (hm : M219)
    (df : ∀ i x, x < 1 → HasDerivAt (F i) (F (i+1) x) x)
    (pos : ∀ x < 1, 0 < F 4 x) {l r : ℝ} (hlr : l ≤ r) (hr : r < 1) :
    ∃ (x y a b : ℝ), x ∈ Set.Icc l r ∧ y ∈ Set.Icc l r ∧ 0 ≤ a ∧ 0 ≤ b ∧
      ∀ t : ℝ, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        J F r t j - J F l t j = a*(t-x)^j + b*(t-y)^j := by
  rcases hlr.eq_or_lt with e | h
  · subst r
    exact ⟨l,l,0,0,⟨le_rfl, le_rfl⟩,⟨le_rfl, le_rfl⟩,le_rfl,le_rfl, by simp⟩
  obtain ⟨x,y,a,b,hx,hy,ha,hb,hq⟩ :=
    (hm l r _ h).mp (cone df pos h hr)
  refine ⟨x,y,a,b,hx,hy,ha,hb,?_⟩
  intro t j hj hj'
  have h0 := hq 0 (by decide)
  have h1 := hq 1 (by decide)
  have h2 := hq 2 (by decide)
  have h3 := hq 3 (by decide)
  simp only [P, pow_zero, pow_one] at h0 h1 h2 h3
  interval_cases j <;> simp only [J]
  · linear_combination t*h0 - h1
  · linear_combination t^2*h0 - 2*t*h1 + h2
  · linear_combination t^3*h0 - 3*t^2*h1 + 3*t*h2 - h3

def S {k : ℕ} (w z : Fin k → ℝ) (t : ℝ) (j : ℕ) :=
  ∑ i, w i * (max 0 (t-z i))^j

def fits {k : ℕ} (F : Data) (w z : Fin k → ℝ) (x t : ℝ) :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 3 → J F (-1) t j + S w z t j = J F x t j

private lemma fitSet (hm : M219)
    (df : ∀ i x, x < 1 → HasDerivAt (F i) (F (i+1) x) x)
    (pos : ∀ x < 1, 0 < F 4 x) (T : Finset ℝ)
    (ht : ∀ t ∈ T, t ∈ Set.Ico (-1:ℝ) 1) :
    ∃ (k : ℕ) (w z : Fin k → ℝ) (l : ℝ), k ≤ 2*T.card ∧
      (∀ i, 0 ≤ w i ∧ z i ∈ Set.Ico (-1:ℝ) 1) ∧ l ∈ insert (-1) T ∧
      (∀ t ∈ T, t ≤ l ∧ fits F w z t t) ∧ ∀ t ≥ l, fits F w z l t := by
  induction T using Finset.induction_on_max with
  | empty =>
    exact ⟨0,0,0,-1,by simp,fun i => Fin.elim0 i,by simp,by simp,by simp [fits,S]⟩
  | insert r T lt ih =>
    have hr := ht r (Finset.mem_insert_self _ _)
    obtain ⟨k,w,z,l,hk,hw,hl,atT,tail⟩ := ih (fun t h => ht t (Finset.mem_insert_of_mem h))
    have hl' : -1 ≤ l ∧ l ≤ r := by
      rcases Finset.mem_insert.mp hl with e | h
      · subst l; exact ⟨le_rfl, hr.1⟩
      · exact ⟨(ht l (Finset.mem_insert_of_mem h)).1, (lt _ h).le⟩
    obtain ⟨x,y,a,b,hx,hy,ha,hb,step⟩ := interval hm df pos hl'.2 hr.2
    let W : Fin (k+2) → ℝ := Fin.cons a (Fin.cons b w)
    let Z : Fin (k+2) → ℝ := Fin.cons x (Fin.cons y z)
    have sum (t : ℝ) (j : ℕ) : S W Z t j =
        a*(max 0 (t-x))^j + (b*(max 0 (t-y))^j + S w z t j) := by
      unfold S W Z
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    have right (t : ℝ) (h : r ≤ t) : fits F W Z r t := by
      intro j hj hj'
      rw [sum, max_eq_right (sub_nonneg.mpr (hx.2.trans h)),
        max_eq_right (sub_nonneg.mpr (hy.2.trans h))]
      linarith [step t j hj hj', tail t (hl'.2.trans h) j hj hj']
    refine ⟨k+2,W,Z,r,?_,?_,by simp,?_,right⟩
    · rw [Finset.card_insert_of_notMem (fun h => (lt r h).false)]
      omega
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨ha, hl'.1.trans hx.1, hx.2.trans_lt hr.2⟩
      · refine Fin.cases ?_ (fun t => ?_) j
        · exact ⟨hb, hl'.1.trans hy.1, hy.2.trans_lt hr.2⟩
        · exact hw t
    · intro t h
      rcases Finset.mem_insert.mp h with e | h
      · subst t; exact ⟨le_rfl, right _ le_rfl⟩
      obtain ⟨tl, fit⟩ := atT t h
      refine ⟨tl.trans hl'.2, ?_⟩
      intro j hj hj'
      rw [sum, max_eq_left (sub_nonpos.mpr (tl.trans hx.1)),
        max_eq_left (sub_nonpos.mpr (tl.trans hy.1)), zero_pow (by omega : j ≠ 0)]
      simpa only [mul_zero, zero_add] using fit j hj hj'

private lemma hinge (m : ℕ) (z t : ℝ) :
    HasDerivAt (fun x => (max 0 (x-z))^(m+2)) ((m+2:ℝ)*(max 0 (t-z))^(m+1)) t := by
  rcases lt_trichotomy t z with h | rfl | h
  · rw [max_eq_left (sub_nonpos.mpr h.le), zero_pow (by omega : m+1 ≠ 0), mul_zero]
    apply (hasDerivAt_const t ((0:ℝ)^(m+2))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with x hx
    rw [max_eq_left (sub_nonpos.mpr (le_of_lt hx))]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have lim : Tendsto (fun x : ℝ => (max 0 x)^(m+1)) (𝓝[≠] 0) (𝓝 (0:ℝ)) := by
      have c : Continuous (fun x : ℝ => (max 0 x)^(m+1)) := by fun_prop
      have d : Tendsto (fun x : ℝ => (max 0 x)^(m+1)) (𝓝[≠] 0)
          (𝓝 ((max 0 (0:ℝ))^(m+1))) := c.continuousWithinAt
      simpa using d
    simp only [sub_self, max_self, zero_pow (by omega : m+1 ≠ 0), mul_zero]
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [add_sub_cancel_left, zero_pow (by omega : m+2 ≠ 0),
      sub_zero, smul_eq_mul]
    rcases le_or_gt x 0 with h | h
    · simp [max_eq_left h]
    rw [max_eq_right h.le, pow_succ _ (m+1), ← mul_assoc, mul_comm _ x,
      ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  · rw [max_eq_right (sub_nonneg.mpr h.le)]
    have d := ((hasDerivAt_id' t).sub_const z).fun_pow (m+2)
    have h' : HasDerivAt (fun x => (x-z)^(m+2)) ((m+2:ℝ)*(t-z)^(m+1)) t := by
      simpa using d
    apply h'.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x hx
    rw [max_eq_right (sub_nonneg.mpr (le_of_lt hx))]

private lemma splineD {k : ℕ} (w z : Fin k → ℝ) (t : ℝ) (m : ℕ) :
    HasDerivAt (fun x => S w z x (m+2)) ((m+2:ℝ)*S w z t (m+1)) t := by
  unfold S
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  rw [mul_left_comm]
  exact (hinge m (z i) t).const_mul (w i)

private lemma jets {k : ℕ} (w z : Fin k → ℝ) (t : ℝ) (ff : fits F w z t t) :
    let g := fun x => J F (-1) x 3 + S w z x 3
    ∀ j : ℕ, j ≤ 2 → iteratedDeriv j g t = F j t := by
  let g := fun x => J F (-1) x 3 + S w z x 3
  let g1 := fun x => 3*(J F (-1) x 2 + S w z x 2)
  let g2 := fun x => 6*(J F (-1) x 1 + S w z x 1)
  have d (x : ℝ) : HasDerivAt g (g1 x) x := by
    have h := (hasDerivAt_id' x).sub_const (-1)
    have h1 := (h.mul_const (F 1 (-1))).const_add (F 0 (-1))
    have h2 := ((h.fun_pow 2).mul_const (F 2 (-1))).div_const 2
    have h3 := ((h.fun_pow 3).mul_const (F 3 (-1))).div_const 6
    convert ((h1.add h2).add h3).add (splineD w z x 1) using 1
    · rfl
    · norm_num [g1,J]
      ring
  have d' (x : ℝ) : HasDerivAt g1 (g2 x) x := by
    have h := (hasDerivAt_id' x).sub_const (-1)
    have h1 := (h.mul_const (F 2 (-1))).const_add (F 1 (-1))
    have h2 := ((h.fun_pow 2).mul_const (F 3 (-1))).div_const 2
    convert (((h1.add h2).div_const 3).add (splineD w z x 0)).const_mul 3 using 1
    · rfl
    · norm_num [g2,J]
      ring
  change ∀ j : ℕ, j ≤ 2 → iteratedDeriv j g t = F j t
  intro j hj
  interval_cases j
  · rw [iteratedDeriv_zero]
    simpa [g,J] using ff 3 (by decide) (by decide)
  · rw [iteratedDeriv_one, (d t).deriv]
    unfold g1
    rw [ff 2 (by decide) (by decide)]
    simp [J]
    ring
  · rw [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv g = g1 from funext (fun x => (d x).deriv), (d' t).deriv]
    unfold g2
    rw [ff 1 (by decide) (by decide)]
    simp [J]
    ring

end
end M220Proof

theorem verifiedM220 (hM201 : M201) (hM202 : M202) (hM219 : M219) : M220 := by
  intro f hf T ht
  obtain ⟨μ,c,hμ,e⟩ := (hM201 f).mp hf
  let F : M220Proof.Data := fun i x =>
    if i = 0 then c + Laplace μ x else iteratedDeriv i (Laplace μ) x
  have df (i : ℕ) (x : ℝ) (hx : x < 1) : HasDerivAt (F i) (F (i+1) x) x := by
    have d := (hM202 μ hμ i x hx).1.hasDerivAt
    rcases i with _ | i
    · simpa [F, iteratedDeriv_one] using d.const_add c
    · simp only [F, Nat.succ_ne_zero, ↓reduceIte, iteratedDeriv_succ]
      simpa only [iteratedDeriv_succ] using d
  have pos (i : ℕ) (hi : i ≠ 0) (x : ℝ) (hx : x < 1) : 0 < F i x := by
    simp only [F, ite_eq_right hi]
    exact (hM202 μ hμ i x hx).2.2
  have agree (i : ℕ) (x : ℝ) (hx : x < 1) : iteratedDeriv i f x = F i x := by
    induction i generalizing x with
    | zero => simpa [F] using e x hx
    | succ i ih =>
      have ev : iteratedDeriv i f =ᶠ[𝓝 x] F i := by
        filter_upwards [Iio_mem_nhds hx] with t h
        exact ih t h
      rw [iteratedDeriv_succ, ev.deriv_eq, (df i x hx).deriv]
  obtain ⟨k,w,z,l,hk,hw,_,matchT,_⟩ :=
    M220Proof.fitSet hM219 df (pos 4 (by decide)) T ht
  refine ⟨k,w,z,F 0 (-1),F 1 (-1),F 2 (-1)/2,F 3 (-1)/6,by omega,
    pos 1 (by decide) _ (by norm_num), div_pos (pos 2 (by decide) _ (by norm_num)) (by norm_num),
    div_pos (pos 3 (by decide) _ (by norm_num)) (by norm_num),hw,?_⟩
  intro g t mem j hj
  dsimp only [g]
  rw [agree j t (ht t mem).2]
  have eq : (fun x => F 0 (-1) + F 1 (-1)*(1+x) + F 2 (-1)/2*(1+x)^2 +
      F 3 (-1)/6*(1+x)^3 + ∑ i, w i * (max 0 (x-z i))^3) =
      fun x => M220Proof.J F (-1) x 3 + M220Proof.S w z x 3 := by
    funext x
    simp only [M220Proof.J, M220Proof.S]
    ring
  rw [eq]
  exact M220Proof.jets w z t (matchT t mem).2 j hj

end Sphere.Proofs
