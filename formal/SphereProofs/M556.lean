import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part5
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Sphere.Proofs
open Sphere.Tasks
open Filter Topology
open scoped RealInnerProductSpace BigOperators

namespace M556Proof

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

noncomputable def slope (g : ℝ → ℝ) (q : ℝ) : ℝ :=
  g q + g (2*q-1) - (1+rho)*g (-q+(1-q)*rho) - (1-rho)*g (-q-(1-q)*rho)

private lemma left : 0 < sqMin ∧ sqMin < 1/3 ∧ (1-sqMin)*rho = 2*sqMin := by
  obtain ⟨hr, hr', eq⟩ := rho_bounds
  have p : 0 < sqMin := by unfold sqMin; positivity
  have h : sqMin * (1+4*rho) = 1 := by
    rw [show 1+4*rho = 1+2*Real.sqrt 2 by unfold rho; ring]
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨p, by nlinarith, ?_⟩
  linear_combination -rho * h + 2*sqMin * eq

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



private noncomputable def step (i : Fin 8) : ℝ :=
  if i.val < 4 then 2*i.val else 2*(i.val-4:ℕ)+1

private noncomputable def sign (i : Fin 8) : ℝ := if i.val < 4 then 1 else -1

set_option maxHeartbeats 650000 in
private lemma pairs {q : ℝ} (h : q ∈ Set.Ico (0:ℝ) 1) (i j : Fin 8) :
    ⟪antiprism q i,antiprism q j⟫ =
      (1-q)*Real.cos ((step j-step i)*(Real.pi/4)) + sign i*sign j*q := by
  let z := Real.sqrt q
  let r := Real.sqrt (1-q)
  let A := fun i => step i*(Real.pi/4)
  have eq (k) : antiprism q k = xyz (r*Real.cos (A k)) (r*Real.sin (A k)) (sign k*z) := by
    by_cases hk : k.val < 4
    · simp only [antiprism,A,step,sign,hk,ite_true,polar,z,r,Real.sq_sqrt h.1,one_mul]
      rw [show 2*(k.val:ℝ)*(Real.pi/4) = k.val*(Real.pi/2) by ring]
    · simp only [antiprism,A,step,sign,hk,ite_false,polar,z,r,neg_sq,Real.sq_sqrt h.1,neg_one_mul]
      rw [show (2*((k.val-4:ℕ):ℝ)+1)*(Real.pi/4) =
        ((k.val-4:ℕ):ℝ)*(Real.pi/2)+Real.pi/4 by ring]
  rw [eq,eq,PiLp.inner_apply,Fin.sum_univ_three]
  simp only [RCLike.inner_apply,conj_trivial]
  have t := Real.sq_sqrt h.1
  have u := Real.sq_sqrt (sub_nonneg.mpr h.2.le)
  change r*Real.cos (A j)*(r*Real.cos (A i)) +
    r*Real.sin (A j)*(r*Real.sin (A i)) + sign j*z*(sign i*z) = _
  rw [show (step j-step i)*(Real.pi/4) = A j - A i by unfold A;ring,Real.cos_sub]
  unfold A r z
  linear_combination (sign i*sign j)*t +
    (Real.cos (step j*(Real.pi/4))*Real.cos (step i*(Real.pi/4))+
      Real.sin (step j*(Real.pi/4))*Real.sin (step i*(Real.pi/4)))*u

set_option maxHeartbeats 800000 in
private lemma energy (f : ℝ → ℝ) {q : ℝ} (h : q ∈ Set.Ico (0:ℝ) 1) :
    Energy (dot f) (antiprism q) = squareEnergy f q := by
  have univ : (Finset.univ : Finset (Fin 8)) = {0,1,2,3,4,5,6,7} := by decide
  let t := Real.pi/4
  have t1 : Real.cos t = rho := Real.cos_pi_div_four
  have t2 : Real.cos (2*t) = 0 := by
    rw [show 2*t = Real.pi/2 by unfold t;ring,Real.cos_pi_div_two]
  have t3 : Real.cos (3*t) = -rho := by
    rw [show 3*t = Real.pi-t by unfold t;ring,Real.cos_pi_sub,t1]
  have t4 : Real.cos (4*t) = -1 := by
    rw [show 4*t = Real.pi by unfold t;ring,Real.cos_pi]
  have t5 : Real.cos (5*t) = -rho := by
    rw [show 5*t = t+Real.pi by unfold t;ring,Real.cos_add_pi,t1]
  have t6 : Real.cos (6*t) = 0 := by
    rw [show 6*t = 2*t+Real.pi by unfold t;ring,Real.cos_add_pi,t2,neg_zero]
  have t7 : Real.cos (7*t) = rho := by
    rw [show 7*t = -t+2*Real.pi by unfold t;ring,Real.cos_add_two_pi,Real.cos_neg,t1]
  let F := fun i j => f ((1-q)*Real.cos ((step j-step i)*t) + sign i*sign j*q)
  have e : Energy (dot f) (antiprism q) =
      ∑ i,∑ j : Fin 8, if i < j then F i j else 0 := by
    simp only [Energy,Finset.sum_filter,dot,pairs h,F,t]
  rw [e]
  norm_num [univ,F,step,sign,neg_mul,t1,t2,t3,t4,t5,t6,t7,Real.cos_neg]
  unfold squareEnergy
  rw [show (1-q)/Real.sqrt 2 = (1-q)*rho by rw [← inv];ring]
  ring_nf


open Real

private lemma singleton {s : ℝ} (hs : 0 < s) : Spectrum (expPot s) := by
  let V := fun x : ℝ => exp (s*(1-x/2))
  have dv (x) : HasDerivAt V (-(s/2)*V x) x := by
    convert (((((hasDerivAt_id' x).div_const 2).const_sub 1).const_mul s).exp) using 1
    unfold V
    ring
  have it (k : ℕ) : iteratedDeriv k V = fun x => (-(s/2))^k * V x := by
    induction k with
    | zero => simp
    | succ k ih =>
      funext x
      rw [iteratedDeriv_succ,ih,((dv x).const_mul ((-(s/2))^k)).deriv,pow_succ]
      ring
  refine ⟨V,⟨⟨1,2,by norm_num,by norm_num,?_⟩,?_⟩,0,?_⟩
  · exact (exp_lt_exp.mpr (show s*(1-(2:ℝ)/2) < s*(1-1/2) by linarith)).ne'
  · intro k x _
    rw [it]
    refine ⟨((dv x).const_mul _).differentiableAt,?_⟩
    rw [← mul_assoc,← mul_pow,neg_one_mul,neg_neg]
    unfold V
    positivity
  · intro t _
    unfold V expPot
    rw [add_zero,show 1-(2-2*t)/2 = t by ring]

private lemma optimal (m : M446) {s : ℝ} (hs : 0 < s) :
    ∃ h ∈ Set.Ioo sqMin (1/3), slope (expPot s) h = 0 ∧
      ∀ z, bestPrismHeight (expPot s) z ↔ z = h := by
  obtain ⟨h,a,b,d,strict⟩ := m _ (singleton hs)
  have c : h ∈ Set.Ico (0:ℝ) 1 := ⟨(left.1.trans a).le,b.trans (by norm_num)⟩
  have df (x) (_ : x < 1) : HasDerivAt (expPot s) (s*expPot s x) x := by
    unfold expPot
    convert (((hasDerivAt_id' x).const_mul s).exp) using 1
    ring
  refine ⟨h,⟨a,b⟩,?_,?_⟩
  · have t := d.unique (dsquare _ _ df h c)
    have e : slope (fun x => s * expPot s x) h = s*slope (expPot s) h := by
      unfold slope;ring
    rw [e] at t
    exact (mul_eq_zero.mp (show s*slope (expPot s) h = 0 by linarith)).resolve_left hs.ne'
  · intro z
    constructor
    · rintro ⟨hz,hz'⟩
      have e := hz' h c
      rw [energy _ hz,energy _ c] at e
      exact Classical.byContradiction fun ne => (strict z hz.1 hz.2 ne).not_ge e
    · rintro rfl
      refine ⟨c,fun u hu => ?_⟩
      rw [energy _ c,energy _ hu]
      exact le_of_eq_or_lt ((eq_or_ne u z).imp (fun e => by rw [e]) (strict u hu.1 hu.2))


open Real

private noncomputable def gap (a b c k t : ℝ) : ℝ :=
  exp (a*t) + exp (-b*t) - (2-k) - k * exp (-c*t)

/-- Multiplying the derivative by a positive exponential leaves a convex sum
apart from the constant term. Rolle's point then controls every larger scale. -/
private lemma crosses (a b c k : ℝ) (ha : 0 < a) (hc : 0 < c) (hk : 0 < k)
    (h : a-b+k*c < 0) :
    (∃ s : ℝ, 0 < s ∧ gap a b c k s = 0) ∧
    ∀ s : ℝ, 0 < s → gap a b c k s = 0 → ∀ t, s < t → 0 < gap a b c k t := by
  let D := gap a b c k
  let d := fun t : ℝ => a*exp (a*t) - b*exp (-b*t) + k*c*exp (-c*t)
  have der (t) : HasDerivAt D (d t) t := by
    have e (m : ℝ) := ((hasDerivAt_id' t).const_mul m).exp
    convert (((e a).add (e (-b))).sub_const (2-k)).sub ((e (-c)).const_mul k) using 1
    · rfl
    · unfold d
      ring
  have cont : Continuous D := continuous_iff_continuousAt.mpr fun t => (der t).continuousAt
  have dz : D 0 = 0 := by simp [D,gap];ring
  have dn : d 0 < 0 := by simpa [d] using h
  constructor
  · obtain ⟨u,hu,v⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0)).and
      ((der 0).tendsto_slope_zero_right.eventually (gt_mem_nhds dn))).exists
    change 0 < u at hu
    change u⁻¹ • (D (0+u) - D 0) < 0 at v
    rw [smul_eq_mul,zero_add,dz,sub_zero] at v
    have du : D u < 0 := lt_of_not_ge fun hh => v.not_ge (mul_nonneg (by positivity) hh)
    let t := u+2/a
    have ut : u < t := lt_add_of_pos_right _ (by positivity)
    have dt : 0 < D t := by
      have e : exp (-c*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have m : 2 < a*t := by
        unfold t
        rw [mul_add,mul_div_cancel₀ _ ha.ne']
        nlinarith
      unfold D gap
      linarith [Real.add_one_le_exp (a*t),exp_pos (-b*t),mul_le_mul_of_nonneg_left e hk.le]
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ut.le cont.continuousOn
      (show (0:ℝ) ∈ Set.Icc (D u) (D t) from ⟨du.le,dt.le⟩)
    exact ⟨s,hu.trans_le hs.1,hs'⟩
  · intro s hs eq t st
    obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_zero hs cont.continuousOn
      (dz.trans eq.symm) (fun z _ => der z)
    obtain ⟨y,hy,dy⟩ := exists_hasDerivAt_eq_slope D d st cont.continuousOn
      (fun z _ => der z)
    let K := fun z : ℝ => a*exp ((a+b)*z) + k*c*exp ((b-c)*z)
    have aff (m : ℝ) : ConvexOn ℝ Set.univ (fun z : ℝ => exp (m*z)) :=
      convexOn_exp.comp_affineMap (LinearMap.mul ℝ ℝ m).toAffineMap
    have cv : ConvexOn ℝ Set.univ K :=
      ((aff (a+b)).smul ha.le).add ((aff (b-c)).smul (mul_nonneg hk.le hc.le))
    have ke (z : ℝ) : K z = exp (b*z) * d z + b := by
      have e : exp (b*z) * exp (-b*z) = 1 := by
        rw [← Real.exp_add,show b*z + -b*z = 0 by ring,exp_zero]
      unfold K d
      rw [add_mul,Real.exp_add,show (b-c)*z = b*z + -c*z by ring,Real.exp_add]
      linear_combination b * e
    have k0 : K 0 < b := by rw [ke];nlinarith [exp_pos (b*0)]
    have kx : K x = b := by rw [ke,dx,mul_zero,zero_add]
    have xy := hx.2.trans hy.1
    have yy := hx.1.trans xy
    have sec := cv.secant_mono (Set.mem_univ 0) (Set.mem_univ x) (Set.mem_univ y)
      hx.1.ne' yy.ne' xy.le
    rw [sub_zero,sub_zero,kx,div_le_div_iff₀ hx.1 yy] at sec
    have ky : b < K y := by
      by_contra! bad
      have lo := mul_le_mul_of_nonneg_right (show K y-K 0 ≤ b-K 0 by linarith) hx.1.le
      linarith [mul_pos (sub_pos.mpr k0) (sub_pos.mpr xy)]
    rw [ke] at ky
    have dp : 0 < d y := pos_of_mul_pos_right (by linarith : 0 < exp (b*y)*d y)
      (exp_pos _).le
    rw [dy,show D s = 0 from eq,sub_zero] at dp
    simpa only [zero_mul] using (lt_div_iff₀ (sub_pos.mpr st)).mp dp


private lemma normalized {q : ℝ} (hq : q ∈ Set.Ioo sqMin (1/3)) :
    (∃ s : ℝ, 0 < s ∧ slope (expPot s) q = 0) ∧
    ∀ s : ℝ, 0 < s → slope (expPot s) q = 0 → ∀ t, s < t → 0 < slope (expPot t) q := by
  let B := -q+(1-q)*rho
  let C := -q-(1-q)*rho
  let a := q-B
  let b := B-(2*q-1)
  let c := B-C
  let k := 1-rho
  obtain ⟨l,u,eq⟩ := rho_bounds
  obtain ⟨q0,q1⟩ := hq
  have ha : 0 < a := by unfold a B; nlinarith [left.2.2]
  have hc : 0 < c := by unfold c B C; nlinarith
  have hk : 0 < k := by unfold k; linarith
  have d : a-b+k*c < 0 := by
    have e : a-b+k*c = 6*q-2 := by
      unfold a b c k B C
      linear_combination (q-1)*eq
    rw [e]
    linarith
  have fac (s : ℝ) : slope (expPot s) q = exp (B*s) * gap a b c k s := by
    have ea : exp (B*s) * exp (a*s) = exp (s*q) := by
      rw [← Real.exp_add,show B*s+a*s = s*q by unfold a;ring]
    have eb : exp (B*s) * exp (-b*s) = exp (s*(2*q-1)) := by
      rw [← Real.exp_add,show B*s + -b*s = s*(2*q-1) by unfold b;ring]
    have ec : exp (B*s) * exp (-c*s) = exp (s*C) := by
      rw [← Real.exp_add,show B*s + -c*s = s*C by unfold c;ring]
    change exp (s*q)+exp (s*(2*q-1))-(1+rho)*exp (s*B)-(1-rho)*exp (s*C) = _
    unfold gap k
    rw [mul_comm s B,← ea,← eb,← ec]
    ring
  obtain ⟨⟨s,hs,ds⟩,pos⟩ := crosses a b c k ha hc hk d
  refine ⟨⟨s,hs,by rw [fac,ds,mul_zero]⟩,?_⟩
  intro u hu du t ht
  rw [fac] at du ⊢
  exact mul_pos (exp_pos _) (pos u hu ((mul_eq_zero.mp du).resolve_left (exp_pos _).ne') t ht)

end M556Proof

open M556Proof

theorem verifiedM556 (hM205 : M205) (hM446 : M446) : M556 := by
  have ex (s : ℝ) : ∃ q, 0 < s → q ∈ Set.Ioo sqMin (1/3) ∧
      M556Proof.slope (expPot s) q = 0 ∧ ∀ z, bestPrismHeight (expPot s) z ↔ z = q := by
    by_cases hs : 0 < s
    · obtain ⟨q,hq,eq,best⟩ := optimal hM446 hs
      exact ⟨q,fun _ => ⟨hq,eq,best⟩⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose h prop using ex
  have box {q : ℝ} (hq : q ∈ Set.Ioo sqMin (1/3)) : q ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(left.1.trans hq.1).le,hq.2.trans (by norm_num)⟩
  have mono {s : ℝ} (hs : 0 < s) : StrictMonoOn (M556Proof.slope (expPot s)) (Set.Ico 0 1) :=
    increasing fun _ _ _ _ hxy => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hs)
  have anti : StrictAntiOn h (Set.Ioi 0) := by
    intro s hs t ht st
    obtain ⟨qs,ds,_⟩ := prop s hs
    obtain ⟨qt,dt,_⟩ := prop t ht
    have pos := (normalized qs).2 s hs ds t st
    by_contra! bad
    exact (dt.symm ▸ pos : M556Proof.slope (expPot t) (h t) < M556Proof.slope (expPot t) (h s)).not_ge
      ((mono ht).monotoneOn (box qs) (box qt) bad)
  have im : h '' Set.Ioi 0 = Set.Ioo sqMin (1/3) := by
    ext q
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact (prop _ hs).1
    · intro hq
      obtain ⟨s,hs,ds⟩ := (normalized hq).1
      obtain ⟨qs,d,_⟩ := prop s hs
      exact ⟨s,hs,(mono hs).injOn (box qs) (box hq) (d.trans ds.symm)⟩
  refine ⟨h,?_,anti,im,fun s hs => (prop s hs).2.2⟩
  intro s hs
  have qs := (prop s hs).1
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨q,lo,hi⟩ := exists_between (max_lt qs.1 ha)
    obtain ⟨t,ht,rfl⟩ := (show q ∈ h '' Set.Ioi 0 from im.symm ▸
      (show q ∈ Set.Ioo sqMin (1/3) from ⟨(max_lt_iff.mp lo).1,hi.trans qs.2⟩))
    have st : s < t := lt_of_not_ge fun he => hi.not_ge (anti.antitoneOn ht hs he)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds st)]
      with u hu ut
    exact (max_lt_iff.mp lo).2.trans (anti hu ht ut)
  · intro b hb
    obtain ⟨q,lo,hi⟩ := exists_between (lt_min qs.2 hb)
    obtain ⟨t,ht,rfl⟩ := (show q ∈ h '' Set.Ioi 0 from im.symm ▸
      (show q ∈ Set.Ioo sqMin (1/3) from ⟨qs.1.trans lo,(lt_min_iff.mp hi).1⟩))
    have ts : t < s := lt_of_not_ge fun he => lo.not_ge (anti.antitoneOn hs ht he)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ts)]
      with u hu tu
    exact (anti ht hu tu).trans (lt_min_iff.mp hi).2

end Sphere.Proofs
