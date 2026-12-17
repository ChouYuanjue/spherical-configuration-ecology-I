import SphereTasks.Part6
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs
open Sphere.Tasks

namespace M621
open Real
noncomputable section

private theorem expD (L t : ℝ) :
    HasDerivAt (steepPent L) (L*steepPent L t) t := by
  have hv := ((((hasDerivAt_id' t).sub_const pentCos).const_mul L).exp).div_const (L^5)
  convert hv using 1 <;> try rfl
  unfold steepPent
  ring

private theorem scaled {L : ℝ} (h : 0 < L) :
    criticalD (steepPent L) * L^4 =
      L*exp (-(L*pentCos)) - √5/2*(1-exp (-(L*(pentCos-pentFar)))) := by
  have he : deriv (steepPent L) = fun t => L*steepPent L t :=
    funext fun t => (expD L t).deriv
  have h2 : iteratedDeriv 2 (steepPent L) 0 = L*(L*steepPent L 0) := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,he]
    exact ((expD L 0).const_mul L).deriv
  rw [criticalD,h2,he]
  simp only [steepPent,zero_sub,mul_neg,sub_self,mul_zero,exp_zero,
    show L*(pentFar-pentCos) = -(L*(pentCos-pentFar)) by ring]
  field_simp

private theorem bounds {L : ℝ} (h : 1000 < L) :
    -2 ≤ criticalD (steepPent L)*L^4 ∧ criticalD (steepPent L) < 0 := by
  have hp : 0 < L := by linarith
  have hs : 2 ≤ √5 := Real.le_sqrt (by norm_num) (by norm_num) |>.mpr (by norm_num)
  have ht : √5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hc : 1/4 ≤ pentCos := by unfold pentCos;linarith
  have hd : 1 ≤ pentCos-pentFar := by unfold pentCos pentFar;linarith
  have hu : 1/8*L ≤ exp (L*pentCos/2) := by
    linarith only [add_one_le_exp (L*pentCos/2),mul_le_mul_of_nonneg_right hc hp.le]
  have hv : 4*L < exp (L*pentCos) := by
    rw [show L*pentCos = L*pentCos/2 + L*pentCos/2 by ring,Real.exp_add]
    nlinarith only [pow_le_pow_left₀ (by positivity) hu 2,
      mul_lt_mul_of_pos_right h hp]
  have hw : L*exp (-(L*pentCos)) < 1/4 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
    linarith
  have hy : exp (-(L*(pentCos-pentFar))) ≤ 1/4 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (L*(pentCos-pentFar)),mul_le_mul_of_nonneg_right hd hp.le]
  have hq : 0 < exp (-(L*(pentCos-pentFar))) := exp_pos _
  have hz : 0 ≤ L*exp (-(L*pentCos)) := by positivity
  have hb : -2 ≤ criticalD (steepPent L)*L^4 ∧ criticalD (steepPent L)*L^4 < 0 := by
    rw [scaled hp]
    constructor <;> nlinarith only [hs,ht,hw,hy,hq,hz]
  exact ⟨hb.1,neg_of_mul_neg_left hb.2 (by positivity)⟩

private theorem linear (f g : ℝ → ℝ) (c : ℝ)
    (hf : ∀ t, t < 1 → ContDiffAt ℝ 2 f t) (hg : ∀ t, t < 1 → ContDiffAt ℝ 2 g t) :
    criticalD (fun t => f t+c*g t) = criticalD f+c*criticalD g := by
  have hd (t) (ht : t < 1) : deriv (fun y => f y+c*g y) t = deriv f t+c*deriv g t :=
    (((hf t ht).differentiableAt (by norm_num)).hasDerivAt.fun_add
      (((hg t ht).differentiableAt (by norm_num)).hasDerivAt.const_mul c)).deriv
  have ha : pentCos < 1 := by
    unfold pentCos
    linarith [show √5 ≤ (3:ℝ) from Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩]
  have hb : pentFar < 1 := by unfold pentFar; linarith [Real.sqrt_nonneg 5]
  have he : iteratedDeriv 2 (fun y => f y+c*g y) 0 =
      iteratedDeriv 2 f 0+c*iteratedDeriv 2 g 0 := by
    change iteratedDeriv 2 (f + fun y => c*g y) 0 = _
    rw [iteratedDeriv_add (hf 0 (by norm_num))
      (show ContDiffAt ℝ 2 (fun y => c*g y) 0 from contDiffAt_const.mul (hg 0 (by norm_num))),
      iteratedDeriv_const_mul c (hg 0 (by norm_num))]
  unfold criticalD
  rw [he,hd _ ha,hd _ hb]
  ring

private theorem tuned (hM : M610) (he : 0 < criticalD (expPot 2)) (L c η : ℝ) :
    criticalD (tunedPent L c η) = η*criticalD (expPot 2) := by
  have hf (t : ℝ) (ht : t < 1) : ContDiffAt ℝ 2 invOne t := by
    unfold invOne
    have hz : 1-t ≠ 0 := by linarith
    fun_prop (disch := assumption)
  have hg (t : ℝ) (_ : t < 1) : ContDiffAt ℝ 2 (expPot 2) t := by
    unfold expPot
    fun_prop
  have hu (t : ℝ) (_ : t < 1) : ContDiffAt ℝ 2 (steepPent L) t := by
    unfold steepPent
    simp only [div_eq_mul_inv]
    fun_prop
  let k := balancePent L c + η
  have hh (t : ℝ) (ht : t < 1) :
      ContDiffAt ℝ 2 (fun y => invOne y+k*expPot 2 y) t :=
    (hf t ht).add (contDiffAt_const.mul (hg t ht))
  change criticalD (fun t => (invOne t+k*expPot 2 t)+c*steepPent L t) = _
  rw [linear _ _ c hh hu,linear _ _ k hf hg,hM.2.1]
  unfold k balancePent
  have h := he.ne'
  field_simp
  ring

end

end M621

theorem verifiedM621 (hM610 : M610) (hM616 : M616) : M621 := by
  refine ⟨1000,10,by norm_num,by norm_num,?_⟩
  intro L hL
  obtain ⟨hl,hn⟩ := M621.bounds hL
  have hp : 0 < L := by linarith
  have he : 0 < criticalD (expPot 2) := by linarith [hM616.2.2.1]
  refine ⟨hn,?_⟩
  intro c hc
  refine ⟨?_,?_,M621.tuned hM610 he L c⟩
  · unfold balancePent
    exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hc) hn) he
  · unfold balancePent
    rw [div_le_div_iff₀ he (by positivity)]
    linarith only [hc,mul_le_mul_of_nonneg_left hl hc.le,
      mul_lt_mul_of_pos_left hM616.2.2.1 hc]

end Sphere.Proofs
