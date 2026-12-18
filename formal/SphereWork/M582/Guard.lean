import SphereWork.M582.Curve

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {Y v : Points n} {f : ℝ → ℝ}

private def guardSum (n : ℕ) (H : ℝ) (b : Vec n) :=
  1/H * (offset n H + ∑ i, guardTerm H (b i))

private lemma guard_reg (n : ℕ) (H : ℝ) : ContDiff ℝ 2 (guardSum n H) := by
  unfold guardSum guardTerm
  fun_prop

private lemma guard_flat (n : ℕ) (H : ℝ) : fderiv ℝ (guardSum n H) 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  have a := line_zero (guard_reg n H) x
  have b := line_zero (guard_reg n H) (-x)
  have eq : (fun t : ℝ => guardSum n H (t • -x)) = fun t : ℝ => guardSum n H (t • x) := by
    funext t
    have e (s) : guardTerm H (-s) = guardTerm H s := by
      unfold guardTerm; rw [neg_neg,add_comm]
    simp only [smul_neg,guardSum,Pi.neg_apply,e]
  rw [eq,map_neg] at b
  have h := a.unique b
  change fderiv ℝ (guardSum n H) 0 x = 0
  linarith

lemma cap_reg (hf : ContDiff ℝ 3 f) (q H : ℝ) :
    ContDiff ℝ 3 (cappedPot f q 1 H) := by
  unfold cappedPot
  fun_prop

lemma aug_sphere (hf : ContDiff ℝ 3 f) (q H : ℝ)
    (cy : Configuration Y) (sy : Centered Y) (tv : Tangent Y v) (sv : Centered v) :
    deriv (deriv (fun t => aug f q H (sphericalPath Y v t))) 0 =
      secondVar (cappedPot f q 1 H) Y v := by
  let B (t : ℝ) : Vec n := balance (sphericalPath Y v t)
  have b₀ : B 0 = 0 := by
    funext i; simp [B,balance,sphere_zero,show (∑ j, Y j) = 0 from sy]
  have db : HasDerivAt B 0 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [B,show (∑ j, v j) = 0 from sv,inner_zero_right,Pi.zero_apply] using
      balance_d sy v i
  have reg : ContDiff ℝ 2 B := by
    have c := contDiff_pi.mp (sphere_reg Y v)
    apply contDiff_pi.mpr
    intro i
    exact (c i).inner ℝ (ContDiff.sum fun j _ => c j)
  have d := chain_dd (guard_reg n H) reg b₀ db
  simp only [hessAt,map_zero,guard_flat,zero_apply,add_zero] at d
  let A (t : ℝ) := Energy (dot (cappedPot f q 1 H)) (sphericalPath Y v t)
  let G (t : ℝ) := guardSum n H (B t)
  have cA : ContDiff ℝ 2 A := by
    have a : ContDiff ℝ 2 (fun P : Points n => Energy (dot (cappedPot f q 1 H)) P) :=
      (base_smooth (cap_reg hf q H)).of_le (by decide)
    exact a.comp (sphere_reg Y v)
  have cG : ContDiff ℝ 2 G := (guard_reg n H).comp reg
  have e : (fun t => aug f q H (sphericalPath Y v t)) = fun t => A t + G t :=
    funext fun _ => aug_eq _ _ _ _
  have e' : deriv (fun t => A t + G t) = fun t => deriv A t + deriv G t := by
    funext t
    exact ((cA.differentiable (by decide) t).hasDerivAt.fun_add
      (cG.differentiable (by decide) t).hasDerivAt).deriv
  have h := (circle_variation n _ _ _
    ((cap_reg hf q H).of_le (by decide)).contDiffOn cy tv).2.2
  rw [e,e']
  simpa only [A,G,add_zero] using (h.fun_add d).deriv

end Sphere.Proofs.M582Work
