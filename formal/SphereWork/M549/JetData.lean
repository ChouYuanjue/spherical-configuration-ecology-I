import SphereWork.M549.HalfSmooth

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Jet

lemma height_eq {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ ∞ f) (h : 0 < M) (l : M < 1) :
    heightCoef f M = A (halfFn f M) := by
  let g := fun t => halfFn f M t 0 0
  have hg : ContDiffAt ℝ 2 (secondSlope g) 0 :=
    ((smooth_fixed hf h l).smoothG.comp (f := fun t : ℝ => ((0:ℝ),t,0)) 0
      (by fun_prop)).of_le (by norm_num)
  change iteratedDeriv 2 g 0 / (↑(Nat.factorial 2) : ℝ) = secondSlope g 0
  rw [show (↑(Nat.factorial 2) : ℝ) = 2 by norm_num [Nat.factorial]]
  nth_rw 1 [show g = fun t => g 0 + deriv g 0*t + t^2 * secondSlope g t from
      funext fun t => by rw [mul_comm (deriv g 0)]; exact slope2_identity g t]
  exact two_coeff hg

lemma twist_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    cfLine 2 f codeQ 0 0 id = D (halfFn f codeQ) 0 0 0 := by
  let g := halfFn f codeQ 0 0
  have hh : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ =>
      D (halfFn f codeQ) z.2.1 z.2.2.1 z.2.2.2) (0,0,0,0) :=
    (smooth_fixed hf q_pos q_lt_one).smoothD
  have hg : ContDiffAt ℝ 2 (secondSlope g) 0 :=
    (hh.comp (f := fun t : ℝ => ((0:ℝ),0,0,t)) 0 (by fun_prop)).of_le (by norm_num)
  change iteratedDeriv 2 g 0 / (↑(Nat.factorial 2) : ℝ) = secondSlope g 0
  rw [show (↑(Nat.factorial 2) : ℝ) = 2 by norm_num [Nat.factorial]]
  nth_rw 1 [show g = fun t => g 0 + deriv g 0*t + t^2 * secondSlope g t from
      funext fun t => by rw [mul_comm (deriv g 0)]; exact slope2_identity g t]
  exact two_coeff hg

lemma quartic_u {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    cfLine 4 f codeQ id 0 0 = U (halfFn f codeQ) 0 := by
  let h := halfFn f codeQ
  have ua : ContDiffAt ℝ 4 (U h) 0 :=
    ((smooth_fixed hf q_pos q_lt_one).smoothU.comp
      (f := fun t => ((0:ℝ),t)) 0 (by fun_prop)).of_le (by norm_num)
  change iteratedDeriv 4 (fun t => h t 0 0) 0 / (↑(Nat.factorial 4) : ℝ) = U h 0
  have e : (fun t => h t 0 0) = fun t => h 0 0 0 + A h*t^2 + t^4 * U h t := by
    funext t
    rw [show h t 0 0 = _ from (symm f codeQ).univariate t]
    dsimp only [h]
    ring
  rw [e,show (↑(Nat.factorial 4) : ℝ) = 24 by norm_num [Nat.factorial]]
  exact four_coeff ua

lemma quartic_uv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (b : ℝ) :
    let h := halfFn f codeQ
    cfLine 4 f codeQ id id (fun t => b*t^2) =
      2*U h 0 + V h 0 0 + b*C h 0 0 + b^2 * D h 0 0 0 := by
  let h := halfFn f codeQ
  let g := fun t => 2*U h t + V h t t + b*C h t t + b^2 * D h t t (b*t^2)
  have hy := smooth_fixed hf q_pos q_lt_one
  have ua : ContDiffAt ℝ ∞ (U h) 0 :=
    hy.smoothU.comp (f := fun t => ((0:ℝ),t)) 0 (by fun_prop)
  have va : ContDiffAt ℝ ∞ (fun t => V h t t) 0 :=
    hy.smoothV.comp (f := fun t => ((0:ℝ),t,t)) 0 (by fun_prop)
  have ca : ContDiffAt ℝ ∞ (fun t => C h t t) 0 :=
    hy.smoothC.comp (f := fun t => ((0:ℝ),t,t)) 0 (by fun_prop)
  have dh : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => D h z.2.1 z.2.2.1 z.2.2.2)
      (0,0,0,b*0^2) := by simpa only [zero_pow (show (2:ℕ) ≠ 0 by decide),mul_zero] using
        (show ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => D h z.2.1 z.2.2.1 z.2.2.2)
          (0,0,0,0) from hy.smoothD)
  have da : ContDiffAt ℝ ∞ (fun t => D h t t (b*t^2)) 0 :=
    dh.comp (f := fun t => ((0:ℝ),t,t,b*t^2)) 0 (by fun_prop)
  have hg : ContDiffAt ℝ 4 g 0 :=
    ((((contDiffAt_const.mul ua).add va).add (contDiffAt_const.mul ca)).add
      (contDiffAt_const.mul da)).of_le (by norm_num)
  have e : (fun t => h t t (b*t^2)) = fun t => h 0 0 0 + (2*A h)*t^2 + t^4 * g t := by
    funext t
    rw [show h t t (b*t^2) = _ from (symm f codeQ).expansion _ _ _]
    dsimp only [h,g]
    ring
  change iteratedDeriv 4 (fun t => h t t (b*t^2)) 0 / (↑(Nat.factorial 4) : ℝ) = _
  rw [e,show (↑(Nat.factorial 4) : ℝ) = 24 by norm_num [Nat.factorial],four_coeff hg]
  simp [g,h]

end Jet

lemma jet_quartic {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    let h := halfFn f codeQ
    let r := Jet.V h 0 0 - (Jet.C h 0 0)^2 / (4*Jet.D h 0 0 0)
    quarticData f = ((2*Jet.U h 0 + r)/16, (12*Jet.U h 0 - 2*r)/16) := by
  let h := halfFn f codeQ
  have a := Jet.quartic_uv hf 0
  have b := Jet.quartic_uv hf 1
  have c := Jet.quartic_uv hf (-1)
  simp only [zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),one_mul,one_pow,neg_mul,neg_sq,
    add_zero,show (fun _ : ℝ => (0:ℝ)) = 0 from rfl] at a b c
  have e : cfLine 4 f codeQ id id 0 - 2*Jet.U h 0 = Jet.V h 0 0 := by
    rw [a]
    unfold h
    ring
  have d : (cfLine 4 f codeQ id id (fun t => t^2) -
      cfLine 4 f codeQ id id (fun t => -t^2))/2 = Jet.C h 0 0 := by
    rw [b,c]
    unfold h
    ring
  dsimp only [h] at e d
  simp only [quarticData,Jet.quartic_u hf,Jet.twist_eq hf,e,d]

end Sphere.Proofs.M549Work
