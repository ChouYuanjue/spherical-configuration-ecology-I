import SphereWork.M615.Jet
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Sphere.Proofs.M615Work

open Filter
open scoped Topology

/-- Thrice-packaged local data for a scalar coordinate curve. -/
structure ScalarJet (f : ℝ → ℝ) (c v a : ℝ) : Prop where
  analytic : AnalyticAt ℝ f 0
  val : f 0 = c
  first : deriv f 0 = v
  second : deriv (deriv f) 0 = a

theorem second_eq_iterated (f : ℝ → ℝ) : iteratedDeriv 2 f 0 = deriv (deriv f) 0 := by
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]

private theorem differentiable_deriv {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    DifferentiableAt ℝ (deriv f) 0 :=
  h.deriv.differentiableAt

private theorem germ_deriv {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 (0:ℝ)] g) :
    deriv f 0 = deriv g 0 :=
  h.deriv_eq

private theorem germ_second {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 (0:ℝ)] g) :
    deriv (deriv f) 0 = deriv (deriv g) 0 :=
  h.deriv.deriv_eq

theorem ScalarJet.const (c : ℝ) : ScalarJet (fun _ => c) c 0 0 := by
  refine ⟨analyticAt_const,rfl,by simp,?_⟩
  simp

theorem ScalarJet.add {f g : ℝ → ℝ} {c v a d w b : ℝ}
    (hf : ScalarJet f c v a) (hg : ScalarJet g d w b) :
    ScalarJet (fun x => f x+g x) (c+d) (v+w) (a+b) := by
  refine ⟨hf.analytic.add hg.analytic, by simp [hf.val,hg.val], ?_, ?_⟩
  · rw [← hf.first,← hg.first]
    exact (hf.analytic.differentiableAt.hasDerivAt.add hg.analytic.differentiableAt.hasDerivAt).deriv
  · have H : deriv (fun x => f x+g x) =ᶠ[𝓝 (0:ℝ)] (fun x => deriv f x+deriv g x) := by
      filter_upwards [hf.analytic.eventually_analyticAt,hg.analytic.eventually_analyticAt] with x he hk
      exact (he.differentiableAt.hasDerivAt.add hk.differentiableAt.hasDerivAt).deriv
    rw [germ_deriv H,← hf.second,← hg.second]
    exact ((differentiable_deriv hf.analytic).hasDerivAt.add
      (differentiable_deriv hg.analytic).hasDerivAt).deriv

theorem ScalarJet.mul {f g : ℝ → ℝ} {c v a d w b : ℝ}
    (hf : ScalarJet f c v a) (hg : ScalarJet g d w b) :
    ScalarJet (fun x => f x*g x) (c*d) (v*d+c*w) (a*d+2*v*w+c*b) := by
  refine ⟨hf.analytic.mul hg.analytic, by simp [hf.val,hg.val], ?_, ?_⟩
  · rw [deriv_fun_mul hf.analytic.differentiableAt hg.analytic.differentiableAt,
      hf.val,hg.val,hf.first,hg.first]
  · have H : deriv (fun x => f x*g x) =ᶠ[𝓝 (0:ℝ)]
        (fun x => deriv f x*g x+f x*deriv g x) := by
      filter_upwards [hf.analytic.eventually_analyticAt,hg.analytic.eventually_analyticAt] with x he hk
      exact deriv_fun_mul he.differentiableAt hk.differentiableAt
    have hf₀ := hf.analytic.differentiableAt
    have hg₀ := hg.analytic.differentiableAt
    have hf₁ := differentiable_deriv hf.analytic
    have hg₁ := differentiable_deriv hg.analytic
    have hleft : DifferentiableAt ℝ (fun x => deriv f x*g x) 0 := hf₁.fun_mul hg₀
    have hright : DifferentiableAt ℝ (fun x => f x*deriv g x) 0 := hf₀.fun_mul hg₁
    rw [germ_deriv H,deriv_fun_add hleft hright,
      deriv_fun_mul hf₁ hg₀,deriv_fun_mul hf₀ hg₁,
      hf.val,hg.val,hf.first,hg.first,hf.second,hg.second]
    ring

theorem ScalarJet.neg {f : ℝ → ℝ} {c v a : ℝ} (hf : ScalarJet f c v a) :
    ScalarJet (fun t => -f t) (-c) (-v) (-a) := by
  simpa using (ScalarJet.const (-1)).mul hf

theorem ScalarJet.sub {f g : ℝ → ℝ} {c v a d w b : ℝ}
    (hf : ScalarJet f c v a) (hg : ScalarJet g d w b) :
    ScalarJet (fun t => f t-g t) (c-d) (v-w) (a-b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem ScalarJet.invOne {f : ℝ → ℝ} {a : ℝ} (h : ScalarJet f 1 0 a) :
    ScalarJet (fun x => (f x)⁻¹) 1 0 (-a) := by
  have hn : f 0 ≠ 0 := by simp [h.val]
  have hi : AnalyticAt ℝ (fun x => (f x)⁻¹) 0 := h.analytic.inv hn
  let G : ℝ → ℝ := fun x => (f x)⁻¹
  have hG : ScalarJet G 1 (deriv G 0) (deriv (deriv G) 0) :=
    ⟨hi, by simp [G,h.val],rfl,rfl⟩
  have close : (fun t => f t * G t) =ᶠ[𝓝 (0:ℝ)] (fun _ => 1) := by
    filter_upwards [h.analytic.continuousAt.eventually_ne hn] with t ht
    exact mul_inv_cancel₀ ht
  have J := h.mul hG
  have d₁ := germ_deriv close
  have d₂ := germ_second close
  rw [J.first] at d₁
  rw [J.second] at d₂
  have hh₁ : deriv G 0 = 0 := by simpa using d₁
  have hh₂ : deriv (deriv G) 0 = -a := by
    simp at d₂
    linarith
  exact ⟨hi, hG.val, hh₁, hh₂⟩

/-- Stereographic character, with the squared speed already determined. -/
theorem scalarChart {q u : ℝ → ℝ} {s d a c : ℝ}
    (hq : ScalarJet q 0 0 s) (hu : ScalarJet u 0 d a) :
    ScalarJet (fun t => (1+q t)⁻¹ * ((1-q t)*c+2*u t))
      c (2*d) (-2*s*c+2*a) := by
  have hp : ScalarJet (fun t => 1+q t) 1 0 s := by simpa using (ScalarJet.const 1).add hq
  have hm : ScalarJet (fun t => 1-q t) 1 0 (-s) := by simpa using (ScalarJet.const 1).sub hq
  have H := hp.invOne.mul ((hm.mul (ScalarJet.const c)).add ((ScalarJet.const 2).mul hu))
  convert H using 1 <;> ring

end Sphere.Proofs.M615Work
