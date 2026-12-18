import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.NormNum

noncomputable section
open Filter
open scoped Topology

namespace Sphere.Proofs.M504Work

variable {W N B : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- For a smooth stationarity equation, keep both the local uniqueness
statement and the differentiated equation. The latter avoids evaluating an
abstract inverse when obtaining the rank of the parameter derivative. -/
theorem implicit_branch {G : W × N → B}
    (hG : ContDiffAt ℝ 2 G ((0 : W),(0 : N))) (h0 : G (0,0) = 0)
    (hi : ((fderiv ℝ G (0,0)).comp (ContinuousLinearMap.inr ℝ W N)).IsInvertible) :
    ∃ p : W → N, p 0 = 0 ∧ ContDiffAt ℝ 2 p 0 ∧
      (∀ᶠ w in 𝓝 0, G (w,p w) = 0) ∧
      (∀ᶠ a : W × N in 𝓝 (0,0), G a = 0 ↔ p a.1 = a.2) ∧
      ∀ w : W, fderiv ℝ G (0,0) (w,fderiv ℝ p 0 w) = 0 := by
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let p := hG.implicitFunction hn hi
  have hp0 : p 0 = 0 := hG.implicitFunction_apply_self hn hi
  have hp : ContDiffAt ℝ 2 p 0 := hG.contDiffAt_implicitFunction hn hi
  have hgraph : ∀ᶠ w : W in 𝓝 0, G (w,p w) = 0 := by
    simpa only [h0] using hG.eventually_apply_implicitFunction hn hi
  have hu : ∀ᶠ a : W × N in 𝓝 (0,0), G a = 0 ↔ p a.1 = a.2 := by
    simpa only [h0] using hG.eventually_apply_eq_iff_implicitFunction hn hi
  refine ⟨p,hp0,hp,hgraph,hu,?_⟩
  let γ (w : W) := (w,p w)
  let D := (ContinuousLinearMap.id ℝ W).prod (fderiv ℝ p 0)
  have hp' : HasFDerivAt p (fderiv ℝ p 0) 0 :=
    (hp.differentiableAt hn).hasFDerivAt
  have hD : HasFDerivAt γ D 0 := (hasFDerivAt_id (𝕜:=ℝ) (0:W)).prodMk hp'
  let G' := fderiv ℝ G (0,0)
  have hG' : HasFDerivAt G G' (γ 0) := by
    have hz : γ 0 = (0,0) := by simp [γ,hp0]
    rw [hz]
    exact (hG.differentiableAt hn).hasFDerivAt
  have hC : HasFDerivAt (G ∘ γ) (G'.comp D) 0 := hG'.comp 0 hD
  have hev : (fun _ : W => (0:B)) =ᶠ[𝓝 0] (G ∘ γ) := by
    filter_upwards [hgraph] with w hw
    exact hw.symm
  have hz := (hC.congr_of_eventuallyEq hev).fderiv
  have z : G'.comp D = 0 := hz.symm.trans (by simp)
  intro w
  exact DFunLike.congr_fun z w

end Sphere.Proofs.M504Work
