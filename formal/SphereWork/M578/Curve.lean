import SphereWork.M578.Direction
import SphereWork.M578.Energy
import Mathlib.Analysis.Convex.Deriv

noncomputable section
namespace Sphere.Proofs.M578Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

private lemma energy_continuous (s : ℝ) :
    Continuous (fun X : Points 8 => Energy (dot (thresholdPot s)) X) := by
  have hf : Continuous (fun t => thresholdPot s t) := by
    by_cases hs : s = 0 <;> simp [thresholdPot,hs] <;> fun_prop
  unfold Energy dot
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
    hf.comp ((continuous_apply i).inner (continuous_apply j))))

private lemma symm_min {r θ : ℝ} {f : ℝ → ℝ} (h : StrictConvexOn ℝ (Ioo (-r) r) f)
    (ht : θ ∈ Ioo (-r) r) (hn : -θ ∈ Ioo (-r) r) (he : f θ = f (-θ))
    (hm : f θ ≤ f 0) : θ = 0 := by
  by_contra hnz
  have ne : θ ≠ -θ := by intro e; apply hnz; linarith
  have hc := h.2 ht hn ne (show (0:ℝ) < 1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show (1:ℝ)/2 * θ + 1/2 * -θ = 0 by ring] at hc
  linarith

def OnContactCurve (γ : ℝ → Points 8) (s q θ : ℝ) : Prop :=
  centerCap q (γ θ) ∧ allCubeContacts (γ θ) q ∧
    (∃ ρ : ℝ, 0 < ρ ∧ cubeD (γ θ) = ρ • direction θ) ∧
    0 < iteratedDeriv 2 (fun t => Energy (dot (thresholdPot s)) (γ t)) θ

/-- Positive curvature precludes a nonzero minimizing angle, since both
reflected points have the same energy and their midpoint angle is zero. -/
lemma minimum_at_zero {γ : ℝ → Points 8} {s r θ : ℝ}
    (hc : ContDiffOn ℝ 2 γ (Ioo (-r) r))
    (hg : ∀ t ∈ Ioo (-r) r, OnContactCurve γ s q t)
    (hm : centerCapMin s q X) (ht : θ ∈ Ioo (-r) r)
    (hx : shape X = shape (γ θ)) : shape X = shape (γ 0) := by
  let f := fun t => Energy (dot (thresholdPot s)) (γ t)
  have cv : StrictConvexOn ℝ (Ioo (-r) r) f := by
    refine strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
      ((energy_continuous s).comp_continuousOn hc.continuousOn) ?_
    intro t h
    rw [← iteratedDeriv_eq_iterate]
    exact (hg t h).2.2.2
  have hn : -θ ∈ Ioo (-r) r := by
    obtain ⟨h₁,h₂⟩ := ht
    exact ⟨by linarith,by linarith⟩
  have hs : f θ = f (-θ) := by
    obtain ⟨a,b,⟨ρ,hρ,d⟩,_⟩ := hg θ ht
    obtain ⟨a',b',⟨τ,hτ,d'⟩,_⟩ := hg (-θ) hn
    exact energy_shape _ (shape_neg a.1.2 a'.1.2 b b' hρ hτ d d')
  have h₀ : (0:ℝ) ∈ Ioo (-r) r := by
    obtain ⟨h₁,h₂⟩ := ht
    exact ⟨by linarith,by linarith⟩
  have hmin : f θ ≤ f 0 :=
    (energy_shape (thresholdPot s) hx).symm.trans_le (hm.2 _ (hg 0 h₀).1)
  rwa [symm_min cv ht hn hs hmin] at hx

end Sphere.Proofs.M578Work
