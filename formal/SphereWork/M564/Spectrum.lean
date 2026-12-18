/- Adapted from SphereProofs/M719.lean by @ChouYuanjue (PR #640),
   02a29dbc513ca5f5d96a58df460c50de93a60bad, CC BY-NC 4.0. -/
import SphereTasks.Part2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

lemma spectrum_reg {f : ℝ → ℝ} (hf : Spectrum f) : ContDiffOn ℝ 2 f (Set.Iio 1) := by
  obtain ⟨V,hV,c,he⟩ := hf
  have hV2 : ContDiffOn ℝ 2 V (Set.Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
      ⟨fun x hx => (hV.2 0 x hx).1.differentiableWithinAt, by simp, ?_⟩
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
      ⟨?_, by simp, contDiffOn_zero.mpr ?_⟩
    · intro x hx
      simpa [iteratedDeriv_one] using (hV.2 1 x hx).1.differentiableWithinAt (s := Set.Ioi 0)
    · intro x hx
      simpa [iteratedDeriv_succ] using (hV.2 2 x hx).1.continuousAt.continuousWithinAt
        (s := Set.Ioi 0)
  have hd : ContDiffOn ℝ 2 (fun x : ℝ => 2-2*x) (Set.Iio 1) := by fun_prop
  have maps : Set.MapsTo (fun x : ℝ => 2-2*x) (Set.Iio 1) (Set.Ioi 0) := by
    intro x hx
    change x < 1 at hx
    change 0 < 2-2*x
    linarith
  exact ((hV2.comp hd maps).add (contDiffOn_const (c := c))).congr he

end Sphere.Proofs.M564Work
