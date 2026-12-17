import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part7
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Sphere.Proofs
open Sphere.Tasks

namespace M719Work

/-- Only the smoothness on the collision-free half-line is needed. -/
private lemma smooth {f : ℝ → ℝ} (hf : Spectrum f) : ContDiffOn ℝ 2 f (Set.Iio 1) := by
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

private lemma sqMin_lt : sqMin < 0.265 := by
  have h : (1.4 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [sqMin, div_lt_iff₀ (by positivity)]
  linarith

end M719Work

theorem verifiedM719 (hM126 : M126) (hM415 : M415) (hM426 : M426) (hM211 : M211) : M719 := by
  intro f X hf hmin hm hbad
  have hr := (hM211.2 8 X).mpr ⟨f,hf,hmin⟩
  obtain ⟨h1,h2,h3⟩ := hM415.2 X hr
  rw [show (0.530 : ℝ) = 0.53 by norm_num] at h1
  refine ⟨⟨h1,?_⟩,?_,?_⟩
  · intro F hF
    exact ⟨fun h => by simpa only [Nat.cast_ofNat,dGram] using h2 F h hF,
           fun h => by simpa only [Nat.cast_ofNat,dGram] using h3 F h hF⟩
  · intro v hv _
    exact (hM126 8 f X (M719Work.smooth hf) hmin).1 v hv
  · rintro ⟨l,hl,hu,hcomp⟩
    exact (hM426 X mirrorNormal hmin.1 ⟨hm,hbad⟩).2 l
      (M719Work.sqMin_lt.trans_le hl) hu hcomp hr

end Sphere.Proofs
