import SphereTasks.Part4
import SphereWork.M452.Shape
import SphereWork.M452.Stationary
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Proofs
namespace M452Aux
open Sphere.Tasks

lemma contDiffOn_two_of_spectrum {f : ℝ → ℝ} (hf : Spectrum f) :
    ContDiffOn ℝ 2 f (Set.Iio (1:ℝ)) := by
  rcases hf with ⟨V, hV, c, hfc⟩
  have hVdiff : ∀ m : ℕ, DifferentiableOn ℝ (iteratedDeriv m V) (Set.Ioi (0:ℝ)) := by
    intro m x hx
    exact (hV.2 m x hx).1.differentiableWithinAt
  have hVcont : ∀ m : ℕ, ContinuousOn (iteratedDeriv m V) (Set.Ioi (0:ℝ)) :=
    fun m => (hVdiff m).continuousOn
  have hVcd : ContDiffOn ℝ 2 V (Set.Ioi (0:ℝ)) := by
    apply (contDiffOn_iff_continuousOn_differentiableOn_deriv (n := (2 : ℕ∞))
      (uniqueDiffOn_Ioi 0)).mpr
    constructor
    · intro m hm
      have heq : Set.EqOn (iteratedDerivWithin m V (Set.Ioi (0:ℝ)))
          (iteratedDeriv m V) (Set.Ioi (0:ℝ)) :=
        fun x hx => (iteratedDerivWithin_of_isOpen isOpen_Ioi) hx
      exact (hVcont m).congr heq
    · intro m hm
      have heq : Set.EqOn (iteratedDerivWithin m V (Set.Ioi (0:ℝ)))
          (iteratedDeriv m V) (Set.Ioi (0:ℝ)) :=
        fun x hx => (iteratedDerivWithin_of_isOpen isOpen_Ioi) hx
      exact (hVdiff m).congr heq
  have haff : ContDiffOn ℝ 2 (fun t : ℝ => 2 - 2 * t) (Set.Iio (1:ℝ)) := by fun_prop
  have hmap : Set.MapsTo (fun t : ℝ => 2 - 2 * t) (Set.Iio (1:ℝ)) (Set.Ioi (0:ℝ)) := by
    intro t ht
    simp only [Set.mem_Iio] at ht
    simp only [Set.mem_Ioi]
    linarith
  have hcomp : ContDiffOn ℝ 2 (fun t : ℝ => V (2 - 2 * t)) (Set.Iio (1:ℝ)) :=
    hVcd.comp haff hmap
  have heq : Set.EqOn f (fun t : ℝ => V (2 - 2 * t) + c) (Set.Iio (1:ℝ)) := by
    intro t ht
    exact hfc t ht
  exact (hcomp.add contDiffOn_const).congr heq

lemma cd_comp_spectrum {f : ℝ → ℝ} (hf : Spectrum f) {g : ℝ → ℝ} {D : Set ℝ}
    (hg : ContDiffOn ℝ 2 g D) (hgt : ∀ t ∈ D, g t < 1) :
    ContDiffOn ℝ 2 (fun t => f (g t)) D :=
  (contDiffOn_two_of_spectrum hf).comp hg (fun t ht => by
    simpa [Set.mem_Iio] using hgt t ht)

set_option maxHeartbeats 800000 in
lemma contDiffOn_two_ringEnergy_line {f : ℝ → ℝ} (hf : Spectrum f)
    {a b u v : ℝ}
    (ha : 0.21 ≤ a ∧ a ≤ 0.31) (hb : 0.58 ≤ b ∧ b ≤ 0.69)
    (hu : |u| ≤ 0.1) (hv : |v| ≤ 0.11) :
    ContDiffOn ℝ 2 (fun t => ringEnergy f (a + t * u) (-(b + t * v))) (Set.Icc (-1:ℝ) 2) := by
  let D : Set ℝ := Set.Icc (-1:ℝ) 2
  let x : ℝ → ℝ := fun t => a + t * u
  let y : ℝ → ℝ := fun t => -(b + t * v)
  have huB := abs_le.mp hu
  have hvB := abs_le.mp hv
  have hx_bounds : ∀ t ∈ D, -1 < x t ∧ x t < 1 := by
    intro t ht
    simp only [D, Set.mem_Icc] at ht
    simp only [x]
    constructor <;> nlinarith
  have hy_bounds : ∀ t ∈ D, -1 < y t ∧ y t < 1 := by
    intro t ht
    simp only [D, Set.mem_Icc] at ht
    simp only [y]
    constructor <;> nlinarith
  have hxcd : ContDiffOn ℝ 2 x D := by fun_prop
  have hycd : ContDiffOn ℝ 2 y D := by fun_prop
  have hx2 : ContDiffOn ℝ 2 (fun t => x t ^ 2) D := hxcd.pow 2
  have hy2 : ContDiffOn ℝ 2 (fun t => y t ^ 2) D := hycd.pow 2
  have h1x : ContDiffOn ℝ 2 (fun t => 1 - x t ^ 2) D := contDiffOn_const.sub hx2
  have h1y : ContDiffOn ℝ 2 (fun t => 1 - y t ^ 2) D := contDiffOn_const.sub hy2
  have h1x_ne : ∀ t ∈ D, 1 - x t ^ 2 ≠ 0 := by
    intro t ht
    have := hx_bounds t ht
    nlinarith
  have h1y_ne : ∀ t ∈ D, 1 - y t ^ 2 ≠ 0 := by
    intro t ht
    have := hy_bounds t ht
    nlinarith
  have hrx : ContDiffOn ℝ 2 (fun t => Real.sqrt (1 - x t ^ 2)) D := h1x.sqrt h1x_ne
  have hry : ContDiffOn ℝ 2 (fun t => Real.sqrt (1 - y t ^ 2)) D := h1y.sqrt h1y_ne
  have hg3 : ContDiffOn ℝ 2 (fun t => (3 * x t ^ 2 - 1) / 2) D := by fun_prop
  have hg4 : ContDiffOn ℝ 2 (fun t => (3 * y t ^ 2 - 1) / 2) D := by fun_prop
  have hxy : ContDiffOn ℝ 2 (fun t => x t * y t) D := hxcd.mul hycd
  have hrr : ContDiffOn ℝ 2 (fun t => Real.sqrt (1 - x t ^ 2) * Real.sqrt (1 - y t ^ 2)) D :=
    hrx.mul hry
  have hg5 : ContDiffOn ℝ 2 (fun t => x t * y t +
      Real.sqrt (1 - x t ^ 2) * Real.sqrt (1 - y t ^ 2) / 2) D :=
    hxy.add (hrr.div_const 2)
  have hg6 : ContDiffOn ℝ 2 (fun t => x t * y t -
      Real.sqrt (1 - x t ^ 2) * Real.sqrt (1 - y t ^ 2)) D := hxy.sub hrr
  have hfx : ContDiffOn ℝ 2 (fun t => f (x t)) D :=
    cd_comp_spectrum hf hxcd (fun t ht => (hx_bounds t ht).2)
  have hfy : ContDiffOn ℝ 2 (fun t => f (y t)) D :=
    cd_comp_spectrum hf hycd (fun t ht => (hy_bounds t ht).2)
  have hfg3 : ContDiffOn ℝ 2 (fun t => f ((3 * x t ^ 2 - 1) / 2)) D := by
    apply cd_comp_spectrum hf hg3
    intro t ht
    have hx := hx_bounds t ht
    have hx2 : x t ^ 2 < 1 := by nlinarith
    nlinarith
  have hfg4 : ContDiffOn ℝ 2 (fun t => f ((3 * y t ^ 2 - 1) / 2)) D := by
    apply cd_comp_spectrum hf hg4
    intro t ht
    have hy := hy_bounds t ht
    have hy2 : y t ^ 2 < 1 := by nlinarith
    nlinarith
  have hfg5 : ContDiffOn ℝ 2 (fun t =>
      f (x t * y t + Real.sqrt (1 - x t ^ 2) * Real.sqrt (1 - y t ^ 2) / 2)) D := by
    apply cd_comp_spectrum hf hg5
    intro t ht
    obtain ⟨hxa,hxb⟩ := hx_bounds t ht
    obtain ⟨hya,hyb⟩ := hy_bounds t ht
    have := (M452Rect.inner_bounds (a := x t) (c := y t) (by rw [abs_lt]; exact ⟨hxa,hxb⟩)
      (by rw [abs_lt]; exact ⟨hya,hyb⟩)).2.2.2.2.1
    exact this
  have hfg6 : ContDiffOn ℝ 2 (fun t =>
      f (x t * y t - Real.sqrt (1 - x t ^ 2) * Real.sqrt (1 - y t ^ 2))) D := by
    apply cd_comp_spectrum hf hg6
    intro t ht
    obtain ⟨hxa,hxb⟩ := hx_bounds t ht
    obtain ⟨hya,hyb⟩ := hy_bounds t ht
    have := (M452Rect.inner_bounds (a := x t) (c := y t) (by rw [abs_lt]; exact ⟨hxa,hxb⟩)
      (by rw [abs_lt]; exact ⟨hya,hyb⟩)).2.2.2.2.2
    exact this
  have hsum : ContDiffOn ℝ 2 (fun t => 3 * (f (x t) + f (y t) +
      f ((3 * x t ^ 2 - 1) / 2) + f ((3 * y t ^ 2 - 1) / 2) +
      2 * f (x t * y t + Real.sqrt (1 - x t ^ 2) * Real.sqrt (1 - y t ^ 2) / 2) +
      f (x t * y t - Real.sqrt (1 - x t ^ 2) * Real.sqrt (1 - y t ^ 2)))) D := by
    have h2fg5 : ContDiffOn ℝ 2 (fun t => 2 * f (x t * y t + Real.sqrt (1 - x t ^ 2) * Real.sqrt (1 - y t ^ 2) / 2)) D :=
      contDiffOn_const.mul hfg5
    have hinner := ((((hfx.add hfy).add hfg3).add hfg4).add h2fg5).add hfg6
    exact contDiffOn_const.mul hinner
  refine hsum.congr ?_
  intro t ht
  simp only [ringEnergy, x, y]

end M452Aux
end Sphere.Proofs
