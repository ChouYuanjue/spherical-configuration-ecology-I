import SphereWork.M324.RefBounds

noncomputable section
namespace Sphere.Proofs.M324Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

private lemma band_eq {r : ℤ} {x y : ℝ} (h : Band r x) (he : x = y) : Band r y :=
  he ▸ h

set_option maxHeartbeats 900000 in
private lemma inspect (A B M U Z : ℝ) (h : Bands A B M U Z)
    (i j : Vertex) (hij : i < j) :
    ∃ r : ℤ, (i,j,r) ∈ targets ∧ Band r ⟪seven A B M U Z i, seven A B M U Z j⟫ := by
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · refine ⟨790276231128990, by decide +kernel, band_eq h.v0 ?_⟩
    simp [seven, xyz_dot]
  · refine ⟨-249073042974882, by decide +kernel, band_eq h.v1 ?_⟩
    simp [seven, xyz_dot]
    ring
  · refine ⟨-270701822747184, by decide +kernel, band_eq h.v2 ?_⟩
    simp [seven, xyz_dot]
  · refine ⟨500100228670129, by decide +kernel, band_eq h.v3 ?_⟩
    simp [seven, xyz_dot]
    ring
  · refine ⟨-270701822747184, by decide +kernel, band_eq h.v2 ?_⟩
    simp [seven, xyz_dot]
  · refine ⟨500100228670129, by decide +kernel, band_eq h.v3 ?_⟩
    simp [seven, xyz_dot]
    ring
  · refine ⟨790276231128990, by decide +kernel, band_eq h.v0 ?_⟩
    simp [seven, xyz_dot]
  · refine ⟨-145138115564495, by decide +kernel, band_eq h.v4 ?_⟩
    simp [seven, xyz_dot]
  · refine ⟨-145138115564495, by decide +kernel, band_eq h.v4 ?_⟩
    simp [seven, xyz_dot]
  · refine ⟨-145138115564495, by decide +kernel, band_eq h.v4 ?_⟩
    simp [seven, xyz_dot]
  · refine ⟨-145138115564495, by decide +kernel, band_eq h.v4 ?_⟩
    simp [seven, xyz_dot]
  · refine ⟨500100228670129, by decide +kernel, band_eq h.v3 ?_⟩
    simp [seven, xyz_dot]
    ring
  · refine ⟨-270701822747184, by decide +kernel, band_eq h.v2 ?_⟩
    simp [seven, xyz_dot]
  · refine ⟨500100228670129, by decide +kernel, band_eq h.v3 ?_⟩
    simp [seven, xyz_dot]
    ring
  · refine ⟨-270701822747184, by decide +kernel, band_eq h.v2 ?_⟩
    simp [seven, xyz_dot]
  · refine ⟨957869854820775, by decide +kernel, band_eq h.v5 ?_⟩
    simp [seven, xyz_dot]
    ring
  · refine ⟨166666666666667, by decide +kernel, band_eq h.v6 ?_⟩
    simp [seven, xyz_dot]
    ring
  · refine ⟨-208796811845892, by decide +kernel, band_eq h.v7 ?_⟩
    simp [seven, xyz_dot]
    ring
  · refine ⟨-208796811845892, by decide +kernel, band_eq h.v7 ?_⟩
    simp [seven, xyz_dot]
    ring
  · refine ⟨166666666666667, by decide +kernel, band_eq h.v6 ?_⟩
    simp [seven, xyz_dot]
    ring
  · refine ⟨957869854820775, by decide +kernel, band_eq h.v5 ?_⟩
    simp [seven, xyz_dot]
    ring

lemma ref_close (hM320 : M320) (i j : Vertex) (hij : i < j) :
    ∃ r : ℤ, (i,j,r) ∈ targets ∧
      |(r : ℝ) / scale + dGram reference7 (refPerm i) (refPerm j)| ≤ 1/1000 := by
  simp only [dGram, perm_seven]
  exact inspect _ _ _ _ _ (ready hM320) i j hij

end Sphere.Proofs.M324Work
