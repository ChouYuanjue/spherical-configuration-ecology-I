import SphereWork.M864.Setup
import SphereWork.M864.KernelGeometry
import SphereWork.M864.EdgeAction
import SphereWork.M864.EdgeMatrix
import SphereWork.M864.TwoForm
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Restriction of compressed forms to the zero-mass hyperplane `K₀`. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

lemma mem_kernelSet_of_mem_kernelSpace {X : Points 7} {z : Vec 7}
    (hz : z ∈ kernelSpace X) : z ∈ kernelSet7 X := by
  change z ∈ (kernelSpace X : Set (Vec 7)) at hz
  rwa [kernelSpace_set] at hz

/-- Restriction of a bilinear form on the point kernel to the zero-mass hyperplane. -/
def restrictK (X : Points 7) :
    (kernelSet7 X → kernelSet7 X → ℝ) →ₗ[ℝ]
      (kernelZeroSum X → kernelZeroSum X → ℝ) where
  toFun b z w := b ⟨z.val, mem_kernelSet_of_mem_kernelSpace z.property.1⟩
    ⟨w.val, mem_kernelSet_of_mem_kernelSpace w.property.1⟩
  map_add' b c := by funext z w; rfl
  map_smul' r b := by funext z w; rfl

/-- Image of all grouped edge forms restricted to the three-dimensional
zero-mass slice. -/
def sliceForms (X : Points 7) : Submodule ℝ (kernelZeroSum X → kernelZeroSum X → ℝ) :=
  Submodule.map (restrictK X) (groupedCompression X).range

lemma mem_sliceForms_iff (X : Points 7) (b : kernelZeroSum X → kernelZeroSum X → ℝ) :
    b ∈ sliceForms X ↔ ∃ a ∈ edgeClasses X, restrictK X (compress X a) = b := by
  constructor
  · rintro ⟨c,hc,hcb⟩
    obtain ⟨a,ha,rfl⟩ := LinearMap.mem_range.mp hc
    refine ⟨a.val,a.property,?_⟩
    exact hcb
  · rintro ⟨a,ha,rfl⟩
    exact ⟨compress X a, LinearMap.mem_range.mpr ⟨⟨a,ha⟩,rfl⟩,rfl⟩

lemma coeffSum_eq_zero_of_mem_kernelZeroSum {X : Points 7} {z : kernelZeroSum X} :
    coeffSum z.val = 0 := by
  simpa using z.property.2

lemma edgeDelta_compress_resEdge_zero (X : Points 7) (hX : Configuration X) :
    restrictK X (compress X (edgeDelta X)) = 0 := by
  funext z w
  rw [compress_delta X hX]
  simp only [restrictK, LinearMap.coe_mk, AddHom.coe_mk, massRestriction, Pi.zero_apply]
  rw [coeffSum_eq_zero_of_mem_kernelZeroSum (X:=X) (z:=z), zero_mul]

lemma massRestriction_mem_kernel_restrictK (X : Points 7) :
    massRestriction X ∈ LinearMap.ker (restrictK X) := by
  rw [LinearMap.mem_ker]
  funext z w
  simp only [restrictK, LinearMap.coe_mk, AddHom.coe_mk, massRestriction, Pi.zero_apply]
  rw [coeffSum_eq_zero_of_mem_kernelZeroSum (X:=X) (z:=z), zero_mul]

lemma massRestriction_ne_zero (hM855 : M855) (X : Points 7) (hsmall : smallSeven X) :
    massRestriction X ≠ 0 := by
  have hX := fullRank_of_small hM855 X hsmall
  obtain ⟨w,hwK,hm⟩ := mass_nonzero_on_kernel X hsmall hX
  have hw7 : w ∈ kernelSet7 X := by rwa [← kernelSpace_set]
  intro h0
  have h := congrFun (congrFun h0 ⟨w,hw7⟩) ⟨w,hw7⟩
  simp only [massRestriction, Pi.zero_apply] at h
  exact (mul_ne_zero hm hm) h

lemma sliceForms_finrank_le_two (hM855 : M855) (hM863 : M863) (X : Points 7)
    (hsmall : smallSeven X) (hp : persistentAt X) (hbr : blockRank7 X = 3) :
    Module.finrank ℝ (sliceForms X) ≤ 2 := by
  have hH3 : Module.finrank ℝ (groupedCompression X).range = 3 := by
    have h := (hM863 X hsmall hp).1
    rw [← groupedCompression_range] at h
    rw [h, hbr]
  let H := (groupedCompression X).range
  let R : H →ₗ[ℝ] (kernelZeroSum X → kernelZeroSum X → ℝ) :=
    (restrictK X).domRestrict H
  have hrange : R.range = sliceForms X := by
    ext b
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨c,c.property,rfl⟩
    · rintro ⟨c,hc,rfl⟩
      exact ⟨⟨c,hc⟩,rfl⟩
  have hmassH : massRestriction X ∈ H := mass_mem_groupedRange X hsmall.1
  have hmassker : (⟨massRestriction X, hmassH⟩ : H) ∈ R.ker := by
    rw [LinearMap.mem_ker]
    exact massRestriction_mem_kernel_restrictK X
  have hmassne : massRestriction X ≠ 0 := massRestriction_ne_zero hM855 X hsmall
  let x0 : H := ⟨massRestriction X, hmassH⟩
  have hx0 : x0 ≠ 0 := by
    intro h
    apply hmassne
    exact congrArg Subtype.val h
  have hker : 1 ≤ Module.finrank ℝ R.ker := by
    have hle : Submodule.span ℝ ({x0} : Set H) ≤ R.ker := by
      rw [Submodule.span_le]
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact hmassker
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({x0} : Set H)) = 1 := by
      simpa using (finrank_span_singleton (K:=ℝ) (V:=H) (v:=x0) hx0)
    calc 1 = Module.finrank ℝ (Submodule.span ℝ ({x0} : Set H)) := h1.symm
      _ ≤ Module.finrank ℝ R.ker := Submodule.finrank_mono hle
  have hrank := LinearMap.finrank_range_add_finrank_ker R
  rw [hrange] at hrank
  change Module.finrank ℝ H = 3 at hH3
  rw [hH3] at hrank
  omega

/-- The metric form `coeffDot` on the zero-mass slice. -/
def metricForm (X : Points 7) : kernelZeroSum X → kernelZeroSum X → ℝ :=
  fun z w => coeffDot z.val w.val

lemma metricForm_mem_sliceForms (X : Points 7) (hX : Configuration X) :
    metricForm X ∈ sliceForms X := by
  rw [mem_sliceForms_iff]
  refine ⟨-gramEdges X, (edgeClasses X).neg_mem (gramEdges_mem_edgeClasses X), ?_⟩
  have hcomp : compress X (-gramEdges X) = metricRestriction X := by
    rw [map_neg, compress_gram X hX, neg_neg]
  rw [hcomp]
  funext z w
  rfl

lemma metricForm_ne_zero (hM855 : M855) (X : Points 7) (hsmall : smallSeven X) :
    metricForm X ≠ 0 := by
  have hX := fullRank_of_small hM855 X hsmall
  obtain ⟨w,hwK,hm⟩ := mass_nonzero_on_kernel X hsmall hX
  have hdim := zeroSum_finrank_three X hX ⟨w,hwK,hm⟩
  have hpos : 0 < Module.finrank ℝ (kernelZeroSum X) := by rw [hdim]; norm_num
  obtain ⟨z,hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  intro h0
  have h := congrFun (congrFun h0 z) z
  have hz0 : coeffDot z.val z.val = 0 := h
  exact hz (Subtype.ext (coeffDot_eq_zero hz0))

lemma metricForm_positive {X : Points 7} (z : kernelZeroSum X) :
    0 ≤ metricForm X z z := by
  unfold metricForm
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (z.val i))

lemma metricForm_eq_zero_iff {X : Points 7} (z : kernelZeroSum X) :
    metricForm X z z = 0 ↔ z = 0 := by
  constructor
  · intro h
    exact Subtype.ext (coeffDot_eq_zero h)
  · intro h; subst h; simp [metricForm, coeffDot]

end Sphere.Proofs.M864Work
