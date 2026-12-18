import SphereTasks.Part6
import SphereTasks.Part8C

/-! The linear restriction behind the dimension bound of M863.
The group-membership characterization is adapted from M854's source under
the project's CC BY-NC 4.0 license. No delivery module is imported. -/
noncomputable section
namespace Sphere.Proofs.M863Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

/-- The coefficient-to-point map, with the exact kernel used in the task. -/
def vertexMap (X : Points 7) : Vec 7 →ₗ[ℝ] E :=
  Fintype.linearCombination ℝ X

abbrev kernelSpace (X : Points 7) := (vertexMap X).ker

@[simp] lemma vertexMap_apply (X : Points 7) (z : Vec 7) :
    vertexMap X z = ∑ i, z i • X i := by
  rfl

lemma kernelSpace_set (X : Points 7) :
    (kernelSpace X : Set (Vec 7)) = kernelSet7 X := by
  ext z
  change vertexMap X z = 0 ↔ (∑ i, z i • X i) = 0
  rw [vertexMap_apply]

lemma vertexMap_surjective (X : Points 7) (hX : FullRank X) :
    Function.Surjective (vertexMap X) := by
  rw [← LinearMap.range_eq_top]
  change (Fintype.linearCombination ℝ X).range = ⊤
  rw [Fintype.range_linearCombination]
  exact hX

/-- A linear map of group coefficients into their simultaneous kernel pairings. -/
def compress (X : Points 7) :
    EdgeSpace 7 →ₗ[ℝ] (kernelSet7 X → kernelSet7 X → ℝ) where
  toFun a z w := edgeBilinear a z.val w.val
  map_add' a b := by
    funext z w
    change edgeBilinear (a+b) z.val w.val =
      edgeBilinear a z.val w.val + edgeBilinear b z.val w.val
    simp only [edgeBilinear, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    ring
  map_smul' k a := by
    funext z w
    change edgeBilinear (k • a) z.val w.val = k * edgeBilinear a z.val w.val
    simp only [edgeBilinear,Pi.smul_apply,smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    ring

def groupedCompression (X : Points 7) :
    edgeClasses X →ₗ[ℝ] (kernelSet7 X → kernelSet7 X → ℝ) :=
  (compress X).comp (edgeClasses X).subtype

lemma groupedCompression_apply (X : Points 7) (a : edgeClasses X) (z w : kernelSet7 X) :
    groupedCompression X a z w = edgeBilinear a.val z.val w.val := rfl

lemma groupedCompression_range (X : Points 7) :
    (groupedCompression X).range =
      Submodule.span ℝ {b : kernelSet7 X → kernelSet7 X → ℝ |
        ∃ a ∈ edgeClasses X, ∀ z w, b z w = edgeBilinear a z.val w.val} := by
  apply le_antisymm
  · intro b hb
    obtain ⟨a,rfl⟩ := LinearMap.mem_range.mp hb
    exact Submodule.subset_span ⟨a.val,a.property,fun _ _ => rfl⟩
  · apply Submodule.span_le.mpr
    rintro b ⟨a,ha,hb⟩
    refine LinearMap.mem_range.mpr ⟨⟨a,ha⟩,?_⟩
    funext z w
    exact (hb z w).symm

lemma mem_edgeClass_iff {n : ℕ} (X : Points n) (b : EdgeSpace n) :
    b ∈ edgeClasses X ↔ ∀ e f, gramEdges X e = gramEdges X f → b e = b f := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact fun _ _ _ => rfl
    | add x y _ _ hx hy =>
      intro e f eq
      simp only [Pi.add_apply,hx e f eq,hy e f eq]
    | smul k x _ hx =>
      intro e f eq
      simp only [Pi.smul_apply,hx e f eq]
  · exact fun h => Submodule.subset_span h

lemma gramEdges_mem_edgeClasses {n : ℕ} (X : Points n) : gramEdges X ∈ edgeClasses X :=
  (mem_edgeClass_iff X _).mpr (fun _ _ h => h)

lemma const_mem_edgeClasses {n : ℕ} (X : Points n) (c : ℝ) :
    (fun _ : ChordIndex n => c) ∈ edgeClasses X :=
  (mem_edgeClass_iff X _).mpr (fun _ _ _ => rfl)

lemma groupedCompression_finrank (X : Points 7) :
    Module.finrank ℝ (groupedCompression X).range =
      Module.finrank ℝ (edgeClasses X) - Module.finrank ℝ (groupedCompression X).ker := by
  have h := LinearMap.finrank_range_add_finrank_ker (groupedCompression X)
  omega

/-- Ordinary coordinate dot product on the coefficient space. -/
def coeffDot (z w : Vec 7) : ℝ := ∑ i, z i*w i

/-- Sum of coefficients, defining the three-dimensional hyperplane in the kernel. -/
def coeffSum : Vec 7 →ₗ[ℝ] ℝ where
  toFun z := ∑ i, z i
  map_add' z w := by
    change (∑ i, (z i + w i)) = _
    rw [Finset.sum_add_distrib]
  map_smul' k z := by
    change (∑ i, k*z i) = k*(∑ i, z i)
    rw [Finset.mul_sum]

abbrev kernelZeroSum (X : Points 7) := kernelSpace X ⊓ coeffSum.ker

end Sphere.Proofs.M863Work
