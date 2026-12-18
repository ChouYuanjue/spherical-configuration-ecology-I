import SphereWork.M863.EdgeMatrix
import Mathlib.Tactic.Linarith

/-! Tangent matrices are precisely the edge matrices whose restriction to the
point kernel vanishes.  The reverse direction uses a linear right inverse of
the point map and an explicit three-coordinate Riesz representative; no
choice of matrix inverse or Grassmann chart is assumed. -/
noncomputable section
namespace Sphere.Proofs.M863Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

def coeffBasis (i : Fin 7) : Vec 7 := fun j => if j=i then 1 else 0

lemma vertexMap_basis (X : Points 7) (i : Fin 7) : vertexMap X (coeffBasis i) = X i := by
  classical
  rw [vertexMap_apply]
  simp [coeffBasis, Finset.sum_ite_eq', ite_smul]

lemma matrixForm_basis (F : Fin 7 → Fin 7 → ℝ) (i j : Fin 7) :
    matrixForm F (coeffBasis i) (coeffBasis j) = F i j := by
  classical
  simp [matrixForm, coeffBasis, ite_mul, mul_ite, Finset.sum_ite_eq']

lemma matrixForm_add_left (F : Fin 7 → Fin 7 → ℝ) (a b c : Vec 7) :
    matrixForm F (a+b) c = matrixForm F a c + matrixForm F b c := by
  simp only [matrixForm,Pi.add_apply,add_mul,Finset.sum_add_distrib]

lemma matrixForm_sub_left (F : Fin 7 → Fin 7 → ℝ) (a b c : Vec 7) :
    matrixForm F (a-b) c = matrixForm F a c - matrixForm F b c := by
  simp only [matrixForm,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

lemma matrixForm_sub_right (F : Fin 7 → Fin 7 → ℝ) (a b c : Vec 7) :
    matrixForm F a (b-c) = matrixForm F a b - matrixForm F a c := by
  simp only [matrixForm,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

lemma matrixForm_smul_left (F : Fin 7 → Fin 7 → ℝ) (r : ℝ) (a b : Vec 7) :
    matrixForm F (r • a) b = r * matrixForm F a b := by
  simp only [matrixForm,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

lemma matrixForm_symm {F : Fin 7 → Fin 7 → ℝ} (hF : ∀ i j, F i j = F j i)
    (z w : Vec 7) : matrixForm F z w=matrixForm F w z := by
  unfold matrixForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hF j i]
  ring

def basis3 (i : Fin 3) : E := xyz (if i=0 then 1 else 0)
  (if i=1 then 1 else 0) (if i=2 then 1 else 0)

lemma coordinateExpansion3 (x : E) :
    x 0 • basis3 0 + x 1 • basis3 1 + x 2 • basis3 2 = x := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [basis3,xyz]

lemma innerCoordinates3 (x y : E) :
    ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero,add_zero,RCLike.inner_apply,conj_trivial]
  change y 0*x 0+(y 1*x 1+y 2*x 2)=_
  ring

private lemma coordinateForm (F : Fin 7 → Fin 7 → ℝ) (G : E →ₗ[ℝ] Vec 7)
    (x : E) (z : Vec 7) :
    matrixForm F (G x) z =
      x 0 * matrixForm F (G (basis3 0)) z +
      x 1 * matrixForm F (G (basis3 1)) z +
      x 2 * matrixForm F (G (basis3 2)) z := by
  calc
    _ = matrixForm F (G (x 0 • basis3 0 + x 1 • basis3 1 + x 2 • basis3 2)) z :=
      congrArg (fun y : E => matrixForm F (G y) z) (coordinateExpansion3 x).symm
    _ = _ := by simp only [map_add,map_smul,matrixForm_add_left,matrixForm_smul_left]

lemma edgeVelocity_compress_zero (X v : Points 7) (hv : Tangent X v) :
    compress X (edgeVelocity X v) = 0 := by
  have hsym (i j : Fin 7) : edgeD X v i j=edgeD X v j i := by
    unfold edgeD
    rw [real_inner_comm (v j) (X i),real_inner_comm (X j) (v i),add_comm]
  have hd (i : Fin 7) : edgeD X v i i=0 := by
    unfold edgeD
    rw [real_inner_comm (X i) (v i), hv i, zero_add]
  funext z w
  have hz : ∑ i, z.val i • X i = 0 := z.property
  have hw : ∑ i, w.val i • X i = 0 := w.property
  change edgeBilinear (fun e => edgeD X v e.val.1 e.val.2) z.val w.val=0
  rw [edgeBilinear_of_matrix _ hsym hd]
  simp only [edgeD,mul_add,Finset.sum_add_distrib,matrixForm_of_dot,hz,hw,inner_zero_right,inner_zero_left,add_zero]

/-- A real symmetric zero-diagonal matrix is tangent if it vanishes on the
point kernel in both variables. A section of the point map yields the velocity. -/
lemma matrix_tangent_of_kernel_zero (X : Points 7) (hX : FullRank X)
    (F : Fin 7 → Fin 7 → ℝ) (hF : ∀ i j, F i j=F j i) (hD : ∀ i, F i i=0)
    (hk : ∀ z w, vertexMap X z=0 → vertexMap X w=0 → matrixForm F z w=0) :
    ∃ v : Points 7, Tangent X v ∧ ∀ i j, edgeD X v i j=F i j := by
  obtain ⟨G,hG⟩ := LinearMap.exists_rightInverse_of_surjective (vertexMap X)
    (LinearMap.range_eq_top.mpr (vertexMap_surjective X hX))
  have hGX (x : E) : vertexMap X (G x)=x := LinearMap.congr_fun hG x
  let r (i : Fin 7) := G (X i)
  let h (i : Fin 7) (u : E) : ℝ :=
    matrixForm F (G u) (coeffBasis i) - matrixForm F (G u) (r i)/2
  let v (i : Fin 7) : E := xyz (h i (basis3 0)) (h i (basis3 1)) (h i (basis3 2))
  have hinner (x : E) (i : Fin 7) :
      ⟪x,v i⟫ = matrixForm F (G x) (coeffBasis i) - matrixForm F (G x) (r i)/2 := by
    rw [innerCoordinates3]
    change x 0*h i (basis3 0)+x 1*h i (basis3 1)+x 2*h i (basis3 2)=_
    rw [coordinateForm F G x (coeffBasis i), coordinateForm F G x (r i)]
    unfold h
    ring
  have hk' (i : Fin 7) : vertexMap X (coeffBasis i-r i)=0 := by
    rw [map_sub,vertexMap_basis]
    change X i - vertexMap X (G (X i)) = 0
    rw [hGX,sub_self]
  have hv (i j : Fin 7) : edgeD X v i j = F i j := by
    have hz := hk (coeffBasis i-r i) (coeffBasis j-r j) (hk' i) (hk' j)
    simp only [matrixForm_sub_left,matrixForm_sub_right,matrixForm_basis] at hz
    have hsym := matrixForm_symm hF (coeffBasis i) (r j)
    have hsym' := matrixForm_symm hF (r j) (r i)
    unfold edgeD
    rw [real_inner_comm (X j) (v i),hinner,hinner]
    change matrixForm F (r j) (coeffBasis i) - matrixForm F (r j) (r i)/2 +
        (matrixForm F (r i) (coeffBasis j) - matrixForm F (r i) (r j)/2) = F i j
    linarith only [hz,hsym,hsym']
  refine ⟨v,fun i => ?_,hv⟩
  have hh := hv i i
  rw [edgeD,real_inner_comm (X i) (v i),hD] at hh
  linarith only [hh]

lemma compress_ker_eq_gramTangent (X : Points 7) (hX : FullRank X) :
    (compress X).ker = gramTangent X := by
  apply le_antisymm
  · intro a ha
    have he : compress X a=0 := LinearMap.mem_ker.mp ha
    have h (z w : Vec 7) (hz : vertexMap X z=0) (hw : vertexMap X w=0) :
        matrixForm (edgeMatrix a) z w=0 := by
      rw [← edgeBilinear_matrixForm]
      have hz' : z ∈ kernelSet7 X := by
        change (∑ i, z i • X i)=0
        exact hz
      have hw' : w ∈ kernelSet7 X := by
        change (∑ i, w i • X i)=0
        exact hw
      exact congrFun (congrFun he ⟨z,hz'⟩) ⟨w,hw'⟩
    obtain ⟨v,hv,hvE⟩ :=
      matrix_tangent_of_kernel_zero X hX (edgeMatrix a) (edgeMatrix_symm a) (edgeMatrix_diag a) h
    refine Submodule.subset_span ⟨v,hv,?_⟩
    funext e
    change a e = edgeD X v e.val.1 e.val.2
    rw [hvE,edgeMatrix_edge]
  · unfold gramTangent
    apply Submodule.span_le.mpr
    rintro a ⟨v,hv,rfl⟩
    exact LinearMap.mem_ker.mpr (edgeVelocity_compress_zero X v hv)

lemma grouped_kernel_finrank (X : Points 7) (hX : FullRank X) :
    Module.finrank ℝ (groupedCompression X).ker = tangentRank7 X := by
  let K := (groupedCompression X).ker
  have hK (a : edgeClasses X) : a ∈ K ↔ a.val ∈ gramTangent X := by
    change (groupedCompression X a = 0) ↔ _
    change (compress X a.val=0) ↔ _
    rw [← compress_ker_eq_gramTangent X hX]
    rfl
  let L : K →ₗ[ℝ] blockIntersection X :=
    { toFun := fun a => ⟨a.val.val, ⟨(hK a.val).mp a.property,a.val.property⟩⟩
      map_add' := fun a b => Subtype.ext rfl
      map_smul' := fun a b => Subtype.ext rfl }
  have hL : Function.Bijective L := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun y : blockIntersection X => (y.val : EdgeSpace 7)) hab
    · intro a
      have ha : (a.val : EdgeSpace 7) ∈ gramTangent X ∧ a.val ∈ edgeClasses X := a.property
      let b : edgeClasses X := ⟨a.val,ha.2⟩
      exact ⟨⟨b,(hK b).mpr ha.1⟩,Subtype.ext rfl⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq

lemma compression_dimension_formula (X : Points 7) (hX : FullRank X) :
    Module.finrank ℝ (Submodule.span ℝ {b : kernelSet7 X → kernelSet7 X → ℝ |
      ∃ a ∈ edgeClasses X, ∀ z w, b z w = edgeBilinear a z.val w.val}) =
      blockRank7 X := by
  rw [← groupedCompression_range,groupedCompression_finrank,grouped_kernel_finrank X hX]
  rfl

end Sphere.Proofs.M863Work
