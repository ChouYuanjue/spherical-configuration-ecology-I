import SphereWork.M858.Compression
import Mathlib.Tactic.Ring

/-! Symmetric zero-diagonal edge matrices and their kernel restrictions.
The exchange of unordered and ordered sums is adapted from accepted M862
(Runcheng Zhang, f626131), CC BY-NC 4.0. -/
noncomputable section
namespace Sphere.Proofs.M858Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private theorem edge_sum {n : ℕ} (g : Fin n → Fin n → ℝ) :
    (∑ e : ChordIndex n, g e.val.1 e.val.2) =
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
  let p := fun e : Fin n × Fin n => e.1 < e.2
  have h := Finset.sum_subtype (p:=p) (F:=inferInstanceAs (Fintype (ChordIndex n)))
    (Finset.univ.filter p) (by intro e; simp) (fun e => g e.1 e.2)
  rw [← h,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Finset.sum_filter]

theorem edgeBilinear_of_matrix (F : Fin 7 → Fin 7 → ℝ) (hf : ∀ i j, F i j = F j i)
    (h0 : ∀ i, F i i = 0) (z w : Vec 7) :
    edgeBilinear (fun e => F e.val.1 e.val.2) z w =
      ∑ i, ∑ j, z i * w j * F i j := by
  let p := fun i j => if i < j then z i*w j*F i j else 0
  let q := fun i j => if i < j then z j*w i*F i j else 0
  have he (i j) : z i*w j*F i j = p i j + q j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [p,q,h,h.not_gt]
    · simp [p,q,h0]
    · simp [p,q,h,h.not_gt,hf j i]
  have hh : ∑ i, ∑ j, z i*w j*F i j = ∑ i, ∑ j, (p i j+q j i) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he _ _
  simp only [Finset.sum_add_distrib] at hh
  rw [Finset.sum_comm (f:=fun i j => q j i),← Finset.sum_add_distrib] at hh
  unfold edgeBilinear
  rw [edge_sum (fun i j => F i j*(z i*w j+z j*w i)),hh]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold p q
  split <;> ring

theorem matrixForm_of_dot (A B : Points 7) (z w : Vec 7) :
    (∑ i, ∑ j, z i*w j*⟪A i,B j⟫) = ⟪∑ i, z i • A i,∑ i, w i • B i⟫ := by
  rw [sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm]

/-- A symmetric matrix with the given off-diagonal unordered edge entries. -/
def edgeMatrix (a : EdgeSpace 7) (i j : Fin 7) : ℝ :=
  if h : i < j then a ⟨(i,j),h⟩ else if h : j < i then a ⟨(j,i),h⟩ else 0

lemma edgeMatrix_diag (a : EdgeSpace 7) (i : Fin 7) : edgeMatrix a i i = 0 := by
  simp [edgeMatrix]

lemma edgeMatrix_symm (a : EdgeSpace 7) (i j : Fin 7) :
    edgeMatrix a i j = edgeMatrix a j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [edgeMatrix,h,h.not_gt]
  · rfl
  · simp [edgeMatrix,h,h.not_gt]

lemma edgeMatrix_upper (a : EdgeSpace 7) {i j : Fin 7} (h : i<j) :
    edgeMatrix a i j = a ⟨(i,j),h⟩ := by simp [edgeMatrix,h]

lemma edgeMatrix_edge (a : EdgeSpace 7) (e : ChordIndex 7) :
    edgeMatrix a e.val.1 e.val.2 = a e := by
  rw [edgeMatrix_upper a e.property]

def matrixForm (F : Fin 7 → Fin 7 → ℝ) (z w : Vec 7) : ℝ :=
  ∑ i, ∑ j, z i*w j*F i j

lemma edgeBilinear_matrixForm (a : EdgeSpace 7) (z w : Vec 7) :
    edgeBilinear a z w = matrixForm (edgeMatrix a) z w := by
  simpa only [edgeMatrix_edge,matrixForm] using
    edgeBilinear_of_matrix (edgeMatrix a) (edgeMatrix_symm a) (edgeMatrix_diag a) z w

def identityEntries (i j : Fin 7) : ℝ := if i = j then 1 else 0

@[simp] lemma matrixForm_identity (z w : Vec 7) :
    matrixForm identityEntries z w = coeffDot z w := by
  classical
  unfold matrixForm coeffDot identityEntries
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]

lemma matrixForm_sub (A B : Fin 7 → Fin 7 → ℝ) (z w : Vec 7) :
    matrixForm (fun i j => A i j-B i j) z w = matrixForm A z w - matrixForm B z w := by
  simp only [matrixForm,mul_sub,Finset.sum_sub_distrib]

lemma matrixForm_const_one (z w : Vec 7) :
    matrixForm (fun _ _ => 1) z w = coeffSum z * coeffSum w := by
  change (∑ i, ∑ j, z i*w j*1) = (∑ i, z i)*(∑ j, w j)
  simp only [mul_one,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

lemma edgeMatrix_const_one (i j : Fin 7) :
    edgeMatrix (fun _ => 1) i j = 1-identityEntries i j := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [edgeMatrix,identityEntries,h,h.ne]
  · simp [edgeMatrix,identityEntries]
  · simp [edgeMatrix,identityEntries,h,h.not_gt,h.ne']

lemma edgeMatrix_gram (X : Points 7) (hX : Configuration X) (i j : Fin 7) :
    edgeMatrix (gramEdges X) i j = ⟪X i,X j⟫-identityEntries i j := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [edgeMatrix,identityEntries,gramEdges,h,h.ne]
  · simp [edgeMatrix,identityEntries,real_inner_self_eq_norm_sq,hX.2]
  · simp [edgeMatrix,identityEntries,gramEdges,h,h.not_gt,h.ne',real_inner_comm (X i) (X j)]

def metricRestriction (X : Points 7) : kernelSet7 X → kernelSet7 X → ℝ :=
  fun z w => coeffDot z.val w.val

def massRestriction (X : Points 7) : kernelSet7 X → kernelSet7 X → ℝ :=
  fun z w => coeffSum z.val*coeffSum w.val

lemma compress_gram (X : Points 7) (hX : Configuration X) :
    compress X (gramEdges X) = -metricRestriction X := by
  funext z w
  have z0 : ∑ i, z.val i • X i = 0 := z.property
  have w0 : ∑ i, w.val i • X i = 0 := w.property
  change edgeBilinear (gramEdges X) z.val w.val = -coeffDot z.val w.val
  rw [edgeBilinear_matrixForm,
    show edgeMatrix (gramEdges X) = (fun i j => ⟪X i,X j⟫-identityEntries i j) from
      funext (fun i => funext (edgeMatrix_gram X hX i)),
    matrixForm_sub,matrixForm_identity]
  unfold matrixForm
  rw [matrixForm_of_dot X X z.val w.val,z0,w0]
  simp

lemma compress_one (X : Points 7) :
    compress X (fun _ => 1) = massRestriction X - metricRestriction X := by
  funext z w
  change edgeBilinear (fun _ => 1) z.val w.val =
    coeffSum z.val*coeffSum w.val - coeffDot z.val w.val
  rw [edgeBilinear_matrixForm,
    show edgeMatrix (fun _ => 1) = (fun i j => 1-identityEntries i j) from
      funext (fun i => funext (edgeMatrix_const_one i)),
    matrixForm_sub,matrixForm_const_one,matrixForm_identity]

lemma metric_mem_groupedRange (X : Points 7) (hX : Configuration X) :
    metricRestriction X ∈ (groupedCompression X).range := by
  refine LinearMap.mem_range.mpr ⟨-⟨gramEdges X,gramEdges_mem_edgeClasses X⟩,?_⟩
  rw [map_neg]
  change -compress X (gramEdges X) = metricRestriction X
  rw [compress_gram X hX,neg_neg]

lemma mass_mem_groupedRange (X : Points 7) (hX : Configuration X) :
    massRestriction X ∈ (groupedCompression X).range := by
  have h1 : massRestriction X - metricRestriction X ∈ (groupedCompression X).range := by
    refine LinearMap.mem_range.mpr ⟨⟨(fun _ => 1),const_mem_edgeClasses X 1⟩,?_⟩
    exact compress_one X
  have hm := (groupedCompression X).range.add_mem h1 (metric_mem_groupedRange X hX)
  simpa only [sub_add_cancel] using hm

end Sphere.Proofs.M858Work
