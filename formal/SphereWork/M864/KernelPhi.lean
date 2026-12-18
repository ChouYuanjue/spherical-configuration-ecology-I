import SphereWork.M864.AffineEval
import SphereWork.M864.Setup
import SphereWork.M864.TangentKernel
import SphereWork.M864.SliceForms
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The kernel of `Phi : blockIntersection X → (K₀ → E)` has dimension at
most two, via the affine-lift parametrization `[[A,b],[bᵀ,0]]`. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

/-- Matrix-vector multiplication for a `7 × 7` matrix acting on `Vec 7`. -/
def matVec (H : Fin 7 → Fin 7 → ℝ) (z : Vec 7) : Vec 7 :=
  fun i => ∑ j, H i j * z j

@[simp] lemma matVec_apply (H : Fin 7 → Fin 7 → ℝ) (z : Vec 7) (i : Fin 7) :
    matVec H z i = ∑ j, H i j * z j := rfl

def matVecLin (H : Fin 7 → Fin 7 → ℝ) : Vec 7 →ₗ[ℝ] Vec 7 where
  toFun := matVec H
  map_add' z w := by
    funext i
    simp only [matVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    funext i
    simp only [matVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)

lemma matVec_add_left (H K : Fin 7 → Fin 7 → ℝ) (z : Vec 7) :
    matVec (fun i j => H i j + K i j) z = matVec H z + matVec K z := by
  funext i
  simp only [matVec, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma matVec_smul_left (c : ℝ) (H : Fin 7 → Fin 7 → ℝ) (z : Vec 7) :
    matVec (fun i j => c * H i j) z = c • matVec H z := by
  funext i
  simp only [matVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => by ring)

lemma coeffDot_matVec_eq_matrixForm {H : Fin 7 → Fin 7 → ℝ}
    (hH : ∀ i j, H i j = H j i) (z w : Vec 7) :
    coeffDot (matVec H z) w = matrixForm H z w := by
  unfold coeffDot matVec matrixForm
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hH j i]
  ring

lemma matrixForm_symm_of_symm {H : Fin 7 → Fin 7 → ℝ} (hH : ∀ i j, H i j = H j i)
    (z w : Vec 7) : matrixForm H z w = matrixForm H w z := by
  unfold matrixForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hH j i]
  ring

/-- Matrix attached to an element of the block intersection. -/
def Hmat (X : Points 7) (a : blockIntersection X) : Fin 7 → Fin 7 → ℝ :=
  edgeMatrix a.val

lemma Hmat_symm (X : Points 7) (a : blockIntersection X) (i j : Fin 7) :
    Hmat X a i j = Hmat X a j i := edgeMatrix_symm a.val i j

lemma Hmat_diag (X : Points 7) (a : blockIntersection X) (i : Fin 7) :
    Hmat X a i i = 0 := edgeMatrix_diag a.val i

lemma Hmat_edge (X : Points 7) (a : blockIntersection X) (e : ChordIndex 7) :
    Hmat X a e.val.1 e.val.2 = a.val e := edgeMatrix_edge a.val e

/-- If `Phi a = 0`, the matrix `Hmat a` kills the zero-mass slice `K₀`. -/
lemma matVec_Hmat_eq_zero_of_Phi_zero (X : Points 7) (a : blockIntersection X)
    (hPhi : Phi X a = 0) {z : Vec 7} (hz : z ∈ kernelZeroSum X) :
    matVec (Hmat X a) z = 0 := by
  have hzK : z ∈ kernelSpace X := hz.1
  have hzS : coeffSum z = 0 := hz.2
  have hz7 : z ∈ kernelSet7 X := mem_kernelSet_of_mem_kernelSpace hzK
  let zK : kernelSpace X := ⟨z, hzK⟩
  let zS : kernelZeroSum X := ⟨z, hzK, hzS⟩
  have hB : Bfull X a zK = 0 := by
    have h := congrArg (fun f : kernelZeroSum X →ₗ[ℝ] E => f zS) hPhi
    simp only [Phi_apply, LinearMap.zero_apply] at h
    simpa [Bfull_apply, zK, zS] using h
  have he := edgeMatrix_vec_eq_Bfull X a zK
  funext i
  have hi := congrFun he i
  change (∑ j, edgeMatrix a.val i j * z j) = 0
  rw [hi, hB, inner_zero_right]

/-- Tangency: on the whole point kernel `K`, the matrix `Hmat a` has zero
pairing with respect to `coeffDot`. -/
lemma matrixForm_Hmat_eq_zero_of_tangent (X : Points 7) (hX : FullRank X)
    (a : blockIntersection X) {z w : Vec 7} (hz : z ∈ kernelSpace X)
    (hw : w ∈ kernelSpace X) : matrixForm (Hmat X a) z w = 0 := by
  have hk : a.val ∈ gramTangent X := a.property.1
  have hcomp : compress X a.val = 0 := by
    rw [← compress_ker_eq_gramTangent X hX] at hk
    exact LinearMap.mem_ker.mp hk
  have hz7 : z ∈ kernelSet7 X := mem_kernelSet_of_mem_kernelSpace hz
  have hw7 : w ∈ kernelSet7 X := mem_kernelSet_of_mem_kernelSpace hw
  have h := congrFun (congrFun hcomp ⟨z, hz7⟩) ⟨w, hw7⟩
  change edgeBilinear a.val z w = 0 at h
  rw [edgeBilinear_matrixForm] at h
  exact h

/-- The combined map `z ↦ (∑ z_i x_i, ∑ z_i)`. -/
def liftLin (X : Points 7) : Vec 7 →ₗ[ℝ] (E × ℝ) where
  toFun z := (vertexMap X z, coeffSum z)
  map_add' z w := by
    apply Prod.ext
    · exact (vertexMap X).map_add z w
    · exact coeffSum.map_add z w
  map_smul' c z := by
    apply Prod.ext
    · exact (vertexMap X).map_smul c z
    · exact coeffSum.map_smul c z

@[simp] lemma liftLin_apply (X : Points 7) (z : Vec 7) :
    liftLin X z = (vertexMap X z, coeffSum z) := rfl

lemma liftLin_surjective (hM855 : M855) {X : Points 7} (hsmall : smallSeven X) :
    Function.Surjective (liftLin X) := by
  have hX := fullRank_of_small hM855 X hsmall
  intro p
  obtain ⟨w, hwK, hwS⟩ := mass_nonzero_on_kernel X hsmall hX
  have hw0 : vertexMap X w = 0 := LinearMap.mem_ker.mp hwK
  obtain ⟨z0, hz0⟩ := vertexMap_surjective X hX p.1
  let t : ℝ := (p.2 - coeffSum z0) / coeffSum w
  refine ⟨z0 + t • w, ?_⟩
  apply Prod.ext
  · simp only [liftLin_apply, map_add, map_smul]
    change vertexMap X z0 + t • vertexMap X w = p.1
    rw [hz0, hw0, smul_zero, add_zero]
  · simp only [liftLin_apply, map_add, map_smul]
    change coeffSum z0 + t * coeffSum w = p.2
    unfold t
    rw [div_mul_cancel₀ _ hwS, add_sub_cancel]

lemma liftLin_basis (X : Points 7) (i : Fin 7) :
    liftLin X (coeffBasis i) = (X i, 1) := by
  apply Prod.ext
  · exact vertexMap_basis X i
  · exact coeffSum_basis i

end Sphere.Proofs.M864Work

namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

lemma matVec_add_vec (H : Fin 7 → Fin 7 → ℝ) (z w : Vec 7) :
    matVec H (z + w) = matVec H z + matVec H w :=
  (matVecLin H).map_add z w

lemma matVec_smul_vec (H : Fin 7 → Fin 7 → ℝ) (c : ℝ) (z : Vec 7) :
    matVec H (c • z) = c • matVec H z :=
  (matVecLin H).map_smul c z

/-- Bilinear form on `E × ℝ` induced by `a` and a linear right inverse of
`liftLin X`. -/
def Bcoeff (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) (u v : E × ℝ) : ℝ :=
  coeffDot (matVec (Hmat X a) (R u)) (R v)

lemma coeffDot_add_left (x y w : Vec 7) :
    coeffDot (x + y) w = coeffDot x w + coeffDot y w := by
  simp [coeffDot, add_mul, Finset.sum_add_distrib]

lemma coeffDot_smul_left (c : ℝ) (x w : Vec 7) :
    coeffDot (c • x) w = c * coeffDot x w := by
  simp [coeffDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma coeffDot_add_right (x y z : Vec 7) :
    coeffDot x (y + z) = coeffDot x y + coeffDot x z := by
  simp [coeffDot, mul_add, Finset.sum_add_distrib]

lemma coeffDot_smul_right (c : ℝ) (x y : Vec 7) :
    coeffDot x (c • y) = c * coeffDot x y := by
  simp only [coeffDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

lemma Bcoeff_add_left (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) (u1 u2 v : E × ℝ) :
    Bcoeff X R a (u1 + u2) v = Bcoeff X R a u1 v + Bcoeff X R a u2 v := by
  unfold Bcoeff
  rw [map_add, matVec_add_vec, coeffDot_add_left]

lemma Bcoeff_smul_left (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) (c : ℝ) (u v : E × ℝ) :
    Bcoeff X R a (c • u) v = c * Bcoeff X R a u v := by
  unfold Bcoeff
  rw [map_smul, matVec_smul_vec, coeffDot_smul_left]

lemma Bcoeff_add_right (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) (u v1 v2 : E × ℝ) :
    Bcoeff X R a u (v1 + v2) = Bcoeff X R a u v1 + Bcoeff X R a u v2 := by
  unfold Bcoeff
  rw [map_add, coeffDot_add_right]

lemma Bcoeff_smul_right (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) (c : ℝ) (u v : E × ℝ) :
    Bcoeff X R a u (c • v) = c * Bcoeff X R a u v := by
  unfold Bcoeff
  rw [map_smul, coeffDot_smul_right]

lemma Bcoeff_symm (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) (u v : E × ℝ) :
    Bcoeff X R a u v = Bcoeff X R a v u := by
  unfold Bcoeff
  rw [coeffDot_matVec_eq_matrixForm (Hmat_symm X a),
    matrixForm_symm_of_symm (Hmat_symm X a)]
  exact (coeffDot_matVec_eq_matrixForm (Hmat_symm X a) (R v) (R u)).symm

lemma Bcoeff_add_a (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a b : blockIntersection X) (u v : E × ℝ) :
    Bcoeff X R (a + b) u v = Bcoeff X R a u v + Bcoeff X R b u v := by
  unfold Bcoeff
  have hH : Hmat X (a + b) = fun i j => Hmat X a i j + Hmat X b i j := by
    funext i j
    exact edgeMatrix_add a.val b.val i j
  rw [hH, matVec_add_left, coeffDot_add_left]

lemma Bcoeff_smul_a (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (c : ℝ) (a : blockIntersection X) (u v : E × ℝ) :
    Bcoeff X R (c • a) u v = c * Bcoeff X R a u v := by
  unfold Bcoeff
  have hH : Hmat X (c • a) = fun i j => c * Hmat X a i j := by
    funext i j
    exact edgeMatrix_smul c a.val i j
  rw [hH, matVec_smul_left, coeffDot_smul_left]

/-- Expansion of `(x,t)` in the basis `(basis3 0,0),(basis3 1,0),(basis3 2,0),(0,1)`. -/
lemma pair_expand (x : E) (t : ℝ) :
    (x, t) = x 0 • (basis3 0, (0 : ℝ)) + x 1 • (basis3 1, (0 : ℝ)) +
      x 2 • (basis3 2, (0 : ℝ)) + t • ((0 : E), 1) := by
  apply Prod.ext
  · have h := coordinateExpansion3 x
    simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using h.symm
  · simp [Prod.snd_add, Prod.smul_snd]

/-- The bilinear form value at the affine lift `(x,1)`, expanded in the
`3 × 3` symmetric block and the vector block. -/
lemma Bcoeff_pair_formula (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) (x : E) :
    Bcoeff X R a (x, 1) (x, 1) =
      (∑ p : Fin 3, ∑ q : Fin 3,
        x p * Bcoeff X R a (basis3 p, (0 : ℝ)) (basis3 q, (0 : ℝ)) * x q) +
      (∑ p : Fin 3, x p * Bcoeff X R a (basis3 p, (0 : ℝ)) ((0 : E), 1)) +
      (∑ p : Fin 3, x p * Bcoeff X R a ((0 : E), 1) (basis3 p, (0 : ℝ))) +
      Bcoeff X R a ((0 : E), 1) ((0 : E), 1) := by
  conv_lhs => rw [pair_expand x 1]
  simp only [Bcoeff_add_left, Bcoeff_add_right, Bcoeff_smul_left, Bcoeff_smul_right,
    Fin.sum_univ_three]
  ring

end Sphere.Proofs.M864Work

namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

/-- The `3 × 3` block of the pair associated with `a`. -/
def pairA (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) : Mat3 :=
  fun p q => Bcoeff X R a (basis3 p, (0 : ℝ)) (basis3 q, (0 : ℝ))

lemma pairA_symm (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) : Matrix.transpose (pairA X R a) = pairA X R a := by
  ext p q
  simp only [Matrix.transpose_apply, pairA]
  exact Bcoeff_symm X R a (basis3 q, (0 : ℝ)) (basis3 p, (0 : ℝ))

/-- The vector block of the pair associated with `a`. -/
def pairB (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) : E :=
  xyz (Bcoeff X R a (basis3 0, (0 : ℝ)) ((0 : E), 1))
      (Bcoeff X R a (basis3 1, (0 : ℝ)) ((0 : E), 1))
      (Bcoeff X R a (basis3 2, (0 : ℝ)) ((0 : E), 1))

/-- The pair `(A,b)` associated with `a` and a right inverse `R` of `liftLin X`. -/
def pairOf (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) : sym3Sub × E :=
  (⟨pairA X R a, pairA_symm X R a⟩, pairB X R a)

@[simp] lemma pairOf_fst (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) (p q : Fin 3) :
    (pairOf X R a).1.val p q =
      Bcoeff X R a (basis3 p, (0 : ℝ)) (basis3 q, (0 : ℝ)) := rfl

@[simp] lemma pairOf_snd_apply (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) (k : Fin 3) :
    (pairOf X R a).2 k =
      Bcoeff X R a (basis3 k, (0 : ℝ)) ((0 : E), 1) := by
  fin_cases k <;> simp [pairOf, pairB, xyz]

def pairOfLin (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7) :
    blockIntersection X →ₗ[ℝ] (sym3Sub × E) where
  toFun := pairOf X R
  map_add' a b := by
    apply Prod.ext
    · apply Subtype.ext
      ext p q
      simp [pairOf, pairA, pairB, Matrix.add_apply, Bcoeff_add_a]
    · apply PiLp.ext
      intro k
      fin_cases k <;>
        simp [pairOf, pairA, pairB, xyz, Bcoeff_add_a, mul_add, add_mul]
  map_smul' c a := by
    apply Prod.ext
    · apply Subtype.ext
      ext p q
      simp [pairOf, pairA, pairB, Matrix.smul_apply, Bcoeff_smul_a]
    · apply PiLp.ext
      intro k
      fin_cases k <;>
        simp [pairOf, pairA, pairB, xyz, Bcoeff_smul_a, mul_assoc]

lemma liftLin_eq_zero_iff (X : Points 7) (z : Vec 7) :
    liftLin X z = 0 ↔ z ∈ kernelZeroSum X := by
  constructor
  · intro h
    constructor
    · exact LinearMap.mem_ker.mpr (by simpa [liftLin] using congrArg Prod.fst h)
    · exact LinearMap.mem_ker.mpr (by simpa [liftLin] using congrArg Prod.snd h)
  · intro h
    apply Prod.ext
    · exact LinearMap.mem_ker.mp h.1
    · exact LinearMap.mem_ker.mp h.2

/-- Evaluation of `Bcoeff` on lifts equals the matrix pairing. -/
lemma Bcoeff_liftLin_eq (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (hR : ∀ u, liftLin X (R u) = u) {a : blockIntersection X}
    (hPhi : Phi X a = 0) (z w : Vec 7) :
    Bcoeff X R a (liftLin X z) (liftLin X w) =
      coeffDot (matVec (Hmat X a) z) w := by
  have hzmem : R (liftLin X z) - z ∈ kernelZeroSum X := by
    rw [← liftLin_eq_zero_iff]
    rw [map_sub, hR, sub_self]
  have hwmem : R (liftLin X w) - w ∈ kernelZeroSum X := by
    rw [← liftLin_eq_zero_iff]
    rw [map_sub, hR, sub_self]
  have hz0 : matVec (Hmat X a) (R (liftLin X z)) = matVec (Hmat X a) z := by
    have hzero := matVec_Hmat_eq_zero_of_Phi_zero X a hPhi hzmem
    have heq : R (liftLin X z) = z + (R (liftLin X z) - z) := by abel
    rw [heq, matVec_add_vec, hzero, add_zero]
  have hw0 : R (liftLin X w) = w + (R (liftLin X w) - w) := by abel
  have hdiff : coeffDot (matVec (Hmat X a) z) (R (liftLin X w) - w) = 0 := by
    rw [coeffDot_matVec_eq_matrixForm (Hmat_symm X a),
      matrixForm_symm_of_symm (Hmat_symm X a)]
    rw [← coeffDot_matVec_eq_matrixForm (Hmat_symm X a)]
    rw [matVec_Hmat_eq_zero_of_Phi_zero X a hPhi hwmem]
    simp [coeffDot]
  unfold Bcoeff
  rw [hz0, hw0, coeffDot_add_right, hdiff, add_zero]

lemma matrixForm_Hmat_basis (X : Points 7) (a : blockIntersection X) (i : Fin 7) :
    matrixForm (Hmat X a) (coeffBasis i) (coeffBasis i) = 0 := by
  rw [matrixForm_basis]
  exact Hmat_diag X a i

lemma Bcoeff_liftLin_self (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (hR : ∀ u, liftLin X (R u) = u) {a : blockIntersection X}
    (hPhi : Phi X a = 0) (i : Fin 7) :
    Bcoeff X R a (liftLin X (coeffBasis i)) (liftLin X (coeffBasis i)) = 0 := by
  rw [Bcoeff_liftLin_eq X R hR hPhi]
  rw [coeffDot_matVec_eq_matrixForm (Hmat_symm X a)]
  exact matrixForm_Hmat_basis X a i

lemma Bcoeff_e3_e3 (X : Points 7) (hX : FullRank X)
    (R : (E × ℝ) →ₗ[ℝ] Vec 7) (hR : ∀ u, liftLin X (R u) = u)
    {a : blockIntersection X} (hPhi : Phi X a = 0) :
    Bcoeff X R a ((0 : E), 1) ((0 : E), 1) = 0 := by
  have hz : R ((0 : E), 1) ∈ kernelSpace X := by
    apply LinearMap.mem_ker.mpr
    have h := congrArg Prod.fst (hR ((0 : E), 1))
    simpa [liftLin] using h
  unfold Bcoeff
  rw [coeffDot_matVec_eq_matrixForm (Hmat_symm X a)]
  exact matrixForm_Hmat_eq_zero_of_tangent X hX a hz hz

end Sphere.Proofs.M864Work

namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

lemma Bcoeff_general_formula (X : Points 7) (R : (E × ℝ) →ₗ[ℝ] Vec 7)
    (a : blockIntersection X) (x y : E) (t s : ℝ) :
    Bcoeff X R a (x, t) (y, s) =
      (∑ p : Fin 3, ∑ q : Fin 3,
        x p * Bcoeff X R a (basis3 p, (0 : ℝ)) (basis3 q, (0 : ℝ)) * y q) +
      s * (∑ p : Fin 3, x p * Bcoeff X R a (basis3 p, (0 : ℝ)) ((0 : E), 1)) +
      t * (∑ q : Fin 3, y q * Bcoeff X R a ((0 : E), 1) (basis3 q, (0 : ℝ))) +
      t * s * Bcoeff X R a ((0 : E), 1) ((0 : E), 1) := by
  conv_lhs => rw [pair_expand x t, pair_expand y s]
  simp only [Bcoeff_add_left, Bcoeff_add_right, Bcoeff_smul_left, Bcoeff_smul_right,
    Fin.sum_univ_three]
  ring

lemma pairOf_eval9_zero (X : Points 7) (hX : FullRank X)
    (R : (E × ℝ) →ₗ[ℝ] Vec 7) (hR : ∀ u, liftLin X (R u) = u)
    {a : blockIntersection X} (hPhi : Phi X a = 0) :
    eval9Lin X (pairOfLin X R a) = 0 := by
  funext i
  have hB0 := Bcoeff_liftLin_self X R hR hPhi i
  rw [liftLin_basis] at hB0
  have hform := Bcoeff_pair_formula X R a (X i)
  have hc := Bcoeff_e3_e3 X hX R hR hPhi
  have hquad : (∑ p : Fin 3, ∑ q : Fin 3,
        X i p * Bcoeff X R a (basis3 p, (0 : ℝ)) (basis3 q, (0 : ℝ)) * X i q) =
      quad3 (pairOfLin X R a).1 (X i) := by
    rfl
  have hsum1 : (∑ p : Fin 3,
        X i p * Bcoeff X R a (basis3 p, (0 : ℝ)) ((0 : E), 1)) =
      ⟪(pairOfLin X R a).2, X i⟫ := by
    rw [innerCoordinates3, Fin.sum_univ_three]
    simp [pairOfLin, pairOf, pairA, pairB, xyz, Fin.sum_univ_three, mul_comm]
  have hsum2 : (∑ p : Fin 3,
        X i p * Bcoeff X R a ((0 : E), 1) (basis3 p, (0 : ℝ))) =
      ∑ p : Fin 3, X i p * Bcoeff X R a (basis3 p, (0 : ℝ)) ((0 : E), 1) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Bcoeff_symm X R a ((0 : E), 1) (basis3 p, (0 : ℝ))]
  rw [hsum2] at hform
  rw [hquad, hsum1, hc] at hform
  have hgoal : quad3 (pairOfLin X R a).1 (X i) +
      2 * ⟪(pairOfLin X R a).2, X i⟫ = 0 := by
    nlinarith [hform, hB0]
  simpa [eval9Lin_apply] using hgoal

lemma pairOfLin_eq_zero_imp (X : Points 7) (hX : FullRank X)
    (R : (E × ℝ) →ₗ[ℝ] Vec 7) (hR : ∀ u, liftLin X (R u) = u)
    {a : blockIntersection X} (hPhi : Phi X a = 0)
    (hpair : pairOfLin X R a = 0) : a = 0 := by
  have hfst : (pairOf X R a).1 = 0 := by
    have := congrArg (fun p : sym3Sub × E => p.1) hpair
    simpa [pairOfLin] using this
  have hsnd : (pairOf X R a).2 = 0 := by
    have := congrArg (fun p : sym3Sub × E => p.2) hpair
    simpa [pairOfLin] using this
  have hA0 (p q : Fin 3) :
      Bcoeff X R a (basis3 p, (0 : ℝ)) (basis3 q, (0 : ℝ)) = 0 := by
    have h := congrFun (congrFun (congrArg Subtype.val hfst) p) q
    simpa [pairOf_fst] using h
  have hb0 (p : Fin 3) :
      Bcoeff X R a (basis3 p, (0 : ℝ)) ((0 : E), 1) = 0 := by
    have h : (pairOf X R a).2 p = 0 := congrArg (fun v : E => v p) hsnd
    rw [pairOf_snd_apply] at h
    exact h
  have hc := Bcoeff_e3_e3 X hX R hR hPhi
  have hBzero (u v : E × ℝ) : Bcoeff X R a u v = 0 := by
    rcases u with ⟨x, t⟩
    rcases v with ⟨y, s⟩
    rw [Bcoeff_general_formula]
    have h1 : (∑ p : Fin 3, ∑ q : Fin 3,
        x p * Bcoeff X R a (basis3 p, (0 : ℝ)) (basis3 q, (0 : ℝ)) * y q) = 0 :=
      Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun q _ => by
        simp [hA0 p q]))
    have h2 : (∑ p : Fin 3,
        x p * Bcoeff X R a (basis3 p, (0 : ℝ)) ((0 : E), 1)) = 0 :=
      Finset.sum_eq_zero (fun p _ => by rw [hb0 p, mul_zero])
    have h3 : (∑ q : Fin 3,
        y q * Bcoeff X R a ((0 : E), 1) (basis3 q, (0 : ℝ))) = 0 :=
      Finset.sum_eq_zero (fun q _ => by
        have h := hb0 q
        rw [Bcoeff_symm X R a ((0 : E), 1) (basis3 q, (0 : ℝ)), h]
        ring)
    rw [h1, h2, h3, hc]
    ring
  have hmat (z w : Vec 7) : coeffDot (matVec (Hmat X a) z) w = 0 := by
    rw [← Bcoeff_liftLin_eq X R hR hPhi z w]
    exact hBzero _ _
  have hHz : ∀ z : Vec 7, matVec (Hmat X a) z = 0 := by
    intro z
    funext k
    have h := hmat z (coeffBasis k)
    have hv : coeffDot (matVec (Hmat X a) z) (coeffBasis k) = matVec (Hmat X a) z k := by
      classical
      simp [coeffDot, coeffBasis, Finset.sum_ite_eq']
    rwa [hv] at h
  have hH : Hmat X a = 0 := by
    funext i j
    have h := congrFun (hHz (coeffBasis j)) i
    classical
    simpa [matVec, coeffBasis, Finset.sum_ite_eq'] using h
  apply Subtype.ext
  funext e
  have he := congrFun (congrFun hH e.val.1) e.val.2
  rw [Hmat_edge] at he
  simpa using he

lemma finrank_ker_Phi_le_two (hM855 : M855) {X : Points 7} (hsmall : smallSeven X)
    (hX : FullRank X) :
    Module.finrank ℝ (PhiLin X).ker ≤ 2 := by
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (liftLin X)
    (LinearMap.range_eq_top.mpr (liftLin_surjective hM855 hsmall))
  have hR' (u : E × ℝ) : liftLin X (R u) = u := LinearMap.congr_fun hR u
  let f : (PhiLin X).ker →ₗ[ℝ] (eval9Lin X).ker :=
    { toFun := fun a =>
        ⟨pairOfLin X R a.val, by
          have ha : PhiLin X a.val = 0 := LinearMap.mem_ker.mp a.property
          have h := pairOf_eval9_zero X hX R hR' ha
          rw [LinearMap.mem_ker]
          exact h⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        exact (pairOfLin X R).map_add a.val b.val
      map_smul' := by
        intro c a
        apply Subtype.ext
        exact (pairOfLin X R).map_smul c a.val }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply Subtype.ext
    have hpair0 : pairOfLin X R a.val = 0 := by
      have h := congrArg (fun y : (eval9Lin X).ker => y.val) ha
      simpa [f] using h
    exact pairOfLin_eq_zero_imp X hX R hR' (LinearMap.mem_ker.mp a.property) hpair0
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_ker_eval9Lin hM855 hsmall] at hle

end Sphere.Proofs.M864Work
