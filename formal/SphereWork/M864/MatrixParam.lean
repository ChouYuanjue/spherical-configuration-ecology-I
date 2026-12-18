import SphereWork.M864.Setup
import SphereWork.M864.OddDeterminant
import SphereWork.M864.DiagIndep
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! Coordinate model for symmetric `3 × 3` matrices and the parameterization
of zero-diagonal symmetric matrices killing `K₀`. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

/-- Submodule of symmetric real `3 × 3` matrices. -/
def sym3Sub : Submodule ℝ Mat3 where
  carrier := {A | Aᵀ = A}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change Aᵀ = A at hA
    change Bᵀ = B at hB
    change (A + B)ᵀ = A + B
    rw [Matrix.transpose_add, hA, hB]
  smul_mem' := by
    intro c A hA
    change Aᵀ = A at hA
    change (c • A)ᵀ = c • A
    rw [Matrix.transpose_smul, hA]

@[simp] lemma mem_sym3Sub {A : Mat3} : A ∈ sym3Sub ↔ Aᵀ = A := Iff.rfl

/-- Coordinates of a symmetric matrix: diagonal entries and upper triangle. -/
def sym3Coord (A : sym3Sub) : Fin 6 → ℝ :=
  ![A.val 0 0, A.val 1 1, A.val 2 2, A.val 0 1, A.val 0 2, A.val 1 2]

/-- The symmetric matrix with prescribed diagonal and upper triangle. -/
def sym3OfCoord (c : Fin 6 → ℝ) : Mat3 :=
  !![c 0, c 3, c 4;
     c 3, c 1, c 5;
     c 4, c 5, c 2]

lemma sym3OfCoord_symm (c : Fin 6 → ℝ) : (sym3OfCoord c)ᵀ = sym3OfCoord c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym3OfCoord, Matrix.transpose_apply]

def sym3OfCoordLin : (Fin 6 → ℝ) →ₗ[ℝ] sym3Sub where
  toFun c := ⟨sym3OfCoord c, (mem_sym3Sub).mpr (sym3OfCoord_symm c)⟩
  map_add' c d := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sym3OfCoord, Matrix.add_apply]
  map_smul' a c := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sym3OfCoord, Matrix.smul_apply]

def sym3CoordLin : sym3Sub →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun A := sym3Coord A
  map_add' A B := by
    funext k
    fin_cases k <;> simp [sym3Coord, Matrix.add_apply]
  map_smul' a A := by
    funext k
    fin_cases k <;> simp [sym3Coord, Matrix.smul_apply]

lemma sym3Coord_symm_apply {A : Mat3} (hA : Aᵀ = A) (i j : Fin 3) : A i j = A j i := by
  have := congrFun (congrFun hA j) i
  simpa [Matrix.transpose_apply] using this

lemma sym3OfCoord_coord (c : Fin 6 → ℝ) :
    sym3CoordLin (sym3OfCoordLin c) = c := by
  funext k
  fin_cases k <;> simp [sym3CoordLin, sym3OfCoordLin, sym3Coord, sym3OfCoord]

lemma sym3Coord_ofCoord (A : sym3Sub) :
    sym3OfCoordLin (sym3CoordLin A) = A := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym3OfCoordLin, sym3CoordLin, sym3Coord, sym3OfCoord]
  all_goals exact sym3Coord_symm_apply A.property _ _

def sym3Equiv : (Fin 6 → ℝ) ≃ₗ[ℝ] sym3Sub :=
  LinearEquiv.ofLinear sym3OfCoordLin sym3CoordLin
    (LinearMap.ext fun A => sym3Coord_ofCoord A)
    (LinearMap.ext fun c => sym3OfCoord_coord c)

lemma finrank_sym3 : Module.finrank ℝ sym3Sub = 6 := by
  rw [← (sym3Equiv).finrank_eq]
  simp [Module.finrank_pi]

end Sphere.Proofs.M864Work
