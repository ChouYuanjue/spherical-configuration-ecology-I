import SphereTasks.Part5
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/- Adapted from @qq290637843, PR #815, LinearRank.lean at d66cd83f (CC BY-NC 4.0).
   The calculation is included here in the independent M581 namespace. -/
namespace Sphere.Proofs.M581Work

open Module
open scoped BigOperators

noncomputable section

section
variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]

private theorem sum_single_coords (w : I → ℝ) [DecidableEq I] :
    (∑ i : I, w i • Pi.single i (1:ℝ)) = w := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · simp

def row (f : V →ₗ[ℝ] (I → ℝ)) (i : I) : Module.Dual ℝ V :=
  (LinearMap.proj i).comp f

theorem span_rows_eq_dualRange (f : V →ₗ[ℝ] (I → ℝ)) :
    Submodule.span ℝ (Set.range (row f)) = LinearMap.range f.dualMap := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨LinearMap.proj i,rfl⟩
  · rintro _ ⟨l,rfl⟩
    have e : f.dualMap l = ∑ i : I, (l (Pi.single i (1:ℝ))) • row f i := by
      apply LinearMap.ext
      intro x
      calc
        (f.dualMap l) x = l (∑ i : I, (f x i) • Pi.single i (1:ℝ)) := by
          rw [sum_single_coords]
          rfl
        _ = (∑ i : I, (l (Pi.single i (1:ℝ))) • row f i) x := by
          simp [row,map_sum,map_smul,smul_eq_mul,mul_comm]
    rw [e]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

def dualCoe : Module.Dual ℝ V →ₗ[ℝ] (V → ℝ) where
  toFun g := g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dualCoe_injective : Function.Injective (dualCoe (V := V)) := by
  intro f g h
  exact LinearMap.ext (congrFun h)

/-- Treating the rows as functions, as the task does, does not change their rank. -/
theorem finrank_function_rows [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] (I → ℝ)) :
    finrank ℝ (Submodule.span ℝ (Set.range (fun i : I => fun x : V => f x i))) =
      finrank ℝ (LinearMap.range f) := by
  have e := (Submodule.equivMapOfInjective (dualCoe (V := V)) dualCoe_injective
    (Submodule.span ℝ (Set.range (row f)))).finrank_eq
  have hmap :
      (Submodule.span ℝ (Set.range (row f))).map (dualCoe (V := V)) =
        Submodule.span ℝ (Set.range (fun i : I => fun x : V => f x i)) := by
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨row f i,⟨i,rfl⟩,rfl⟩
  rw [hmap,span_rows_eq_dualRange] at e
  exact e.symm.trans (LinearMap.finrank_range_dualMap_eq_finrank_range f)

end

end

end Sphere.Proofs.M581Work
