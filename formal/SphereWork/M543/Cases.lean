import SphereWork.M543.Anti
import SphereWork.M543.Generic

/-!
# M543：三种情形的基点数据

`inHalf M 0 0 0` 与 `antiprism M` 只差编号；M534 的行集合是显式的有限集。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M543
open Sphere Sphere.Tasks

/-- 编号对应 `inHalf ↦ antiprism`。 -/
def antiPerm : Equiv.Perm (Fin 8) where
  toFun := ![0, 4, 1, 5, 2, 6, 3, 7]
  invFun := ![0, 2, 4, 6, 1, 3, 5, 7]
  left_inv := by decide
  right_inv := by decide

theorem shape_inHalf_antiprism (M : ℝ) : shape (inHalf M 0 0 0) = shape (antiprism M) := by
  refine (shape_eq_iff _ _).mpr ⟨LinearIsometryEquiv.refl ℝ E, antiPerm, fun i => ?_⟩
  fin_cases i <;> simp [inHalf, antiprism, antiPerm, LinearIsometryEquiv.coe_refl] <;>
    congr 1 <;> ring

/-! ## 行集合 -/

/-- 步距二的八条边。 -/
def S8 : Finset (Fin 8 × Fin 8) := {(0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 0), (7, 1)}

/-- 加上左端两条近端边。 -/
def S12 : Finset (Fin 8 × Fin 8) := S8 ∪ {(1, 2), (2, 3), (5, 6), (6, 7)}

theorem mem_S8_dec : ∀ p : Fin 8 × Fin 8, p.2 = p.1 + 2 ↔ p ∈ S8 := by decide

theorem mem_S12_dec : ∀ p : Fin 8 × Fin 8,
    (p.2 = p.1 + 2 ∨ ((p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 5 ∨ p.1 = 6) ∧ p.2 = p.1 + 1)) ↔ p ∈ S12 := by
  decide

theorem mem_S8 (p : Fin 8 × Fin 8) : p ∈ Srows ∅ ↔ p ∈ S8 := by
  simp only [Srows, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_and, or_false]
  exact mem_S8_dec p

theorem mem_S12 (p : Fin 8 × Fin 8) : p ∈ Srows {1, 2, 5, 6} ↔ p ∈ S12 := by
  simp only [Srows, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact mem_S12_dec p

theorem card_S8 : S8.card = 8 := by decide
theorem card_S12 : S12.card = 12 := by decide

end Sphere.Work.M543
