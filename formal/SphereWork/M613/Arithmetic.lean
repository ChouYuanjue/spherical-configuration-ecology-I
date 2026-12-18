import SphereWork.M613.ArithmeticRows
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

noncomputable section
namespace Sphere.Proofs.M613Work
open ArithmeticRows
open scoped BigOperators

/- The fixed table is replayed by exact kernel arithmetic. Each statement
   preserves the symbolic p and A parameters; sampled values are not used in Lean. -/

private def edgeList : List (Fin 7 × Fin 7) :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6),
   (1,2), (1,3), (1,4), (1,5), (1,6), (2,3),
   (2,4), (2,5), (2,6), (3,4), (3,5), (3,6),
   (4,5), (4,6), (5,6)]

private def edgeFinset : Finset (Fin 7 × Fin 7) :=
  ⟨(edgeList : Multiset (Fin 7 × Fin 7)), by decide⟩

private theorem edgeFinset_index :
    ((Finset.univ : Finset (Fin 7)).product (Finset.univ : Finset (Fin 7))).filter
      (fun x => x.1 < x.2) = edgeFinset := by decide

private theorem edgeTotal (f : Fin 7 → Fin 7 → ℝ) :
    (∑ i : Fin 7, ∑ j : Fin 7, if i < j then f i j else 0) =
      (edgeList.map (fun x => f x.1 x.2)).sum := by
  rw [← Finset.sum_product' Finset.univ Finset.univ (fun i j : Fin 7 => if i < j then f i j else 0)]
  rw [← Finset.sum_filter]
  change (∑ x ∈ ((Finset.univ : Finset (Fin 7)).product
    (Finset.univ : Finset (Fin 7))).filter (fun x => x.1 < x.2), f x.1 x.2) = _
  rw [edgeFinset_index] <;> rfl

theorem exactEnergy_0 (p A : ℝ) :
    qEnergyA p A 0 = (41/2:ℝ) ∧
    qEnergyB p A 0 = 0 := by
  constructor
  · rw [qEnergyA,edgeTotal]
    simp only [edgeList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      (edge_0_1_0 p A).1, (edge_0_2_0 p A).1, (edge_0_3_0 p A).1, (edge_0_4_0 p A).1, (edge_0_5_0 p A).1,
      (edge_0_6_0 p A).1, (edge_1_2_0 p A).1, (edge_1_3_0 p A).1, (edge_1_4_0 p A).1, (edge_1_5_0 p A).1,
      (edge_1_6_0 p A).1, (edge_2_3_0 p A).1, (edge_2_4_0 p A).1, (edge_2_5_0 p A).1, (edge_2_6_0 p A).1,
      (edge_3_4_0 p A).1, (edge_3_5_0 p A).1, (edge_3_6_0 p A).1, (edge_4_5_0 p A).1, (edge_4_6_0 p A).1,
      (edge_5_6_0 p A).1] <;> ring

  · rw [qEnergyB,edgeTotal]
    simp only [edgeList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      (edge_0_1_0 p A).2, (edge_0_2_0 p A).2, (edge_0_3_0 p A).2, (edge_0_4_0 p A).2, (edge_0_5_0 p A).2,
      (edge_0_6_0 p A).2, (edge_1_2_0 p A).2, (edge_1_3_0 p A).2, (edge_1_4_0 p A).2, (edge_1_5_0 p A).2,
      (edge_1_6_0 p A).2, (edge_2_3_0 p A).2, (edge_2_4_0 p A).2, (edge_2_5_0 p A).2, (edge_2_6_0 p A).2,
      (edge_3_4_0 p A).2, (edge_3_5_0 p A).2, (edge_3_6_0 p A).2, (edge_4_5_0 p A).2, (edge_4_6_0 p A).2,
      (edge_5_6_0 p A).2] <;> ring


theorem exactEnergy_1 (p A : ℝ) :
    qEnergyA p A 1 = 0 ∧
    qEnergyB p A 1 = 0 := by
  constructor
  · rw [qEnergyA,edgeTotal]
    simp only [edgeList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      (edge_0_1_1 p A).1, (edge_0_2_1 p A).1, (edge_0_3_1 p A).1, (edge_0_4_1 p A).1, (edge_0_5_1 p A).1,
      (edge_0_6_1 p A).1, (edge_1_2_1 p A).1, (edge_1_3_1 p A).1, (edge_1_4_1 p A).1, (edge_1_5_1 p A).1,
      (edge_1_6_1 p A).1, (edge_2_3_1 p A).1, (edge_2_4_1 p A).1, (edge_2_5_1 p A).1, (edge_2_6_1 p A).1,
      (edge_3_4_1 p A).1, (edge_3_5_1 p A).1, (edge_3_6_1 p A).1, (edge_4_5_1 p A).1, (edge_4_6_1 p A).1,
      (edge_5_6_1 p A).1] <;> ring

  · rw [qEnergyB,edgeTotal]
    simp only [edgeList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      (edge_0_1_1 p A).2, (edge_0_2_1 p A).2, (edge_0_3_1 p A).2, (edge_0_4_1 p A).2, (edge_0_5_1 p A).2,
      (edge_0_6_1 p A).2, (edge_1_2_1 p A).2, (edge_1_3_1 p A).2, (edge_1_4_1 p A).2, (edge_1_5_1 p A).2,
      (edge_1_6_1 p A).2, (edge_2_3_1 p A).2, (edge_2_4_1 p A).2, (edge_2_5_1 p A).2, (edge_2_6_1 p A).2,
      (edge_3_4_1 p A).2, (edge_3_5_1 p A).2, (edge_3_6_1 p A).2, (edge_4_5_1 p A).2, (edge_4_6_1 p A).2,
      (edge_5_6_1 p A).2] <;> ring


theorem exactEnergy_2 (p A : ℝ) :
    qEnergyA p A 2 = 0 ∧
    qEnergyB p A 2 = 0 := by
  constructor
  · rw [qEnergyA,edgeTotal]
    simp only [edgeList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      (edge_0_1_2 p A).1, (edge_0_2_2 p A).1, (edge_0_3_2 p A).1, (edge_0_4_2 p A).1, (edge_0_5_2 p A).1,
      (edge_0_6_2 p A).1, (edge_1_2_2 p A).1, (edge_1_3_2 p A).1, (edge_1_4_2 p A).1, (edge_1_5_2 p A).1,
      (edge_1_6_2 p A).1, (edge_2_3_2 p A).1, (edge_2_4_2 p A).1, (edge_2_5_2 p A).1, (edge_2_6_2 p A).1,
      (edge_3_4_2 p A).1, (edge_3_5_2 p A).1, (edge_3_6_2 p A).1, (edge_4_5_2 p A).1, (edge_4_6_2 p A).1,
      (edge_5_6_2 p A).1] <;> ring

  · rw [qEnergyB,edgeTotal]
    simp only [edgeList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      (edge_0_1_2 p A).2, (edge_0_2_2 p A).2, (edge_0_3_2 p A).2, (edge_0_4_2 p A).2, (edge_0_5_2 p A).2,
      (edge_0_6_2 p A).2, (edge_1_2_2 p A).2, (edge_1_3_2 p A).2, (edge_1_4_2 p A).2, (edge_1_5_2 p A).2,
      (edge_1_6_2 p A).2, (edge_2_3_2 p A).2, (edge_2_4_2 p A).2, (edge_2_5_2 p A).2, (edge_2_6_2 p A).2,
      (edge_3_4_2 p A).2, (edge_3_5_2 p A).2, (edge_3_6_2 p A).2, (edge_4_5_2 p A).2, (edge_4_6_2 p A).2,
      (edge_5_6_2 p A).2] <;> ring


theorem exactEnergy_3 (p A : ℝ) :
    qEnergyA p A 3 = 0 ∧
    qEnergyB p A 3 = 0 := by
  constructor
  · rw [qEnergyA,edgeTotal]
    simp only [edgeList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      (edge_0_1_3 p A).1, (edge_0_2_3 p A).1, (edge_0_3_3 p A).1, (edge_0_4_3 p A).1, (edge_0_5_3 p A).1,
      (edge_0_6_3 p A).1, (edge_1_2_3 p A).1, (edge_1_3_3 p A).1, (edge_1_4_3 p A).1, (edge_1_5_3 p A).1,
      (edge_1_6_3 p A).1, (edge_2_3_3 p A).1, (edge_2_4_3 p A).1, (edge_2_5_3 p A).1, (edge_2_6_3 p A).1,
      (edge_3_4_3 p A).1, (edge_3_5_3 p A).1, (edge_3_6_3 p A).1, (edge_4_5_3 p A).1, (edge_4_6_3 p A).1,
      (edge_5_6_3 p A).1] <;> ring

  · rw [qEnergyB,edgeTotal]
    simp only [edgeList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      (edge_0_1_3 p A).2, (edge_0_2_3 p A).2, (edge_0_3_3 p A).2, (edge_0_4_3 p A).2, (edge_0_5_3 p A).2,
      (edge_0_6_3 p A).2, (edge_1_2_3 p A).2, (edge_1_3_3 p A).2, (edge_1_4_3 p A).2, (edge_1_5_3 p A).2,
      (edge_1_6_3 p A).2, (edge_2_3_3 p A).2, (edge_2_4_3 p A).2, (edge_2_5_3 p A).2, (edge_2_6_3 p A).2,
      (edge_3_4_3 p A).2, (edge_3_5_3 p A).2, (edge_3_6_3 p A).2, (edge_4_5_3 p A).2, (edge_4_6_3 p A).2,
      (edge_5_6_3 p A).2] <;> ring


theorem exactEnergy_4 (p A : ℝ) :
    qEnergyA p A 4 = (190:ℝ) + (100:ℝ)*p + (50:ℝ)*A + (40:ℝ)*p^2 + (-20:ℝ)*p*A + (22:ℝ)*A^2 ∧
    qEnergyB p A 4 = 0 := by
  constructor
  · rw [qEnergyA,edgeTotal]
    simp only [edgeList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      (edge_0_1_4 p A).1, (edge_0_2_4 p A).1, (edge_0_3_4 p A).1, (edge_0_4_4 p A).1, (edge_0_5_4 p A).1,
      (edge_0_6_4 p A).1, (edge_1_2_4 p A).1, (edge_1_3_4 p A).1, (edge_1_4_4 p A).1, (edge_1_5_4 p A).1,
      (edge_1_6_4 p A).1, (edge_2_3_4 p A).1, (edge_2_4_4 p A).1, (edge_2_5_4 p A).1, (edge_2_6_4 p A).1,
      (edge_3_4_4 p A).1, (edge_3_5_4 p A).1, (edge_3_6_4 p A).1, (edge_4_5_4 p A).1, (edge_4_6_4 p A).1,
      (edge_5_6_4 p A).1] <;> ring

  · rw [qEnergyB,edgeTotal]
    simp only [edgeList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      (edge_0_1_4 p A).2, (edge_0_2_4 p A).2, (edge_0_3_4 p A).2, (edge_0_4_4 p A).2, (edge_0_5_4 p A).2,
      (edge_0_6_4 p A).2, (edge_1_2_4 p A).2, (edge_1_3_4 p A).2, (edge_1_4_4 p A).2, (edge_1_5_4 p A).2,
      (edge_1_6_4 p A).2, (edge_2_3_4 p A).2, (edge_2_4_4 p A).2, (edge_2_5_4 p A).2, (edge_2_6_4 p A).2,
      (edge_3_4_4 p A).2, (edge_3_5_4 p A).2, (edge_3_6_4 p A).2, (edge_4_5_4 p A).2, (edge_4_6_4 p A).2,
      (edge_5_6_4 p A).2] <;> ring


end Sphere.Proofs.M613Work
