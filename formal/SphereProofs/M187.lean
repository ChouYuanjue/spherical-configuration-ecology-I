import SphereTasks.Part1TamCases

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding

-- Each permutation sends the required output label to its vertex in the diagram.
private def labels7 : Equiv.Perm (Fin 7) where
  toFun := ![6, 3, 0, 4, 2, 5, 1]
  invFun := ![2, 6, 4, 1, 3, 5, 0]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def labels8 : Equiv.Perm (Fin 8) where
  toFun := ![0, 1, 3, 5, 7, 6, 4, 2]
  invFun := ![0, 1, 7, 2, 6, 3, 5, 4]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private theorem noIsolatedRow {n : ℕ} {X : Points n} {t : ℝ}
    (D : Diagram) (p : Equiv.Perm (Fin n))
    (hp : ∀ i j, contact X t (p i) (p j) ↔ j.val ∈ ((rows D)[i.val]?.getD []))
    (h : ∀ i : Fin n, ∃ j : Fin n, j.val ∈ ((rows D)[i.val]?.getD [])) :
    ¬ Isolated X t := by
  rintro ⟨x, hx⟩
  obtain ⟨i, rfl⟩ := p.surjective x
  obtain ⟨j, hj⟩ := h i
  obtain ⟨hne, heq⟩ := (hp i j).2 hj
  exact (hx _ (Ne.symm hne)).ne heq

private theorem sevenRows : ∀ e ∈ sevenCodeEdges,
    (labels7 e.2).val ∈ ((rows .g7A)[(labels7 e.1).val]?.getD []) := by
  intro e he
  simp only [sevenCodeEdges, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> decide

private theorem eightRows : ∀ i : Fin 8,
    (labels8 (i+1)).val ∈ ((rows .g8A)[(labels8 i).val]?.getD []) ∧
    (labels8 (i+2)).val ∈ ((rows .g8A)[(labels8 i).val]?.getD []) := by
  decide

theorem verifiedM187 : M187 := by
  constructor
  · rintro X ⟨_, p, hp⟩
    refine ⟨noIsolatedRow .g7A p hp (by decide), labels7.trans p, ?_⟩
    intro e he
    exact ((hp _ _).2 (sevenRows e he)).2
  · rintro X ⟨_, p, hp⟩
    refine ⟨noIsolatedRow .g8A p hp (by decide), labels8.trans p, ?_⟩
    intro i
    exact ⟨((hp _ _).2 (eightRows i).1).2, ((hp _ _).2 (eightRows i).2).2⟩

end Sphere.Proofs
