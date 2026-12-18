/- Adapted from SphereWork/M538/Sym.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #820, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. Shared lemmas refer to the local ring geometry. -/
import SphereWork.M549.Sym

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

theorem reduce_nonneg (M u v ψ : ℝ) (hv : 0 ≤ v) : ∃ u' v' ψ' : ℝ, 0 ≤ v' ∧ v' ≤ u' ∧
    |u'| + |v'| + |ψ'| = |u| + |v| + |ψ| ∧ shape (inHalf M u v ψ) = shape (inHalf M u' v' ψ') := by
  rcases le_or_gt v u with h1 | h1
  · exact ⟨u, v, ψ, hv, h1, rfl, rfl⟩
  rcases le_or_gt 0 u with h2 | h2
  · exact ⟨v, u, ψ, h2, h1.le, by ring, (shape_swap M u v ψ).symm⟩
  rcases le_or_gt (-u) v with h3 | h3
  · refine ⟨v, -u, -ψ, by linarith, h3, by rw [abs_neg, abs_neg]; ring, ?_⟩
    rw [shape_refl, shape_swap]
  · refine ⟨-u, v, -ψ, hv, h3.le, by rw [abs_neg, abs_neg], ?_⟩
    rw [← shape_neg M u v ψ, ← shape_refl M (-u) (-v) ψ, neg_neg]

theorem reduce (M u v ψ : ℝ) : ∃ u' v' ψ' : ℝ, 0 ≤ v' ∧ v' ≤ u' ∧
    |u'| + |v'| + |ψ'| = |u| + |v| + |ψ| ∧ shape (inHalf M u v ψ) = shape (inHalf M u' v' ψ') := by
  rcases le_or_gt 0 v with hv | hv
  · exact reduce_nonneg M u v ψ hv
  · obtain ⟨u', v', ψ', h1, h2, h3, h4⟩ := reduce_nonneg M u (-v) (-ψ) (by linarith)
    refine ⟨u', v', ψ', h1, h2, by rw [h3, abs_neg, abs_neg], ?_⟩
    rw [← h4, ← shape_refl M u v ψ]


end Sphere.Proofs.M549Work
