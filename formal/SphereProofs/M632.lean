import SphereTasks.Part6

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM632 (hM628 : M628) (hM629 : M629) (hM630 : M630) (hM631 : M631) : M632 := by
  intro X minimum
  change Minimum (dot explicitSeven) X at minimum
  obtain ⟨P, hp, _, trial⟩ := hM628.1
  have budget : Energy (dot explicitSeven) X ≤ sevenBudget :=
    ((minimum.2 P hp).trans_lt trial).le.trans (by norm_num [sevenBudget])
  refine ⟨?_, (hM628.2 X minimum.1.2 budget).2⟩
  by_contra symmetry
  obtain ⟨Y, hY, strictCap, kind, cheaper⟩ := hM629 X minimum.1 symmetry budget
  have cap : MaxLe Y sevenCut := fun i j hij => (strictCap i j hij).le
  have above : sevenBudget < Energy (dot softSeven) Y :=
    kind.elim (hM630 Y hY cap) (hM631 Y hY cap)
  have below : Energy (dot softSeven) Y ≤ Energy (dot explicitSeven) Y := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    unfold dot softSeven explicitSeven
    apply le_add_of_nonneg_right
    positivity
  exact above.not_ge (below.trans (cheaper.trans budget))

end Sphere.Proofs
