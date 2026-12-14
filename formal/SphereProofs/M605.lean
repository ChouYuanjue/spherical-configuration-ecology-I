import SphereTasks.Part6
import SphereWork.M605.Main

namespace Sphere.Proofs

open scoped RealInnerProductSpace
open Sphere.Tasks Sphere.Work.M605

theorem verifiedM605 (hM601 : M601) : M605 := by
  intro X hcfg hleast
  rcases hleast with ⟨_t, ⟨p, q, hpq, rfl⟩, hlo, hhi, hmin⟩
  have hmin' : ∀ i j : Fin 7, i < j → ⟪X p, X q⟫ ≤ ⟪X i, X j⟫ := fun i j hij =>
    hmin ⟪X i, X j⟫ ⟨i, j, hij, rfl⟩
  exact cap_holds X hcfg hM601 p q hpq hlo hhi hmin'

end Sphere.Proofs
