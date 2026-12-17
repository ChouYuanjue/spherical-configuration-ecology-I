import SphereTasks.Part1B
import SphereTasks.Part4
import SphereWork.M437.Polar
import SphereWork.M437.Finite
import SphereWork.M437.High
import SphereWork.M437.Low

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM437
    (hM435 : M435) (hM436 : M436) (hM427 : M427) (hM405 : M405)
    (hM402 : M402) (hM121 : M121) (hM122 : M122) : M437 := by
  have hY : Configuration qEight := hM405.2.1
  have hD : Design3 qEight := hM405.2.2.1
  have high (X : Points 8) (hX : Configuration X) (hOpp : hasOpposite X)
      (k : ℕ) (hk : 4 ≤ k) : shiftSum qEight k < shiftSum X k := by
    obtain ⟨P⟩ := M437Polar.exists_polar X hX hOpp
    by_cases hk' : 20 ≤ k
    · exact M437High.high_lt hM405 hM436 hM427 X hX P k hk'
    · obtain ⟨h1,h2,h3⟩ := M437Low.moments_min hM121 hM122 hY hD hX
      exact M437Finite.finite_lt hM435 hM427 X hX P h1 h2 h3 k hk (by omega)
  refine ⟨high,?_⟩
  intro X hreal hOpp
  obtain ⟨V,hV,hmin⟩ := hreal
  have hX := hmin.1
  have hm := M437Low.moments_min hM121 hM122 hY hD hX
  apply M437Low.not_realizable_of_shift hM402 hX hY ?_
    (high X hX hOpp 4 (by decide)) ⟨V,hV,hmin⟩
  intro k hk
  by_cases hk' : 4 ≤ k
  · exact (high X hX hOpp k hk').le
  · exact M437Low.shift_low hm k hk (by omega)

end Sphere.Proofs
