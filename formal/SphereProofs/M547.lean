import SphereTasks.Part5
import SphereWork.M547.CriticalC
import SphereWork.M547.BridgeC

namespace Sphere.Proofs
open Sphere.Tasks
open Sphere.Work.M547C

theorem verifiedM547 (hM535 : M535) : M547 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp0 hp1
    exact ⟨finiteSpectrum_criticalMix hp0 hp1, heightCoef_criticalMix p hp0 hp1⟩
  · have hdata : quarticData (criticalMix (1 / 20)) = (mixAval 1 20, mixBval 1 20) :=
      quarticData_criticalMix_20
    have hA := mixAval_20_bounds
    have hB := mixBval_20_bounds
    simp only [hdata]
    exact ⟨hA.1, hA.2, hB.1, hB.2⟩
  · have hdata : quarticData (criticalMix (1 / 5)) = (mixAval 1 5, mixBval 1 5) :=
      quarticData_criticalMix_5
    have hA := mixAval_5_bounds
    have hB := mixBval_5_bounds
    simp only [hdata]
    exact ⟨hA.1, hA.2, hB.1, hB.2⟩

end Sphere.Proofs
