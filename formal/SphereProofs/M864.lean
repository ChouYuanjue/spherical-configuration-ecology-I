import SphereTasks.Part8C
import SphereWork.M864.OuterRankFinal

namespace Sphere.Proofs
open Sphere.Tasks
open Sphere.Proofs.M864Work

theorem verifiedM864 (hM862 : M862) (hM863 : M863) (hM855 : M855) (hM854 : M854) : M864 := by
  intro X hsmall hp hbr
  exact ⟨tangentRank7_le_four hM855 hM862 hM863 hsmall hp hbr,
    fun hout => tangentRank7_le_three_of_outerRank_six hM855 hM862 hM863 hsmall hp hbr hout⟩

end Sphere.Proofs
