import SphereWork.M547.MixC
import SphereWork.M547.FinalIvc

namespace Sphere.Work.M547C
noncomputable section
open Sphere Sphere.Tasks
open Sphere.Work.M547

lemma critC5_20_eq : critC5 (1 / 20) = mixC5 1 20 := by
  unfold critC5 mixC5
  norm_num

lemma critC200_20_eq : critC200 (1 / 20) = mixC200 1 20 := by
  unfold critC200 mixC200
  norm_num

lemma critC5_5_eq : critC5 (1 / 5) = mixC5 1 5 := by
  unfold critC5 mixC5
  norm_num

lemma critC200_5_eq : critC200 (1 / 5) = mixC200 1 5 := by
  unfold critC200 mixC200
  norm_num

lemma quarticData_criticalMix_20 :
    quarticData (criticalMix (1 / 20)) = (mixAval 1 20, mixBval 1 20) := by
  rw [quarticData_criticalMix (1 / 20)]
  dsimp only
  rw [critC5_20_eq, critC200_20_eq]
  unfold mixAval mixBval mixRval mixUval mixP4val mixDval mixCval mixC5 mixC200
  rfl

lemma quarticData_criticalMix_5 :
    quarticData (criticalMix (1 / 5)) = (mixAval 1 5, mixBval 1 5) := by
  rw [quarticData_criticalMix (1 / 5)]
  dsimp only
  rw [critC5_5_eq, critC200_5_eq]
  unfold mixAval mixBval mixRval mixUval mixP4val mixDval mixCval mixC5 mixC200
  rfl

end
end Sphere.Work.M547C
