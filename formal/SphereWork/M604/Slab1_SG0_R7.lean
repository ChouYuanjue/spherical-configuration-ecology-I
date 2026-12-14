import SphereWork.M604.Slab1_SG0_Data

namespace Sphere.Work.M604

private def S1_SG0_cqs7_0 : List Mon4 := [⟨6, 2, 0, 395065191424086758843468200⟩, ⟨6, 2, 1, -83897364722855907638415000⟩, ⟨6, 2, 2, 178476887797622886151680000⟩, ⟨6, 3, 0, 117379298038213454713470000⟩, ⟨6, 3, 1, 63733029954702786933255000⟩, ⟨6, 4, 0, 104447099384525102325120000⟩, ⟨7, 1, 0, 85205817376179248300151600⟩, ⟨7, 1, 1, -53552052596665201498920000⟩, ⟨7, 1, 2, -43023099195665260832160000⟩, ⟨7, 2, 0, 133604361952227190184160000⟩, ⟨7, 2, 1, -9513377697743849529600000⟩, ⟨7, 3, 0, -419471190006130972710000⟩]
private def S1_SG0_cqs7_1 : List Mon4 := [⟨8, 0, 0, 63908608041512861343516800⟩, ⟨8, 0, 1, 7324534489727286992160000⟩, ⟨8, 0, 2, 52308458525822874735360000⟩, ⟨8, 1, 0, -25755814708012443714660000⟩, ⟨8, 1, 1, 0⟩, ⟨8, 2, 0, 0⟩, ⟨9, 0, 0, 72939095773332310081560000⟩, ⟨10, 0, 0, 39240140150401159449480000⟩]
def S1_SG0_cqs7_qs : List (List Mon4) := [S1_SG0_cqs7_0, S1_SG0_cqs7_1]

private theorem S1_SG0_R7_rb_ok :
    rowBatchOK S1_SG0_W S1_SG0_Bs S1_SG0_dk 49 ((S1_SG0_Ms.drop 49).take 7) ((S1_SG0_Bs.drop 49).take 7) = true := by decide +kernel

lemma S1_SG0_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S1_SG0_W (S1_SG0_Ms.getD i []) (S1_SG0_Bs.getD i []) S1_SG0_Bs S1_SG0_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S1_SG0_R7_rb_ok

lemma S1_SG0_R7_poly :
    eqS (symUpperSlice 49 7 S1_SG0_Z S1_SG0_Ms) (toSTreeM S1_SG0_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
