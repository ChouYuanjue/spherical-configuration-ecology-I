import SphereWork.M604.Slab2_SG0_Data

namespace Sphere.Work.M604

private def S2_SG0_cqs7_0 : List Mon4 := [⟨6, 2, 0, 178819185479206420982433600⟩, ⟨6, 2, 1, -28255171663997674360965000⟩, ⟨6, 2, 2, 122283675273097147089280000⟩, ⟨6, 3, 0, 85231846312412681399017500⟩, ⟨6, 3, 1, 34559202326593318854480000⟩, ⟨6, 4, 0, 64780320665062538984448000⟩, ⟨7, 1, 0, 44968922141549409721317600⟩, ⟨7, 1, 1, -15750867860744652335700000⟩, ⟨7, 1, 2, -9274239656391055005660000⟩, ⟨7, 2, 0, 65561950885870835476080000⟩, ⟨7, 2, 1, 63076247627493800700000⟩, ⟨7, 3, 0, 6266259311501489980680000⟩]
private def S2_SG0_cqs7_1 : List Mon4 := [⟨8, 0, 0, 26630506279345868825525600⟩, ⟨8, 0, 1, 7862331808466221536450000⟩, ⟨8, 0, 2, 28953432403382591744640000⟩, ⟨8, 1, 0, -3424961952114098055660000⟩, ⟨8, 1, 1, 0⟩, ⟨8, 2, 0, 0⟩, ⟨9, 0, 0, 33951326254185528388200000⟩, ⟨10, 0, 0, 19080839186514569894430000⟩]
def S2_SG0_cqs7_qs : List (List Mon4) := [S2_SG0_cqs7_0, S2_SG0_cqs7_1]

private theorem S2_SG0_R7_rb_ok :
    rowBatchOK S2_SG0_W S2_SG0_Bs S2_SG0_dk 49 ((S2_SG0_Ms.drop 49).take 7) ((S2_SG0_Bs.drop 49).take 7) = true := by decide +kernel

lemma S2_SG0_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S2_SG0_W (S2_SG0_Ms.getD i []) (S2_SG0_Bs.getD i []) S2_SG0_Bs S2_SG0_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S2_SG0_R7_rb_ok

lemma S2_SG0_R7_poly :
    eqS (symUpperSlice 49 7 S2_SG0_Z S2_SG0_Ms) (toSTreeM S2_SG0_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
