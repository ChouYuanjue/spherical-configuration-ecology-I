import SphereWork.M604.Slab4_SB5_Data

namespace Sphere.Work.M604

private def S4_SB5_cqs7_0 : List Mon4 := [⟨6, 2, 0, 452370354453316416⟩, ⟨6, 2, 1, -560573698985186944⟩, ⟨6, 2, 2, 662067763041927424⟩, ⟨6, 3, 0, 909441790411849472⟩, ⟨6, 3, 1, -176321412126712064⟩, ⟨6, 4, 0, 725573337743411072⟩, ⟨7, 1, 0, 511743813476656448⟩, ⟨7, 1, 1, 287850063278099264⟩, ⟨7, 1, 2, -425831771454199360⟩, ⟨7, 2, 0, 740565445531860992⟩, ⟨7, 2, 1, 946966833163270864⟩, ⟨7, 3, 0, 313381840831197120⟩]
private def S4_SB5_cqs7_1 : List Mon4 := [⟨8, 0, 0, 164128506613047808⟩, ⟨8, 0, 1, 373602070936708800⟩, ⟨8, 0, 2, 282555900562461824⟩, ⟨8, 1, 0, 737150704666803808⟩, ⟨8, 1, 1, -126324935643619040⟩, ⟨8, 2, 0, 690430929963064224⟩, ⟨9, 0, 0, 322280042798479744⟩, ⟨9, 0, 1, 405662654600468480⟩, ⟨9, 1, 0, 226746593666666208⟩, ⟨10, 0, 0, 168217338943499168⟩]
def S4_SB5_cqs7_qs : List (List Mon4) := [S4_SB5_cqs7_0, S4_SB5_cqs7_1]

private theorem S4_SB5_R7_rb_ok :
    rowBatchOK S4_SB5_W S4_SB5_Bs S4_SB5_dk 49 ((S4_SB5_Ms.drop 49).take 7) ((S4_SB5_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SB5_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SB5_W (S4_SB5_Ms.getD i []) (S4_SB5_Bs.getD i []) S4_SB5_Bs S4_SB5_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SB5_R7_rb_ok

lemma S4_SB5_R7_poly :
    eqS (symUpperSlice 49 7 S4_SB5_Z S4_SB5_Ms) (toSTreeM S4_SB5_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
