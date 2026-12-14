import SphereWork.M604.Slab4_SB6_Data

namespace Sphere.Work.M604

private def S4_SB6_cqs7_0 : List Mon4 := [⟨6, 2, 0, 595094749730883200⟩, ⟨6, 2, 1, -770859946019930368⟩, ⟨6, 2, 2, 535053731950680896⟩, ⟨6, 3, 0, 1167536817530542080⟩, ⟨6, 3, 1, -343498727814220736⟩, ⟨6, 4, 0, 1006659097628518656⟩, ⟨7, 1, 0, 524667024316152512⟩, ⟨7, 1, 1, 118099959871239040⟩, ⟨7, 1, 2, -254715015368050944⟩, ⟨7, 2, 0, 1204584249799618176⟩, ⟨7, 2, 1, 54439383799605888⟩, ⟨7, 3, 0, 1129232431477865984⟩]
private def S4_SB6_cqs7_1 : List Mon4 := [⟨8, 0, 0, 261119815266137568⟩, ⟨8, 0, 1, 231790750824593120⟩, ⟨8, 0, 2, 111320026012931024⟩, ⟨8, 1, 0, 819234394361246784⟩, ⟨8, 1, 1, 90610396521015968⟩, ⟨8, 2, 0, 880485660511443584⟩, ⟨9, 0, 0, 579937049008753024⟩, ⟨9, 0, 1, 146874422454627584⟩, ⟨9, 1, 0, 533694341911709632⟩, ⟨10, 0, 0, 395652424642645184⟩]
def S4_SB6_cqs7_qs : List (List Mon4) := [S4_SB6_cqs7_0, S4_SB6_cqs7_1]

private theorem S4_SB6_R7_rb_ok :
    rowBatchOK S4_SB6_W S4_SB6_Bs S4_SB6_dk 49 ((S4_SB6_Ms.drop 49).take 7) ((S4_SB6_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SB6_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SB6_W (S4_SB6_Ms.getD i []) (S4_SB6_Bs.getD i []) S4_SB6_Bs S4_SB6_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SB6_R7_rb_ok

lemma S4_SB6_R7_poly :
    eqS (symUpperSlice 49 7 S4_SB6_Z S4_SB6_Ms) (toSTreeM S4_SB6_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
