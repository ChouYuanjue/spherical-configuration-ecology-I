import SphereWork.M604.Slab4_SG1_Data

namespace Sphere.Work.M604

private def S4_SG1_cqs7_0 : List Mon4 := [⟨6, 2, 0, 2301846793887966464⟩, ⟨6, 2, 1, -6393343263783463936⟩, ⟨6, 2, 2, 8434156287290557440⟩, ⟨6, 3, 0, 4711280679121435648⟩, ⟨6, 3, 1, -1864998445587751936⟩, ⟨6, 4, 0, 3911042002797983744⟩, ⟨7, 1, 0, 871284650511936384⟩, ⟨7, 1, 1, -593476725746537472⟩, ⟨7, 1, 2, -461684731757387776⟩, ⟨7, 2, 0, -762011678402044928⟩, ⟨7, 2, 1, 1368786042796334592⟩, ⟨7, 3, 0, -2750599487474014208⟩]
private def S4_SG1_cqs7_1 : List Mon4 := [⟨8, 0, 0, 115495416954085872⟩, ⟨8, 0, 1, 56037747424398304⟩, ⟨8, 0, 2, 1269807730056356864⟩, ⟨8, 1, 0, -1870287155669906528⟩, ⟨8, 1, 1, 4618436244451389696⟩, ⟨8, 2, 0, 1452821989004578176⟩, ⟨9, 0, 0, -624310952182728320⟩, ⟨9, 0, 1, -519885910818512512⟩, ⟨9, 1, 0, -519848692853462720⟩, ⟨10, 0, 0, 1323164288762037504⟩]
def S4_SG1_cqs7_qs : List (List Mon4) := [S4_SG1_cqs7_0, S4_SG1_cqs7_1]

private theorem S4_SG1_R7_rb_ok :
    rowBatchOK S4_SG1_W S4_SG1_Bs S4_SG1_dk 49 ((S4_SG1_Ms.drop 49).take 7) ((S4_SG1_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SG1_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SG1_W (S4_SG1_Ms.getD i []) (S4_SG1_Bs.getD i []) S4_SG1_Bs S4_SG1_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SG1_R7_rb_ok

lemma S4_SG1_R7_poly :
    eqS (symUpperSlice 49 7 S4_SG1_Z S4_SG1_Ms) (toSTreeM S4_SG1_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
