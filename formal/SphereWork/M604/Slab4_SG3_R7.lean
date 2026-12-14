import SphereWork.M604.Slab4_SG3_Data

namespace Sphere.Work.M604

private def S4_SG3_cqs7_0 : List Mon4 := [⟨6, 2, 0, 998735784067807488⟩, ⟨6, 2, 1, -2301395734129636608⟩, ⟨6, 2, 2, 2118997584026604032⟩, ⟨6, 3, 0, 1111631926565051136⟩, ⟨6, 3, 1, -1535680644431895552⟩, ⟨6, 4, 0, 1816518658925543680⟩, ⟨7, 1, 0, 1482619731427982080⟩, ⟨7, 1, 1, -2729407536702648448⟩, ⟨7, 1, 2, 2215845846217005568⟩, ⟨7, 2, 0, 1880844727950741760⟩, ⟨7, 2, 1, 2460680431370280768⟩, ⟨7, 3, 0, -783932622681294848⟩]
private def S4_SG3_cqs7_1 : List Mon4 := [⟨8, 0, 0, 1119952285188389376⟩, ⟨8, 0, 1, -205884203123035648⟩, ⟨8, 0, 2, 3207486306606339072⟩, ⟨8, 1, 0, 713100473760447744⟩, ⟨8, 1, 1, -2157334797798255744⟩, ⟨8, 2, 0, 2710823765709239680⟩, ⟨9, 0, 0, 2257327844026066944⟩, ⟨9, 0, 1, 1441174095962080256⟩, ⟨9, 1, 0, -720094315519493248⟩, ⟨10, 0, 0, 1417436379755451904⟩]
def S4_SG3_cqs7_qs : List (List Mon4) := [S4_SG3_cqs7_0, S4_SG3_cqs7_1]

private theorem S4_SG3_R7_rb_ok :
    rowBatchOK S4_SG3_W S4_SG3_Bs S4_SG3_dk 49 ((S4_SG3_Ms.drop 49).take 7) ((S4_SG3_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SG3_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SG3_W (S4_SG3_Ms.getD i []) (S4_SG3_Bs.getD i []) S4_SG3_Bs S4_SG3_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SG3_R7_rb_ok

lemma S4_SG3_R7_poly :
    eqS (symUpperSlice 49 7 S4_SG3_Z S4_SG3_Ms) (toSTreeM S4_SG3_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
