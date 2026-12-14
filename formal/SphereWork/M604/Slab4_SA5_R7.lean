import SphereWork.M604.Slab4_SA5_Data

namespace Sphere.Work.M604

private def S4_SA5_cqs7_0 : List Mon4 := [⟨6, 2, 0, 1563779171241260544⟩, ⟨6, 2, 1, -543432506978526528⟩, ⟨6, 2, 2, 2533106067220713984⟩, ⟨6, 3, 0, -63665168406522064⟩, ⟨6, 3, 1, -489861292121836480⟩, ⟨6, 4, 0, 1152538992220025344⟩, ⟨7, 1, 0, 17945760488889420⟩, ⟨7, 1, 1, -258488239193053248⟩, ⟨7, 1, 2, 624914319148589312⟩, ⟨7, 2, 0, 1607344416042097280⟩, ⟨7, 2, 1, 946129921262843992⟩, ⟨7, 3, 0, -160020627544209984⟩]
private def S4_SA5_cqs7_1 : List Mon4 := [⟨8, 0, 0, 1482123741077679616⟩, ⟨8, 0, 1, 52827957621282248⟩, ⟨8, 0, 2, 1137762422182969216⟩, ⟨8, 1, 0, -184203584504189274⟩, ⟨8, 1, 1, 976386715395750720⟩, ⟨8, 2, 0, 646121011761712640⟩, ⟨9, 0, 0, 1534756423236825600⟩, ⟨9, 0, 1, 303794502467636416⟩, ⟨9, 1, 0, 250797807424297056⟩, ⟨10, 0, 0, 1924213448346131200⟩]
def S4_SA5_cqs7_qs : List (List Mon4) := [S4_SA5_cqs7_0, S4_SA5_cqs7_1]

private theorem S4_SA5_R7_rb_ok :
    rowBatchOK S4_SA5_W S4_SA5_Bs S4_SA5_dk 49 ((S4_SA5_Ms.drop 49).take 7) ((S4_SA5_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SA5_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SA5_W (S4_SA5_Ms.getD i []) (S4_SA5_Bs.getD i []) S4_SA5_Bs S4_SA5_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SA5_R7_rb_ok

lemma S4_SA5_R7_poly :
    eqS (symUpperSlice 49 7 S4_SA5_Z S4_SA5_Ms) (toSTreeM S4_SA5_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
