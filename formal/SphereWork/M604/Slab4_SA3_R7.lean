import SphereWork.M604.Slab4_SA3_Data

namespace Sphere.Work.M604

private def S4_SA3_cqs7_0 : List Mon4 := [⟨6, 2, 0, 1500810497036922880⟩, ⟨6, 2, 1, -468907846650015872⟩, ⟨6, 2, 2, 2612290191383987200⟩, ⟨6, 3, 0, -107624213987074192⟩, ⟨6, 3, 1, 177822419414501408⟩, ⟨6, 4, 0, 1100133243224320000⟩, ⟨7, 1, 0, 26842327725430128⟩, ⟨7, 1, 1, -234233538502709040⟩, ⟨7, 1, 2, 876174925460954624⟩, ⟨7, 2, 0, 1707245950480699132⟩, ⟨7, 2, 1, 813347058069555488⟩, ⟨7, 3, 0, -24368027748029896⟩]
private def S4_SA3_cqs7_1 : List Mon4 := [⟨8, 0, 0, 1482112647309006080⟩, ⟨8, 0, 1, -61777471150958120⟩, ⟨8, 0, 2, 1139755443608566912⟩, ⟨8, 1, 0, -81761396216226348⟩, ⟨8, 1, 1, 813039677492371104⟩, ⟨8, 2, 0, 1356693919073770672⟩, ⟨9, 0, 0, 1520695893197316608⟩, ⟨9, 0, 1, 75814528465634256⟩, ⟨9, 1, 0, 251183296839617952⟩, ⟨10, 0, 0, 1842465324383683328⟩]
def S4_SA3_cqs7_qs : List (List Mon4) := [S4_SA3_cqs7_0, S4_SA3_cqs7_1]

private theorem S4_SA3_R7_rb_ok :
    rowBatchOK S4_SA3_W S4_SA3_Bs S4_SA3_dk 49 ((S4_SA3_Ms.drop 49).take 7) ((S4_SA3_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SA3_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SA3_W (S4_SA3_Ms.getD i []) (S4_SA3_Bs.getD i []) S4_SA3_Bs S4_SA3_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SA3_R7_rb_ok

lemma S4_SA3_R7_poly :
    eqS (symUpperSlice 49 7 S4_SA3_Z S4_SA3_Ms) (toSTreeM S4_SA3_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
