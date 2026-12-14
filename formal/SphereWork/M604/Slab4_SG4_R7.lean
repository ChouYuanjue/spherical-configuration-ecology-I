import SphereWork.M604.Slab4_SG4_Data

namespace Sphere.Work.M604

private def S4_SG4_cqs7_0 : List Mon4 := [⟨6, 2, 0, 122973510427434240⟩, ⟨6, 2, 1, 480217249582609472⟩, ⟨6, 2, 2, 511498587045640640⟩, ⟨6, 3, 0, 179315328801316320⟩, ⟨6, 3, 1, 367343400001967360⟩, ⟨6, 4, 0, 121778252136950048⟩, ⟨7, 1, 0, 149717465251358784⟩, ⟨7, 1, 1, 531578896569208000⟩, ⟨7, 1, 2, 507033758224183168⟩, ⟨7, 2, 0, 380395015689724864⟩, ⟨7, 2, 1, 636527482557162240⟩, ⟨7, 3, 0, 129804366500631568⟩]
private def S4_SG4_cqs7_1 : List Mon4 := [⟨8, 0, 0, 49227659287898384⟩, ⟨8, 0, 1, 141556004412070496⟩, ⟨8, 0, 2, 147129445564924928⟩, ⟨8, 1, 0, 267345935853200784⟩, ⟨8, 1, 1, 524742803299863968⟩, ⟨8, 2, 0, 344334827707318080⟩, ⟨9, 0, 0, 100793427811819920⟩, ⟨9, 0, 1, 70229343582088744⟩, ⟨9, 1, 0, 70253322482290952⟩, ⟨10, 0, 0, 88747627941581952⟩]
def S4_SG4_cqs7_qs : List (List Mon4) := [S4_SG4_cqs7_0, S4_SG4_cqs7_1]

private theorem S4_SG4_R7_rb_ok :
    rowBatchOK S4_SG4_W S4_SG4_Bs S4_SG4_dk 49 ((S4_SG4_Ms.drop 49).take 7) ((S4_SG4_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SG4_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SG4_W (S4_SG4_Ms.getD i []) (S4_SG4_Bs.getD i []) S4_SG4_Bs S4_SG4_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SG4_R7_rb_ok

lemma S4_SG4_R7_poly :
    eqS (symUpperSlice 49 7 S4_SG4_Z S4_SG4_Ms) (toSTreeM S4_SG4_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
