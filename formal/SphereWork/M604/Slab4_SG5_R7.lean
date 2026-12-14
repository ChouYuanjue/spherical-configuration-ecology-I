import SphereWork.M604.Slab4_SG5_Data

namespace Sphere.Work.M604

private def S4_SG5_cqs7_0 : List Mon4 := [⟨6, 2, 0, 16819850656953090⟩, ⟨6, 2, 1, 96950922114685184⟩, ⟨6, 2, 2, 263678644337531552⟩, ⟨6, 3, 0, 61059014597297496⟩, ⟨6, 3, 1, 107093434517465792⟩, ⟨6, 4, 0, 82855520710875696⟩, ⟨7, 1, 0, 22379289378551708⟩, ⟨7, 1, 1, 111562426794336524⟩, ⟨7, 1, 2, 192014146307589632⟩, ⟨7, 2, 0, 41493278947475508⟩, ⟨7, 2, 1, 129383948007833400⟩, ⟨7, 3, 0, -114855497437622⟩]
private def S4_SG5_cqs7_1 : List Mon4 := [⟨8, 0, 0, 10577553245509582⟩, ⟨8, 0, 1, 33428664070377244⟩, ⟨8, 0, 2, 38689640852101656⟩, ⟨8, 1, 0, 84329830966078902⟩, ⟨8, 1, 1, 253429058095412416⟩, ⟨8, 2, 0, 119113091766824852⟩, ⟨9, 0, 0, 55860023751648152⟩, ⟨9, 0, 1, 83236891269710832⟩, ⟨9, 1, 0, 37321113496641048⟩, ⟨10, 0, 0, 80423844155101936⟩]
def S4_SG5_cqs7_qs : List (List Mon4) := [S4_SG5_cqs7_0, S4_SG5_cqs7_1]

private theorem S4_SG5_R7_rb_ok :
    rowBatchOK S4_SG5_W S4_SG5_Bs S4_SG5_dk 49 ((S4_SG5_Ms.drop 49).take 7) ((S4_SG5_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SG5_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SG5_W (S4_SG5_Ms.getD i []) (S4_SG5_Bs.getD i []) S4_SG5_Bs S4_SG5_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SG5_R7_rb_ok

lemma S4_SG5_R7_poly :
    eqS (symUpperSlice 49 7 S4_SG5_Z S4_SG5_Ms) (toSTreeM S4_SG5_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
