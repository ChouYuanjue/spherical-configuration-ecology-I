import SphereWork.M604.Slab4_SG0_Data

namespace Sphere.Work.M604

private def S4_SG0_cqs20_0 : List Mon4 := [⟨10, 0, 0, 1065740942541798930190329934080⟩, ⟨10, 0, 1, -125420801820360810111333216000⟩, ⟨10, 0, 2, 246654136428176346311135232000⟩, ⟨10, 1, 0, -125424594119189013716057760000⟩, ⟨10, 1, 1, 26253727889256000246472128000⟩, ⟨10, 2, 0, 246625509330603796790605824000⟩, ⟨11, 0, 0, 1473614371624742499691234080000⟩, ⟨12, 0, 0, 616344095282676531580046160000⟩]
def S4_SG0_cqs20_qs : List (List Mon4) := [S4_SG0_cqs20_0]

private theorem S4_SG0_R20_rb_ok :
    rowBatchOK S4_SG0_W S4_SG0_Bs S4_SG0_dk 80 ((S4_SG0_Ms.drop 80).take 4) ((S4_SG0_Bs.drop 80).take 4) = true := by decide +kernel

lemma S4_SG0_R20_rows :
    ∀ i, 80 ≤ i → i < 84 → rowOK S4_SG0_W (S4_SG0_Ms.getD i []) (S4_SG0_Bs.getD i []) S4_SG0_Bs S4_SG0_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SG0_R20_rb_ok

lemma S4_SG0_R20_poly :
    eqS (symUpperSlice 80 4 S4_SG0_Z S4_SG0_Ms) (toSTreeM S4_SG0_cqs20_qs) = true := by decide +kernel

end Sphere.Work.M604
