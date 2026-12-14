import SphereWork.M604.Slab4_SB0_Data

namespace Sphere.Work.M604

private def S4_SB0_cqs20_0 : List Mon4 := [⟨10, 0, 0, 2807863355444597558174127988080⟩, ⟨10, 0, 1, -422156953436652337482222336000⟩, ⟨10, 0, 2, 736488365844003169470087168000⟩, ⟨10, 1, 0, -152248644731996375297720832000⟩, ⟨10, 1, 1, 589908263925020956210132992000⟩, ⟨10, 2, 0, 993280779565447373103882240000⟩, ⟨11, 0, 0, 2840182872442525213984003932000⟩, ⟨12, 0, 0, 809383524357571334418462138000⟩]
def S4_SB0_cqs20_qs : List (List Mon4) := [S4_SB0_cqs20_0]

private theorem S4_SB0_R20_rb_ok :
    rowBatchOK S4_SB0_W S4_SB0_Bs S4_SB0_dk 80 ((S4_SB0_Ms.drop 80).take 4) ((S4_SB0_Bs.drop 80).take 4) = true := by decide +kernel

lemma S4_SB0_R20_rows :
    ∀ i, 80 ≤ i → i < 84 → rowOK S4_SB0_W (S4_SB0_Ms.getD i []) (S4_SB0_Bs.getD i []) S4_SB0_Bs S4_SB0_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SB0_R20_rb_ok

lemma S4_SB0_R20_poly :
    eqS (symUpperSlice 80 4 S4_SB0_Z S4_SB0_Ms) (toSTreeM S4_SB0_cqs20_qs) = true := by decide +kernel

end Sphere.Work.M604
