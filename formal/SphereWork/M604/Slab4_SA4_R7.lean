import SphereWork.M604.Slab4_SA4_Data

namespace Sphere.Work.M604

private def S4_SA4_cqs7_0 : List Mon4 := [⟨6, 2, 0, 1525525095338556672⟩, ⟨6, 2, 1, -378232012898616960⟩, ⟨6, 2, 2, 2613138781368996864⟩, ⟨6, 3, 0, -158299785286280992⟩, ⟨6, 3, 1, -240830387574644768⟩, ⟨6, 4, 0, 1230578681369168128⟩, ⟨7, 1, 0, -31308431838837672⟩, ⟨7, 1, 1, -233885786658132160⟩, ⟨7, 1, 2, 766175387883952384⟩, ⟨7, 2, 0, 1637395891479012472⟩, ⟨7, 2, 1, 891532918670397972⟩, ⟨7, 3, 0, -115774962747605776⟩]
private def S4_SA4_cqs7_1 : List Mon4 := [⟨8, 0, 0, 1482141381065214976⟩, ⟨8, 0, 1, -2676996612725458⟩, ⟨8, 0, 2, 1288385845482107648⟩, ⟨8, 1, 0, -260877048932034624⟩, ⟨8, 1, 1, 813222665361586768⟩, ⟨8, 2, 0, 782241384683101696⟩, ⟨9, 0, 0, 1520688600807463168⟩, ⟨9, 0, 1, 251146937275422368⟩, ⟨9, 1, 0, 75923991505207792⟩, ⟨10, 0, 0, 1842319986183545856⟩]
def S4_SA4_cqs7_qs : List (List Mon4) := [S4_SA4_cqs7_0, S4_SA4_cqs7_1]

private theorem S4_SA4_R7_rb_ok :
    rowBatchOK S4_SA4_W S4_SA4_Bs S4_SA4_dk 49 ((S4_SA4_Ms.drop 49).take 7) ((S4_SA4_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SA4_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SA4_W (S4_SA4_Ms.getD i []) (S4_SA4_Bs.getD i []) S4_SA4_Bs S4_SA4_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SA4_R7_rb_ok

lemma S4_SA4_R7_poly :
    eqS (symUpperSlice 49 7 S4_SA4_Z S4_SA4_Ms) (toSTreeM S4_SA4_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
