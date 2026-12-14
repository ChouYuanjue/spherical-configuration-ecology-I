import SphereWork.M604.Slab4_SA1_Data

namespace Sphere.Work.M604

private def S4_SA1_cqs7_0 : List Mon4 := [⟨6, 2, 0, 2168312485277659648⟩, ⟨6, 2, 1, -588567098430311808⟩, ⟨6, 2, 2, 2453272821802543104⟩, ⟨6, 3, 0, 90537875897642432⟩, ⟨6, 3, 1, 368487713812899648⟩, ⟨6, 4, 0, 2121022925916618752⟩, ⟨7, 1, 0, 325234884610520960⟩, ⟨7, 1, 1, -1221998890485581696⟩, ⟨7, 1, 2, 903492714808362496⟩, ⟨7, 2, 0, -679378653140959232⟩, ⟨7, 2, 1, 801063340034231696⟩, ⟨7, 3, 0, 163185127354223488⟩]
private def S4_SA1_cqs7_1 : List Mon4 := [⟨8, 0, 0, 1609821417901564672⟩, ⟨8, 0, 1, -416176775610426432⟩, ⟨8, 0, 2, 2487373521603952128⟩, ⟨8, 1, 0, -918112171025315584⟩, ⟨8, 1, 1, 1402996094061069440⟩, ⟨8, 2, 0, 3198603256525053312⟩, ⟨9, 0, 0, 1053197296959763968⟩, ⟨9, 0, 1, 805320220766823680⟩, ⟨9, 1, 0, 807016247760530688⟩, ⟨10, 0, 0, 1733897245573630464⟩]
def S4_SA1_cqs7_qs : List (List Mon4) := [S4_SA1_cqs7_0, S4_SA1_cqs7_1]

private theorem S4_SA1_R7_rb_ok :
    rowBatchOK S4_SA1_W S4_SA1_Bs S4_SA1_dk 49 ((S4_SA1_Ms.drop 49).take 7) ((S4_SA1_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SA1_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SA1_W (S4_SA1_Ms.getD i []) (S4_SA1_Bs.getD i []) S4_SA1_Bs S4_SA1_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SA1_R7_rb_ok

lemma S4_SA1_R7_poly :
    eqS (symUpperSlice 49 7 S4_SA1_Z S4_SA1_Ms) (toSTreeM S4_SA1_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
