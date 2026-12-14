import SphereWork.M604.Slab4_SB3_Data

namespace Sphere.Work.M604

private def S4_SB3_cqs7_0 : List Mon4 := [⟨6, 2, 0, 1963532491887043840⟩, ⟨6, 2, 1, -1986521802240148992⟩, ⟨6, 2, 2, 3195132526989064192⟩, ⟨6, 3, 0, 3678467285170590208⟩, ⟨6, 3, 1, -496657152233643840⟩, ⟨6, 4, 0, 2739991313775363072⟩, ⟨7, 1, 0, 2774313846725145600⟩, ⟨7, 1, 1, -2306671267634351360⟩, ⟨7, 1, 2, 116145652635775456⟩, ⟨7, 2, 0, 4267397493345574912⟩, ⟨7, 2, 1, -2783703904861964384⟩, ⟨7, 3, 0, 2004705476914642176⟩]
private def S4_SB3_cqs7_1 : List Mon4 := [⟨8, 0, 0, 1953190980029607680⟩, ⟨8, 0, 1, -5779441023984090112⟩, ⟨8, 0, 2, 7490848886138087424⟩, ⟨8, 1, 0, 1322685439199497984⟩, ⟨8, 1, 1, 1440215935222670040⟩, ⟨8, 2, 0, 1554162149026969600⟩, ⟨9, 0, 0, 993152241794586752⟩, ⟨9, 0, 1, -1182230269146864640⟩, ⟨9, 1, 0, 198488116975110208⟩, ⟨10, 0, 0, 313553561395695936⟩]
def S4_SB3_cqs7_qs : List (List Mon4) := [S4_SB3_cqs7_0, S4_SB3_cqs7_1]

private theorem S4_SB3_R7_rb_ok :
    rowBatchOK S4_SB3_W S4_SB3_Bs S4_SB3_dk 49 ((S4_SB3_Ms.drop 49).take 7) ((S4_SB3_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SB3_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SB3_W (S4_SB3_Ms.getD i []) (S4_SB3_Bs.getD i []) S4_SB3_Bs S4_SB3_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SB3_R7_rb_ok

lemma S4_SB3_R7_poly :
    eqS (symUpperSlice 49 7 S4_SB3_Z S4_SB3_Ms) (toSTreeM S4_SB3_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
