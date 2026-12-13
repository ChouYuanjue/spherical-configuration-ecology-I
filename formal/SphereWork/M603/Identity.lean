import SphereWork.M603.Minorant
import SphereWork.M603.FBlocks
import SphereWork.M603.S0
import SphereWork.M603.S1
import SphereWork.M603.S2
import SphereWork.M603.S3
import SphereWork.M603.S4
import SphereWork.M603.S5
import SphereWork.M603.S6
import SphereWork.M603.S7

namespace Sphere.Work.M603

open scoped BigOperators
open Sphere.Tasks

private lemma evalMM_map_swapUVM (u v t : ℝ) (qs : List (List Mon4)) :
    evalMM u v t (qs.map swapUVM) = evalMM v u t qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih => simp only [List.map_cons, evalMM_cons, evalM_swapUVM, ih]

private lemma evalMM_map_swapVTM (u v t : ℝ) (qs : List (List Mon4)) :
    evalMM u v t (qs.map swapVTM) = evalMM u t v qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih => simp only [List.map_cons, evalMM_cons, evalM_swapVTM, ih]

private lemma evalMM_map_rotLeftM (u v t : ℝ) (qs : List (List Mon4)) :
    evalMM u v t (qs.map rotLeftM) = evalMM v t u qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih => simp only [List.map_cons, evalMM_cons, evalM_rotLeftM, ih]

private lemma evalMM_map_evalXX1M (u v t : ℝ) (qs : List (List Mon4)) :
    evalMM u v t (qs.map evalXX1M) = evalMM u u 1 qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih => simp only [List.map_cons, evalMM_cons, evalM_evalXX1M, ih]

private lemma evalMM_map_scaleM (u v t : ℝ) (c : ℤ) (qs : List (List Mon4)) :
    evalMM u v t (qs.map (scaleM c)) = (c : ℝ) * evalMM u v t qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih => simp only [List.map_cons, evalMM_cons, evalM_scaleM, ih]; ring

private lemma evalMM_of_eqS {xs ys : List (List Mon4)}
    (hx : (xs.all fun ch => ch.all fun m => decide (m.i < 11 && m.j < 11 && m.k < 11)) = true)
    (hy : (ys.all fun ch => ch.all fun m => decide (m.i < 11 && m.j < 11 && m.k < 11)) = true)
    (hxL : xs.length ≤ 1024) (hyL : ys.length ≤ 1024)
    (heq : eqS (toSTreeM xs) (toSTreeM ys) = true) (u v t : ℝ) :
    evalMM u v t xs = evalMM u v t ys := by
  have hx' : ∀ ch ∈ xs, ∀ m ∈ ch, m.i < 11 ∧ m.j < 11 ∧ m.k < 11 := by
    intro ch hch m hm
    have hc := (List.all_eq_true.mp hx) ch hch
    have h := (List.all_eq_true.mp hc) m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hy' : ∀ ch ∈ ys, ∀ m ∈ ch, m.i < 11 ∧ m.j < 11 ∧ m.k < 11 := by
    intro ch hch m hm
    have hc := (List.all_eq_true.mp hy) ch hch
    have h := (List.all_eq_true.mp hc) m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  rw [← polyEval_toSTreeM u v t xs hx' hxL, ← polyEval_toSTreeM u v t ys hy' hyL]
  exact polyEval_eqS u v t (valid_toSTreeM xs) (valid_toSTreeM ys) heq

def e_num : ℤ := 1442699993130467
def e_den : ℤ := 140737488355328
def C_tot : ℤ := 498560152080148051525632000
private def C_H3 : ℤ := 9225216000
private def C_e21 : ℤ := 243368577093980786393088000
private def C_K111_6 : ℤ := 58121378782603680283740000

private def q0_M : List Mon4 := [⟨0, 0, 0, 1⟩]
private def q1_M : List Mon4 := [⟨0, 0, 1, 1⟩, ⟨1, 1, 0, -1⟩]
private def w_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨2, 0, 0, -1⟩, ⟨0, 2, 0, -1⟩, ⟨2, 2, 0, 1⟩]
private def q2_M : List Mon4 := mulListM [⟨0, 0, 0, 2⟩] (mulListM q1_M q1_M) ++ scaleM (-1) w_M
private def q3_M : List Mon4 := mulListM (scaleM 2 q1_M) q2_M ++ scaleM (-1) (mulListM w_M q1_M)

private lemma evalM_q0 (u v t : ℝ) : evalM u v t q0_M = projectedPower u v t 0 := by
  simp [q0_M, projectedPower, evalM]
private lemma evalM_q1 (u v t : ℝ) : evalM u v t q1_M = projectedPower u v t 1 := by
  simp [q1_M, projectedPower, evalM]; ring
private lemma evalM_w (u v t : ℝ) : evalM u v t w_M = (1 - u ^ 2) * (1 - v ^ 2) := by
  simp [w_M, evalM]; ring
private lemma evalM_q2 (u v t : ℝ) : evalM u v t q2_M = projectedPower u v t 2 := by
  simp only [q2_M, projectedPower, evalM_append, evalM_mulListM, evalM_scaleM, evalM_q1, evalM_w]
  simp [evalM]; ring
private lemma evalM_q3 (u v t : ℝ) : evalM u v t q3_M = projectedPower u v t 3 := by
  simp only [q3_M, projectedPower, evalM_append, evalM_mulListM, evalM_scaleM, evalM_q1, evalM_q2, evalM_w]
  ring

private def mulTermsByM (ys : List Mon4) (xs : List Mon4) : List (List Mon4) :=
  xs.map fun m => mulMonM m.c m.i m.j m.k ys

private lemma evalMM_mulTermsByM (u v t : ℝ) (ys xs : List Mon4) :
    evalMM u v t (mulTermsByM ys xs) = evalM u v t xs * evalM u v t ys := by
  induction xs with
  | nil => simp [mulTermsByM, evalMM, evalM]
  | cons m xs ih =>
    simp only [mulTermsByM] at ih ⊢
    simp only [List.map_cons, evalMM_cons, evalM_mulMonM, evalM_cons]
    rw [ih]; ring

private def F_raw_qs : List (List Mon4) :=
  mulTermsByM (scaleM 18018000 F0_MList) q0_M ++
  mulTermsByM (scaleM 9009000 F1_MList) q1_M ++
  mulTermsByM (scaleM 4504500 F2_MList) q2_M ++
  mulTermsByM (scaleM 18018000 F3_MList) q3_M

private def F_raw_c_0 : List Mon4 := [⟨0, 0, 0, -2603889082269480325320000⟩, ⟨0, 0, 1, 5897118202528442833944000⟩, ⟨0, 0, 2, 5942798549317047914496000⟩, ⟨0, 0, 3, 2150564541375684706272000⟩, ⟨0, 1, 0, 789358734922998330090000⟩, ⟨0, 1, 1, 805410272882749345812000⟩, ⟨0, 1, 2, -1265862813557032506816000⟩, ⟨0, 1, 3, -849741877824152721408000⟩]
private def F_raw_c_1 : List Mon4 := [⟨0, 2, 0, 5914912844227912709184000⟩, ⟨0, 2, 1, -936232348859617492683000⟩, ⟨0, 2, 2, -2757563812419638878656000⟩, ⟨0, 2, 3, 3365394519085274003328000⟩, ⟨0, 3, 0, 176339488996431627867000⟩, ⟨0, 3, 1, -774608606039152576692000⟩, ⟨0, 3, 2, 105095654299334604906000⟩, ⟨0, 4, 0, -4151326338984059595360000⟩]
private def F_raw_c_2 : List Mon4 := [⟨0, 4, 1, 1737483389024924084544000⟩, ⟨0, 5, 0, -3939941919203016914187000⟩, ⟨1, 0, 0, 789358734922998330090000⟩, ⟨1, 0, 1, 805410272882749345812000⟩, ⟨1, 0, 2, -1265862813557032506816000⟩, ⟨1, 0, 3, -849741877824152721408000⟩, ⟨1, 1, 0, -3505371713675460570942000⟩, ⟨1, 1, 1, -516746874134401838928000⟩]
private def F_raw_c_3 : List Mon4 := [⟨1, 1, 2, -6181803261716219789652000⟩, ⟨1, 1, 3, 661133373023768508864000⟩, ⟨1, 2, 0, -2462329380073940837460000⟩, ⟨1, 2, 1, 10951284892803015991230000⟩, ⟨1, 2, 2, 3136632170073612930720000⟩, ⟨1, 2, 3, 533269870054542765144000⟩, ⟨1, 3, 0, 4197373881427605095217000⟩, ⟨1, 3, 1, -6059110077592215724080000⟩]
private def F_raw_c_4 : List Mon4 := [⟨1, 3, 2, -10118570715148800288384000⟩, ⟨1, 4, 0, 1315784973090939194844000⟩, ⟨1, 4, 1, -17811054322828567378578000⟩, ⟨1, 5, 0, -1939760866708519943088000⟩, ⟨2, 0, 0, 5914912844227912709184000⟩, ⟨2, 0, 1, -936232348859617492683000⟩, ⟨2, 0, 2, -2757563812419638878656000⟩, ⟨2, 0, 3, 3365394519085274003328000⟩]
private def F_raw_c_5 : List Mon4 := [⟨2, 1, 0, -2462329380073940837460000⟩, ⟨2, 1, 1, 10951284892803015991230000⟩, ⟨2, 1, 2, 3136632170073612930720000⟩, ⟨2, 1, 3, 533269870054542765144000⟩, ⟨2, 2, 0, -4337643166761454870320000⟩, ⟨2, 2, 1, 6710145861844235210400000⟩, ⟨2, 2, 2, -703548759737218659264000⟩, ⟨2, 2, 3, 15956915896540492473600000⟩]
private def F_raw_c_6 : List Mon4 := [⟨2, 3, 0, -6571175263852543623279000⟩, ⟨2, 3, 1, -7563728339822005469118000⟩, ⟨2, 3, 2, -1648577203005261100572000⟩, ⟨2, 4, 0, -1783776194580456092016000⟩, ⟨2, 4, 1, 8658883788155142141600000⟩, ⟨2, 5, 0, -232028389000709484183000⟩, ⟨3, 0, 0, 176339488996431627867000⟩, ⟨3, 0, 1, -774608606039152576692000⟩]
private def F_raw_c_7 : List Mon4 := [⟨3, 0, 2, 105095654299334604906000⟩, ⟨3, 1, 0, 4197373881427605095217000⟩, ⟨3, 1, 1, -6059110077592215724080000⟩, ⟨3, 1, 2, -10118570715148800288384000⟩, ⟨3, 2, 0, -6571175263852543623279000⟩, ⟨3, 2, 1, -7563728339822005469118000⟩, ⟨3, 2, 2, -1648577203005261100572000⟩, ⟨3, 3, 0, 2254790248663259170363500⟩]
private def F_raw_c_8 : List Mon4 := [⟨3, 3, 1, 23785205494127717688048000⟩, ⟨3, 3, 2, -47868647241083112447003000⟩, ⟨3, 4, 0, 49950293180056617348000⟩, ⟨3, 4, 1, 28650064944025000313838000⟩, ⟨3, 5, 0, -9574011749881678957357500⟩, ⟨4, 0, 0, -4151326338984059595360000⟩, ⟨4, 0, 1, 1737483389024924084544000⟩, ⟨4, 1, 0, 1315784973090939194844000⟩]
private def F_raw_c_9 : List Mon4 := [⟨4, 1, 1, -17811054322828567378578000⟩, ⟨4, 2, 0, -1783776194580456092016000⟩, ⟨4, 2, 1, 8658883788155142141600000⟩, ⟨4, 3, 0, 49950293180056617348000⟩, ⟨4, 3, 1, 28650064944025000313838000⟩, ⟨4, 4, 0, -2630308313140051143600000⟩, ⟨4, 4, 1, 69748000480647905101686000⟩, ⟨4, 5, 0, 3495462522737330841696000⟩]
private def F_raw_c_10 : List Mon4 := [⟨5, 0, 0, -3939941919203016914187000⟩, ⟨5, 1, 0, -1939760866708519943088000⟩, ⟨5, 2, 0, -232028389000709484183000⟩, ⟨5, 3, 0, -9574011749881678957357500⟩, ⟨5, 4, 0, 3495462522737330841696000⟩, ⟨5, 5, 0, 6476060507841524294194500⟩]
private def F_raw_c_qs : List (List Mon4) := [F_raw_c_0, F_raw_c_1, F_raw_c_2, F_raw_c_3, F_raw_c_4, F_raw_c_5, F_raw_c_6, F_raw_c_7, F_raw_c_8, F_raw_c_9, F_raw_c_10]

private def K_canon_c_0 : List Mon4 := [⟨0, 0, 0, -15623334493616881951920000⟩, ⟨0, 0, 1, 14951671344748878988248000⟩, ⟨0, 0, 2, 35545248475545746665728000⟩, ⟨0, 0, 3, 5006487038737095924012000⟩, ⟨0, 0, 4, -16605305355936238381440000⟩, ⟨0, 0, 5, -15759767676812067656748000⟩, ⟨0, 1, 0, 14951671344748878988248000⟩, ⟨0, 1, 1, -3789102335819923758636000⟩]
private def K_canon_c_1 : List Mon4 := [⟨0, 1, 2, -9328849084981181673918000⟩, ⟨0, 1, 3, 5146046795128599594234000⟩, ⟨0, 1, 4, 6106536724231726558776000⟩, ⟨0, 1, 5, -3879521733417039886176000⟩, ⟨0, 2, 0, 35545248475545746665728000⟩, ⟨0, 2, 1, -9328849084981181673918000⟩, ⟨0, 2, 2, -19705541583201465255264000⟩, ⟨0, 2, 3, -6201370180935870030090000⟩]
private def K_canon_c_2 : List Mon4 := [⟨0, 2, 4, -3567552389160912184032000⟩, ⟨0, 2, 5, -464056778001418968366000⟩, ⟨0, 3, 0, 5006487038737095924012000⟩, ⟨0, 3, 1, 5146046795128599594234000⟩, ⟨0, 3, 2, -6201370180935870030090000⟩, ⟨0, 3, 3, 4509580497326518340727000⟩, ⟨0, 3, 4, 99900586360113234696000⟩, ⟨0, 3, 5, -19148023499763357914715000⟩]
private def K_canon_c_3 : List Mon4 := [⟨0, 4, 0, -16605305355936238381440000⟩, ⟨0, 4, 1, 6106536724231726558776000⟩, ⟨0, 4, 2, -3567552389160912184032000⟩, ⟨0, 4, 3, 99900586360113234696000⟩, ⟨0, 4, 4, -5260616626280102287200000⟩, ⟨0, 4, 5, 6990925045474661683392000⟩, ⟨0, 5, 0, -15759767676812067656748000⟩, ⟨0, 5, 1, -3879521733417039886176000⟩]
private def K_canon_c_4 : List Mon4 := [⟨0, 5, 2, -464056778001418968366000⟩, ⟨0, 5, 3, -19148023499763357914715000⟩, ⟨0, 5, 4, 6990925045474661683392000⟩, ⟨0, 5, 5, 12952121015683048588389000⟩, ⟨1, 0, 0, 14951671344748878988248000⟩, ⟨1, 0, 1, -3789102335819923758636000⟩, ⟨1, 0, 2, -9328849084981181673918000⟩, ⟨1, 0, 3, 5146046795128599594234000⟩]
private def K_canon_c_5 : List Mon4 := [⟨1, 0, 4, 6106536724231726558776000⟩, ⟨1, 0, 5, -3879521733417039886176000⟩, ⟨1, 1, 0, -3789102335819923758636000⟩, ⟨1, 1, 1, -3100481244806411033568000⟩, ⟨1, 1, 2, 31441533047779624385616000⟩, ⟨1, 1, 3, -22914173564321325878592000⟩, ⟨1, 1, 4, -71244217291314269514312000⟩, ⟨1, 2, 0, -9328849084981181673918000⟩]
private def K_canon_c_6 : List Mon4 := [⟨1, 2, 1, 31441533047779624385616000⟩, ⟨1, 2, 2, 25966820403982922143680000⟩, ⟨1, 2, 3, -34298058369832525984716000⟩, ⟨1, 2, 4, 17317767576310284283200000⟩, ⟨1, 3, 0, 5146046795128599594234000⟩, ⟨1, 3, 1, -22914173564321325878592000⟩, ⟨1, 3, 2, -34298058369832525984716000⟩, ⟨1, 3, 3, 47570410988255435376096000⟩]
private def K_canon_c_7 : List Mon4 := [⟨1, 3, 4, 57300129888050000627676000⟩, ⟨1, 4, 0, 6106536724231726558776000⟩, ⟨1, 4, 1, -71244217291314269514312000⟩, ⟨1, 4, 2, 17317767576310284283200000⟩, ⟨1, 4, 3, 57300129888050000627676000⟩, ⟨1, 4, 4, 139496000961295810203372000⟩, ⟨1, 5, 0, -3879521733417039886176000⟩, ⟨2, 0, 0, 35545248475545746665728000⟩]
private def K_canon_c_8 : List Mon4 := [⟨2, 0, 1, -9328849084981181673918000⟩, ⟨2, 0, 2, -19705541583201465255264000⟩, ⟨2, 0, 3, -6201370180935870030090000⟩, ⟨2, 0, 4, -3567552389160912184032000⟩, ⟨2, 0, 5, -464056778001418968366000⟩, ⟨2, 1, 0, -9328849084981181673918000⟩, ⟨2, 1, 1, 31441533047779624385616000⟩, ⟨2, 1, 2, 25966820403982922143680000⟩]
private def K_canon_c_9 : List Mon4 := [⟨2, 1, 3, -34298058369832525984716000⟩, ⟨2, 1, 4, 17317767576310284283200000⟩, ⟨2, 2, 0, -19705541583201465255264000⟩, ⟨2, 2, 1, 25966820403982922143680000⟩, ⟨2, 2, 2, -4221292558423311955584000⟩, ⟨2, 2, 3, 25319522981059940544912000⟩, ⟨2, 3, 0, -6201370180935870030090000⟩, ⟨2, 3, 1, -34298058369832525984716000⟩]
private def K_canon_c_10 : List Mon4 := [⟨2, 3, 2, 25319522981059940544912000⟩, ⟨2, 3, 3, -95737294482166224894006000⟩, ⟨2, 4, 0, -3567552389160912184032000⟩, ⟨2, 4, 1, 17317767576310284283200000⟩, ⟨2, 5, 0, -464056778001418968366000⟩, ⟨3, 0, 0, 5006487038737095924012000⟩, ⟨3, 0, 1, 5146046795128599594234000⟩, ⟨3, 0, 2, -6201370180935870030090000⟩]
private def K_canon_c_11 : List Mon4 := [⟨3, 0, 3, 4509580497326518340727000⟩, ⟨3, 0, 4, 99900586360113234696000⟩, ⟨3, 0, 5, -19148023499763357914715000⟩, ⟨3, 1, 0, 5146046795128599594234000⟩, ⟨3, 1, 1, -22914173564321325878592000⟩, ⟨3, 1, 2, -34298058369832525984716000⟩, ⟨3, 1, 3, 47570410988255435376096000⟩, ⟨3, 1, 4, 57300129888050000627676000⟩]
private def K_canon_c_12 : List Mon4 := [⟨3, 2, 0, -6201370180935870030090000⟩, ⟨3, 2, 1, -34298058369832525984716000⟩, ⟨3, 2, 2, 25319522981059940544912000⟩, ⟨3, 2, 3, -95737294482166224894006000⟩, ⟨3, 3, 0, 4509580497326518340727000⟩, ⟨3, 3, 1, 47570410988255435376096000⟩, ⟨3, 3, 2, -95737294482166224894006000⟩, ⟨3, 4, 0, 99900586360113234696000⟩]
private def K_canon_c_13 : List Mon4 := [⟨3, 4, 1, 57300129888050000627676000⟩, ⟨3, 5, 0, -19148023499763357914715000⟩, ⟨4, 0, 0, -16605305355936238381440000⟩, ⟨4, 0, 1, 6106536724231726558776000⟩, ⟨4, 0, 2, -3567552389160912184032000⟩, ⟨4, 0, 3, 99900586360113234696000⟩, ⟨4, 0, 4, -5260616626280102287200000⟩, ⟨4, 0, 5, 6990925045474661683392000⟩]
private def K_canon_c_14 : List Mon4 := [⟨4, 1, 0, 6106536724231726558776000⟩, ⟨4, 1, 1, -71244217291314269514312000⟩, ⟨4, 1, 2, 17317767576310284283200000⟩, ⟨4, 1, 3, 57300129888050000627676000⟩, ⟨4, 1, 4, 139496000961295810203372000⟩, ⟨4, 2, 0, -3567552389160912184032000⟩, ⟨4, 2, 1, 17317767576310284283200000⟩, ⟨4, 3, 0, 99900586360113234696000⟩]
private def K_canon_c_15 : List Mon4 := [⟨4, 3, 1, 57300129888050000627676000⟩, ⟨4, 4, 0, -5260616626280102287200000⟩, ⟨4, 4, 1, 139496000961295810203372000⟩, ⟨4, 5, 0, 6990925045474661683392000⟩, ⟨5, 0, 0, -15759767676812067656748000⟩, ⟨5, 0, 1, -3879521733417039886176000⟩, ⟨5, 0, 2, -464056778001418968366000⟩, ⟨5, 0, 3, -19148023499763357914715000⟩]
private def K_canon_c_16 : List Mon4 := [⟨5, 0, 4, 6990925045474661683392000⟩, ⟨5, 0, 5, 12952121015683048588389000⟩, ⟨5, 1, 0, -3879521733417039886176000⟩, ⟨5, 2, 0, -464056778001418968366000⟩, ⟨5, 3, 0, -19148023499763357914715000⟩, ⟨5, 4, 0, 6990925045474661683392000⟩, ⟨5, 5, 0, 12952121015683048588389000⟩]
private def K_canon_c_qs : List (List Mon4) := [K_canon_c_0, K_canon_c_1, K_canon_c_2, K_canon_c_3, K_canon_c_4, K_canon_c_5, K_canon_c_6, K_canon_c_7, K_canon_c_8, K_canon_c_9, K_canon_c_10, K_canon_c_11, K_canon_c_12, K_canon_c_13, K_canon_c_14, K_canon_c_15, K_canon_c_16]

private theorem F_raw_bnds :
    (F_raw_qs.all fun ch => ch.all fun m => decide (m.i < 11 && m.j < 11 && m.k < 11)) = true ∧
    F_raw_qs.length ≤ 1024 ∧
    (F_raw_c_qs.all fun ch => ch.all fun m => decide (m.i < 11 && m.j < 11 && m.k < 11)) = true ∧
    F_raw_c_qs.length ≤ 1024 := by decide +kernel

private theorem F_raw_eq_ok : eqS (toSTreeM F_raw_qs) (toSTreeM F_raw_c_qs) = true := by decide +kernel

private def K_from_canon_qs : List (List Mon4) :=
  F_raw_c_qs ++ F_raw_c_qs.map swapVTM ++ F_raw_c_qs.map swapUVM ++
  (F_raw_c_qs.map swapUVM).map rotLeftM ++ F_raw_c_qs.map rotLeftM ++
  (F_raw_c_qs.map rotLeftM).map rotLeftM

private theorem K_bnds :
    (K_from_canon_qs.all fun ch => ch.all fun m => decide (m.i < 11 && m.j < 11 && m.k < 11)) = true ∧
    K_from_canon_qs.length ≤ 1024 ∧
    (K_canon_c_qs.all fun ch => ch.all fun m => decide (m.i < 11 && m.j < 11 && m.k < 11)) = true ∧
    K_canon_c_qs.length ≤ 1024 := by decide +kernel

private theorem K_eq_ok : eqS (toSTreeM K_from_canon_qs) (toSTreeM K_canon_c_qs) = true := by decide +kernel

private theorem K111_ok : (K_canon_c_qs.map sumCoeffM).sum = 6 * C_K111_6 := by decide +kernel

private def g0_M : List Mon4 := [⟨0, 0, 0, 1⟩]
private def g1_M : List Mon4 := [⟨1, 0, 0, 10 * 2702700⟩, ⟨0, 0, 0, 9 * 2702700⟩]
private def g2_M : List Mon4 := [⟨0, 1, 0, 10 * 2702700⟩, ⟨0, 0, 0, 9 * 2702700⟩]
private def g3_M : List Mon4 := [⟨0, 0, 1, 10 * 2702700⟩, ⟨0, 0, 0, 9 * 2702700⟩]
private def g4_M : List Mon4 := [⟨0, 0, 0, 27027000⟩, ⟨1, 0, 0, -27027000⟩]
private def g5_M : List Mon4 := [⟨0, 0, 0, 27027000⟩, ⟨0, 1, 0, -27027000⟩]
private def g6_M : List Mon4 := [⟨0, 0, 0, 27027000⟩, ⟨0, 0, 1, -27027000⟩]
private def g7_M : List Mon4 :=
  [⟨0, 0, 0, 27027000⟩, ⟨2, 0, 0, -27027000⟩, ⟨0, 2, 0, -27027000⟩, ⟨0, 0, 2, -27027000⟩, ⟨1, 1, 1, 2 * 27027000⟩]

private def H_u_qs : List (List Mon4) := [scaleM C_H3 (poly1DToM H_num)]
private def K_xx1_qs : List (List Mon4) := K_canon_c_qs.map evalXX1M

private def lhs_qs : List (List Mon4) :=
  H_u_qs ++ H_u_qs.map swapUVM ++ (H_u_qs.map rotLeftM).map rotLeftM ++
  K_xx1_qs.map (scaleM (-1)) ++
  (K_xx1_qs.map swapUVM).map (scaleM (-1)) ++
  ((K_xx1_qs.map rotLeftM).map rotLeftM).map (scaleM (-1)) ++
  K_canon_c_qs.map (scaleM (-5)) ++
  [[⟨0, 0, 0, -C_e21 - C_K111_6⟩]]

private def rhs_qs : List (List Mon4) :=
  S0_qs.map (mulListM g0_M) ++ S1_qs.map (mulListM g1_M) ++
  S2_qs.map (mulListM g2_M) ++ S3_qs.map (mulListM g3_M) ++
  S4_qs.map (mulListM g4_M) ++ S5_qs.map (mulListM g5_M) ++
  S6_qs.map (mulListM g6_M) ++ S7_qs.map (mulListM g7_M)

private theorem lhs_rhs_bnds :
    (lhs_qs.all fun ch => ch.all fun m => decide (m.i < 11 && m.j < 11 && m.k < 11)) = true ∧
    lhs_qs.length ≤ 1024 ∧
    (rhs_qs.all fun ch => ch.all fun m => decide (m.i < 11 && m.j < 11 && m.k < 11)) = true ∧
    rhs_qs.length ≤ 1024 := by decide +kernel

private theorem lhs_rhs_eq_ok : eqS (toSTreeM lhs_qs) (toSTreeM rhs_qs) = true := by decide +kernel

noncomputable def F_raw (u v t : ℝ) : ℝ :=
  (∑ a : Fin 6, ∑ b : Fin 6, (((F0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F0_den : ℝ) * u ^ a.val * v ^ b.val) * projectedPower u v t 0 +
  (∑ a : Fin 5, ∑ b : Fin 5, (((F1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F1_den : ℝ) * u ^ a.val * v ^ b.val) * projectedPower u v t 1 +
  (∑ a : Fin 4, ∑ b : Fin 4, (((F2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F2_den : ℝ) * u ^ a.val * v ^ b.val) * projectedPower u v t 2 +
  (∑ a : Fin 3, ∑ b : Fin 3, (((F3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F3_den : ℝ) * u ^ a.val * v ^ b.val) * projectedPower u v t 3

noncomputable def K_poly (u v t : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (F_raw u v t + F_raw u t v + F_raw v u t + F_raw t v u + F_raw v t u + F_raw t u v)

lemma K_poly_sym_perm (u v t : ℝ) :
    K_poly u v t = K_poly u t v ∧ K_poly u v t = K_poly v u t ∧ K_poly u v t = K_poly v t u ∧
    K_poly u v t = K_poly t u v ∧ K_poly u v t = K_poly t v u := by
  unfold K_poly; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma evalMM_F_raw (u v t : ℝ) :
    evalMM u v t F_raw_qs = (C_tot : ℝ) / 6 * F_raw u v t := by
  have hden0 : (F0_den : ℝ) ≠ 0 := by unfold F0_den; norm_num
  have hden1 : (F1_den : ℝ) ≠ 0 := by unfold F1_den; norm_num
  have hden2 : (F2_den : ℝ) ≠ 0 := by unfold F2_den; norm_num
  have hden3 : (F3_den : ℝ) ≠ 0 := by unfold F3_den; norm_num
  simp only [F_raw_qs, evalMM_append, evalMM_mulTermsByM, evalM_scaleM, evalM_q0, evalM_q1, evalM_q2, evalM_q3,
    F0_evalM, F1_evalM, F2_evalM, F3_evalM]
  unfold F_raw
  have hc0 : ((18018000 : ℤ) : ℝ) = (C_tot : ℝ) / 6 / (F0_den : ℝ) := by unfold C_tot F0_den; norm_num
  have hc1 : ((9009000 : ℤ) : ℝ) = (C_tot : ℝ) / 6 / (F1_den : ℝ) := by unfold C_tot F1_den; norm_num
  have hc2 : ((4504500 : ℤ) : ℝ) = (C_tot : ℝ) / 6 / (F2_den : ℝ) := by unfold C_tot F2_den; norm_num
  have hc3 : ((18018000 : ℤ) : ℝ) = (C_tot : ℝ) / 6 / (F3_den : ℝ) := by unfold C_tot F3_den; norm_num
  have hmul : ∀ (n : ℕ) (M : List (List ℤ)) (den sc : ℝ), sc = (C_tot : ℝ) / 6 / den → den ≠ 0 →
      sc * (∑ a : Fin n, ∑ b : Fin n, (((M.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val) =
      (C_tot : ℝ) / 6 * (∑ a : Fin n, ∑ b : Fin n, (((M.getD a.val []).getD b.val 0 : ℤ) : ℝ) / den * u ^ a.val * v ^ b.val) := by
    intro n M den sc hsc hdz
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsc]; field_simp [hdz]
  rw [hmul 6 F0_Ms F0_den ((18018000 : ℤ) : ℝ) hc0 hden0, hmul 5 F1_Ms F1_den ((9009000 : ℤ) : ℝ) hc1 hden1,
      hmul 4 F2_Ms F2_den ((4504500 : ℤ) : ℝ) hc2 hden2, hmul 3 F3_Ms F3_den ((18018000 : ℤ) : ℝ) hc3 hden3]
  ring

private lemma evalMM_K_canon (u v t : ℝ) :
    evalMM u v t K_canon_c_qs = (C_tot : ℝ) * K_poly u v t := by
  have hf := fun a b c => evalMM_of_eqS F_raw_bnds.1 F_raw_bnds.2.2.1 F_raw_bnds.2.1 F_raw_bnds.2.2.2 F_raw_eq_ok a b c
  have hk := evalMM_of_eqS K_bnds.1 K_bnds.2.2.1 K_bnds.2.1 K_bnds.2.2.2 K_eq_ok u v t
  rw [← hk]
  simp only [K_from_canon_qs, evalMM_append, evalMM_map_swapVTM, evalMM_map_swapUVM, evalMM_map_rotLeftM]
  rw [← hf u v t, ← hf u t v, ← hf v u t, ← hf t v u, ← hf v t u, ← hf t u v]
  rw [evalMM_F_raw, evalMM_F_raw, evalMM_F_raw, evalMM_F_raw, evalMM_F_raw, evalMM_F_raw]
  unfold K_poly; ring

lemma m603_sos_bound (u v t : ℝ)
    (hu_lo : -(9 : ℝ) / 10 ≤ u) (hu_hi : u ≤ 1)
    (hv_lo : -(9 : ℝ) / 10 ≤ v) (hv_hi : v ≤ 1)
    (ht_lo : -(9 : ℝ) / 10 ≤ t) (ht_hi : t ≤ 1)
    (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ (H_val u / 3 - K_poly u u 1) + (H_val v / 3 - K_poly v v 1) + (H_val t / 3 - K_poly t t 1) -
      (e_num : ℝ) / e_den / 21 - 5 * K_poly u v t - K_poly 1 1 1 / 6 := by
  have heq_lr := evalMM_of_eqS lhs_rhs_bnds.1 lhs_rhs_bnds.2.2.1 lhs_rhs_bnds.2.1 lhs_rhs_bnds.2.2.2 lhs_rhs_eq_ok u v t
  have hrhs_nn : 0 ≤ evalMM u v t rhs_qs := by
    simp only [rhs_qs, evalMM_append, evalMM_map_mulList]
    have hg0 : 0 ≤ evalM u v t g0_M := by simp [g0_M, evalM]
    have hs1 : 0 ≤ (2702700 : ℝ) := by norm_num
    have hs2 : 0 ≤ (2702700 : ℝ) := by norm_num
    have hs3 : 0 ≤ (2702700 : ℝ) := by norm_num
    have hs4 : 0 ≤ (27027000 : ℝ) := by norm_num
    have hs5 : 0 ≤ (27027000 : ℝ) := by norm_num
    have hs6 : 0 ≤ (27027000 : ℝ) := by norm_num
    have hs7 : 0 ≤ (27027000 : ℝ) := by norm_num
    have hg1 : 0 ≤ evalM u v t g1_M := by simp [g1_M, evalM]; linarith
    have hg2 : 0 ≤ evalM u v t g2_M := by simp [g2_M, evalM]; linarith
    have hg3 : 0 ≤ evalM u v t g3_M := by simp [g3_M, evalM]; linarith
    have hg4 : 0 ≤ evalM u v t g4_M := by simp [g4_M, evalM]; linarith
    have hg5 : 0 ≤ evalM u v t g5_M := by simp [g5_M, evalM]; linarith
    have hg6 : 0 ≤ evalM u v t g6_M := by simp [g6_M, evalM]; linarith
    have hg7 : 0 ≤ evalM u v t g7_M := by
      have : evalM u v t g7_M = (27027000 : ℝ) * (1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) := by
        simp [g7_M, evalM]; ring
      rw [this]; exact mul_nonneg hs7 hdet
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg hg0 (S0_q_nonneg u v t)) (mul_nonneg hg1 (S1_q_nonneg u v t)))
      (mul_nonneg hg2 (S2_q_nonneg u v t))) (mul_nonneg hg3 (S3_q_nonneg u v t)))
      (mul_nonneg hg4 (S4_q_nonneg u v t))) (mul_nonneg hg5 (S5_q_nonneg u v t)))
      (mul_nonneg hg6 (S6_q_nonneg u v t))) (mul_nonneg hg7 (S7_q_nonneg u v t))
  have hlhs_nn : 0 ≤ evalMM u v t lhs_qs := by rw [heq_lr]; exact hrhs_nn
  have hCtot : (0 : ℝ) < C_tot := by unfold C_tot; positivity
  have hHden : (0 : ℝ) < H_den := by unfold H_den; positivity
  have heden : (0 : ℝ) < e_den := by unfold e_den; positivity
  have hk111 : (C_K111_6 : ℝ) = (C_tot : ℝ) * K_poly 1 1 1 / 6 := by
    have heq_sum : ∀ xs : List (List Mon4), ((xs.map sumCoeffM).sum : ℝ) = evalMM 1 1 1 xs := by
      intro xs
      induction xs with
      | nil => simp [evalMM]
      | cons ch qs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, evalMM_cons, sumCoeffM_eq, ih]
    have hsum := heq_sum K_canon_c_qs
    have hdec : ((K_canon_c_qs.map sumCoeffM).sum : ℝ) = 6 * (C_K111_6 : ℝ) := by exact_mod_cast K111_ok
    rw [evalMM_K_canon 1 1 1, hdec] at hsum
    linarith
  have hCH3R : (C_H3 : ℝ) * H_den = (C_tot : ℝ) / 3 := by unfold C_H3 H_den C_tot; norm_num
  have hCeR : (C_e21 : ℝ) * (21 * e_den) = (C_tot : ℝ) * e_num := by unfold C_e21 e_den e_num C_tot; norm_num
  have hlhs_eq : evalMM u v t lhs_qs = (C_tot : ℝ) *
      ((H_val u / 3 - K_poly u u 1) + (H_val v / 3 - K_poly v v 1) + (H_val t / 3 - K_poly t t 1) -
        (e_num : ℝ) / e_den / 21 - 5 * K_poly u v t - K_poly 1 1 1 / 6) := by
    simp only [lhs_qs, evalMM_append, evalMM_map_swapUVM, evalMM_map_rotLeftM, evalMM_map_scaleM,
      K_xx1_qs, evalMM_map_evalXX1M, H_u_qs, evalMM_cons, evalMM_nil, add_zero, evalM_scaleM,
      evalM_poly1DToM, evalM_cons, evalM_nil, pow_zero, mul_one, evalMM_K_canon]
    have huH : (C_H3 : ℝ) * poly1D H_num u = (C_tot : ℝ) * (H_val u / 3) := by
      unfold H_val
      rw [show (C_tot : ℝ) = 3 * ((C_H3 : ℝ) * H_den) by linarith [hCH3R]]
      field_simp [hHden.ne']
    have hvH : (C_H3 : ℝ) * poly1D H_num v = (C_tot : ℝ) * (H_val v / 3) := by
      unfold H_val
      rw [show (C_tot : ℝ) = 3 * ((C_H3 : ℝ) * H_den) by linarith [hCH3R]]
      field_simp [hHden.ne']
    have htH : (C_H3 : ℝ) * poly1D H_num t = (C_tot : ℝ) * (H_val t / 3) := by
      unfold H_val
      rw [show (C_tot : ℝ) = 3 * ((C_H3 : ℝ) * H_den) by linarith [hCH3R]]
      field_simp [hHden.ne']
    have he21R : (C_e21 : ℝ) = (C_tot : ℝ) * ((e_num : ℝ) / e_den / 21) := by
      field_simp [heden.ne']; linarith [hCeR]
    push_cast
    rw [huH, hvH, htH, hk111, he21R]
    ring
  rw [hlhs_eq] at hlhs_nn
  exact (mul_nonneg_iff_of_pos_left hCtot).mp hlhs_nn

end Sphere.Work.M603
