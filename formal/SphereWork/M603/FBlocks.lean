import SphereWork.M603.PolyOps

namespace Sphere.Work.M603

open scoped BigOperators
open Sphere.Tasks

def F0_den : ℤ := 4611686018427387904
def F0_W : ℤ := 18014398509481984
def F0_dk : List ℤ := [5346061947821122343001, 35791154276839030378120, 21101050615880448321, 6543874918631912099, 4299972979205405060, 2343356630655037536]
private def F0_M_0 : List ℤ := [20396836074427996, 8681725393744149, 86842694159150256, 47830986953303096, -153876369895340224, -221583402505976480]
private def F0_M_1 : List ℤ := [8681725393744149, 140231527919769088, -40530826513047944, 172882826751919264, 13734770715462828, -10605166985076408]
private def F0_M_2 : List ℤ := [86842694159150256, -40530826513047944, 413880412652147712, 117142885822170192, -700363951074990208, -991289567874317824]
private def F0_M_3 : List ℤ := [47830986953303096, 172882826751919264, 117142885822170192, 282610720031886848, -272438710715456480, -426270838106656384]
private def F0_M_4 : List ℤ := [-153876369895340224, 13734770715462828, -700363951074990208, -272438710715456480, 1207259822063561984, 1720825637550826752]
private def F0_M_5 : List ℤ := [-221583402505976480, -10605166985076408, -991289567874317824, -426270838106656384, 1720825637550826752, 2459395042081029632]
private def F0_B_0 : List ℤ := [262144]
private def F0_B_1 : List ℤ := [111597, 262144]
private def F0_B_2 : List ℤ := [1116295, -148802, 262144]
private def F0_B_3 : List ℤ := [614830, 292842, 126411, 262144]
private def F0_B_4 : List ℤ := [-1977961, 152144, -415917, 26891, 262144]
private def F0_B_5 : List ℤ := [-2848283, 160752, -617185, -92640, 238806, 262144]
def F0_Ms : List (List ℤ) := [F0_M_0, F0_M_1, F0_M_2, F0_M_3, F0_M_4, F0_M_5]
private def F0_Bs : List (List ℤ) := [F0_B_0, F0_B_1, F0_B_2, F0_B_3, F0_B_4, F0_B_5]
def F0_MList : List Mon4 := matToM F0_Ms

private theorem F0_meta_ok :
    (decide (0 < F0_den) && decide (0 < F0_W) &&
      (F0_dk.all fun x => decide (x ≥ 0)) &&
      decide (F0_Ms.length = 6) && decide (F0_Bs.length = 6) &&
      sqMatOK 6 F0_Ms && symMat 6 F0_Ms &&
      rowBatchOK F0_W F0_Bs F0_dk 0 F0_Ms F0_Bs) = true := by decide

lemma F0_psd (w : Fin 6 → ℝ) :
    0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
      (((F0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F0_den : ℝ) * w a * w b := by
  have hm := F0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨hden, hW⟩, hdk⟩, hmL⟩, hbL⟩, hsq⟩, hsym⟩, hbatch⟩
  exact diagDom_psd_parts hden hW hdk hmL hbL hsq hsym
    (fun i => by simpa [Nat.zero_add] using rowBatchOK_sound F0_W F0_Bs F0_dk 0 F0_Ms F0_Bs hbatch i.val (by rw [hmL]; exact i.isLt)) w

lemma F0_evalM (u v t : ℝ) :
    evalM u v t F0_MList =
      ∑ a : Fin 6, ∑ b : Fin 6,
        (((F0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val := by
  have hm := F0_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  exact evalM_matToM u v t F0_Ms hm.1.1.1.1.2 hm.1.1.2

def F1_den : ℤ := 9223372036854775808
def F1_W : ℤ := 18014398509481984
def F1_dk : List ℤ := [218525596596360779833523, 345128019571675115246636, 52076166019310202851268, 32287881321006977705, 3564517867585612241]
private def F1_M_0 : List ℤ := [833615452165635072, 18659547620672084, -2787197866292099, -15240559182044404, -87308524840607328]
private def F1_M_1 : List ℤ := [18659547620672084, 1316983045206739968, 1049707856210231168, -1339781078055202560, -1998092509354068736]
private def F1_M_2 : List ℤ := [-2787197866292099, 1049707856210231168, 1035714453585089536, -541341818632063424, -1212755590851154432]
private def F1_M_3 : List ℤ := [-15240559182044404, -1339781078055202560, -541341818632063424, 2759169510877168640, 3036149689279499776]
private def F1_M_4 : List ℤ := [-87308524840607328, -1998092509354068736, -1212755590851154432, 3036149689279499776, 3757258365024811520]
private def F1_B_0 : List ℤ := [262144]
private def F1_B_1 : List ℤ := [5868, 262144]
private def F1_B_2 : List ℤ := [-876, 209023, 262144]
private def F1_B_3 : List ℤ := [-4793, -266700, 694928, 262144]
private def F1_B_4 : List ℤ := [-27456, -397457, 499588, 213958, 262144]
def F1_Ms : List (List ℤ) := [F1_M_0, F1_M_1, F1_M_2, F1_M_3, F1_M_4]
private def F1_Bs : List (List ℤ) := [F1_B_0, F1_B_1, F1_B_2, F1_B_3, F1_B_4]
def F1_MList : List Mon4 := matToM F1_Ms

private theorem F1_meta_ok :
    (decide (0 < F1_den) && decide (0 < F1_W) &&
      (F1_dk.all fun x => decide (x ≥ 0)) &&
      decide (F1_Ms.length = 5) && decide (F1_Bs.length = 5) &&
      sqMatOK 5 F1_Ms && symMat 5 F1_Ms &&
      rowBatchOK F1_W F1_Bs F1_dk 0 F1_Ms F1_Bs) = true := by decide

lemma F1_psd (w : Fin 5 → ℝ) :
    0 ≤ ∑ a : Fin 5, ∑ b : Fin 5,
      (((F1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F1_den : ℝ) * w a * w b := by
  have hm := F1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨hden, hW⟩, hdk⟩, hmL⟩, hbL⟩, hsq⟩, hsym⟩, hbatch⟩
  exact diagDom_psd_parts hden hW hdk hmL hbL hsq hsym
    (fun i => by simpa [Nat.zero_add] using rowBatchOK_sound F1_W F1_Bs F1_dk 0 F1_Ms F1_Bs hbatch i.val (by rw [hmL]; exact i.isLt)) w

lemma F1_evalM (u v t : ℝ) :
    evalM u v t F1_MList =
      ∑ a : Fin 5, ∑ b : Fin 5,
        (((F1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val := by
  have hm := F1_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  exact evalM_matToM u v t F1_Ms hm.1.1.1.1.2 hm.1.1.2

def F2_den : ℤ := 18446744073709551616
def F2_W : ℤ := 281474976710656
def F2_dk : List ℤ := [43230061258646444265561, 945844369523451007, 1093795720614573120, 913025604128912493]
private def F2_M_0 : List ℤ := [659651298625490944, -140510912815743424, -306089889268469184, 11665629292855434]
private def F2_M_1 : List ℤ := [-140510912815743424, 29957860185462796, 65202190764918944, -2484977011097600]
private def F2_M_2 : List ℤ := [-306089889268469184, 65202190764918944, 142063642949726592, -5413208218629460]
private def F2_M_3 : List ℤ := [11665629292855434, -2484977011097600, -5413208218629460, 233150020908533]
private def F2_B_0 : List ℤ := [65536]
private def F2_B_1 : List ℤ := [-13960, 65536]
private def F2_B_2 : List ℤ := [-30410, 6183, 65536]
private def F2_B_3 : List ℤ := [1159, -262, -150, 65536]
def F2_Ms : List (List ℤ) := [F2_M_0, F2_M_1, F2_M_2, F2_M_3]
private def F2_Bs : List (List ℤ) := [F2_B_0, F2_B_1, F2_B_2, F2_B_3]
def F2_MList : List Mon4 := matToM F2_Ms

private theorem F2_meta_ok :
    (decide (0 < F2_den) && decide (0 < F2_W) &&
      (F2_dk.all fun x => decide (x ≥ 0)) &&
      decide (F2_Ms.length = 4) && decide (F2_Bs.length = 4) &&
      sqMatOK 4 F2_Ms && symMat 4 F2_Ms &&
      rowBatchOK F2_W F2_Bs F2_dk 0 F2_Ms F2_Bs) = true := by decide

lemma F2_psd (w : Fin 4 → ℝ) :
    0 ≤ ∑ a : Fin 4, ∑ b : Fin 4,
      (((F2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F2_den : ℝ) * w a * w b := by
  have hm := F2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨hden, hW⟩, hdk⟩, hmL⟩, hbL⟩, hsq⟩, hsym⟩, hbatch⟩
  exact diagDom_psd_parts hden hW hdk hmL hbL hsq hsym
    (fun i => by simpa [Nat.zero_add] using rowBatchOK_sound F2_W F2_Bs F2_dk 0 F2_Ms F2_Bs hbatch i.val (by rw [hmL]; exact i.isLt)) w

lemma F2_evalM (u v t : ℝ) :
    evalM u v t F2_MList =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (((F2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val := by
  have hm := F2_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  exact evalM_matToM u v t F2_Ms hm.1.1.1.1.2 hm.1.1.2

def F3_den : ℤ := 4611686018427387904
def F3_W : ℤ := 4398046511104
def F3_dk : List ℤ := [488831134441268458757, 73906702532626041786, 2745474855339074905]
private def F3_M_0 : List ℤ := [29839112850700476, -11790180344990464, 46694895647203824]
private def F3_M_1 : List ℤ := [-11790180344990464, 9173234723939512, 7399126846133627]
private def F3_M_2 : List ℤ := [46694895647203824, 7399126846133627, 221402429466928800]
private def F3_B_0 : List ℤ := [16384]
private def F3_B_1 : List ℤ := [-6474, 16384]
private def F3_B_2 : List ℤ := [25642, 93895, 16384]
def F3_Ms : List (List ℤ) := [F3_M_0, F3_M_1, F3_M_2]
private def F3_Bs : List (List ℤ) := [F3_B_0, F3_B_1, F3_B_2]
def F3_MList : List Mon4 := matToM F3_Ms

private theorem F3_meta_ok :
    (decide (0 < F3_den) && decide (0 < F3_W) &&
      (F3_dk.all fun x => decide (x ≥ 0)) &&
      decide (F3_Ms.length = 3) && decide (F3_Bs.length = 3) &&
      sqMatOK 3 F3_Ms && symMat 3 F3_Ms &&
      rowBatchOK F3_W F3_Bs F3_dk 0 F3_Ms F3_Bs) = true := by decide

lemma F3_psd (w : Fin 3 → ℝ) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
      (((F3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F3_den : ℝ) * w a * w b := by
  have hm := F3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨hden, hW⟩, hdk⟩, hmL⟩, hbL⟩, hsq⟩, hsym⟩, hbatch⟩
  exact diagDom_psd_parts hden hW hdk hmL hbL hsq hsym
    (fun i => by simpa [Nat.zero_add] using rowBatchOK_sound F3_W F3_Bs F3_dk 0 F3_Ms F3_Bs hbatch i.val (by rw [hmL]; exact i.isLt)) w

lemma F3_evalM (u v t : ℝ) :
    evalM u v t F3_MList =
      ∑ a : Fin 3, ∑ b : Fin 3,
        (((F3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val := by
  have hm := F3_meta_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  exact evalM_matToM u v t F3_Ms hm.1.1.1.1.2 hm.1.1.2

end Sphere.Work.M603
