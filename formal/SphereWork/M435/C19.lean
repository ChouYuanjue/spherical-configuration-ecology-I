import SphereWork.M435.Leaf

namespace Sphere.Work.M435.C19

open Sphere Sphere.Tasks Sphere.Work.M435

def kVal : ℕ := 19
def jVal : Fin 16 := 15
noncomputable def Rfn : ℝ → ℝ := remPower kVal (3 / 4) (-39 / 50) (13 / 50)
noncomputable def A_val : ℝ := 3 / 4 * (1 + (-39 / 50 : ℝ))
noncomputable def B_val : ℝ := 3 / 4 * (1 + (13 / 50 : ℝ))
def A_iv : IV := ivRat 33 200
def B_iv : IV := ivRat 189 200

lemma hA : InIV A_iv A_val := by
  unfold A_iv
  refine inIV_eq (inIV_ivRat (p := 33) (q := 200) (by decide : 0 < 200)) ?_
  unfold A_val; norm_num

lemma hB : InIV B_iv B_val := by
  unfold B_iv
  refine inIV_eq (inIV_ivRat (p := 189) (q := 200) (by decide : 0 < 200)) ?_
  unfold B_val; norm_num

def c0 : ℚ := ((-3046043585473560317057520310662831086186181 : ℚ) / 6553600000000000000000000000000000000000000)
def c1 : ℚ := ((349802062863120447163125976840989400669971 : ℚ) / 262144000000000000000000000000000000000000)
def c2 : ℚ := ((59909036707647609721360733774327349807657 : ℚ) / 10485760000000000000000000000000000000000)
def c3 : ℚ := ((1741530018615092725696949582916576587667 : ℚ) / 419430400000000000000000000000000000000)

lemma hc_eq (t : ℝ) :
    cubicAt (fun x => (3 / 4 * (1 + x)) ^ kVal) (-39 / 50) (13 / 50) t =
      (c0 : ℝ) + (c1 : ℝ) * t + (c2 : ℝ) * t ^ 2 + (c3 : ℝ) * t ^ 3 := by
  unfold cubicAt kVal
  rw [deriv_scaled_pow, deriv_scaled_pow]
  unfold c0 c1 c2 c3
  push_cast
  ring

lemma hlhs_eq :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 = ((lhsM435Q kVal c0 c1 c2 c3 : ℚ) : ℝ) :=
  lhsM435_eq (by unfold kVal; omega) hc_eq

def thr : ℤ := 29484499523207

lemma hlhs_le : (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 ≤ (thr : ℝ) / S_nat := by
  rw [hlhs_eq]
  have hq : lhsM435Q kVal c0 c1 c2 c3 ≤ (thr : ℚ) / S_nat := by
    unfold kVal lhsM435Q remSum8Q shiftPow8 cubicSumQ c0 c1 c2 c3 thr S_nat
    norm_num [powSqrt2, mulSqrt2]
  have hr : ((lhsM435Q kVal c0 c1 c2 c3 : ℚ) : ℝ) ≤ (((thr : ℚ) / S_nat : ℚ) : ℝ) := by exact_mod_cast hq
  simpa using hr

def s_iv : IV := ivRat 17243 1000

lemma antiSlope_eq : antiSlope jVal / 1000 = (((17243 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ)) := by
  have hj : jVal = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0))))))))))))))) := rfl
  rw [hj]; unfold antiSlope
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

lemma hs : InIV s_iv (antiSlope jVal / 1000) := by
  unfold s_iv
  exact inIV_eq (inIV_ivRat (p := 17243) (q := 1000) (by decide : 0 < 1000)) antiSlope_eq.symm

lemma hs_pos : (0 : ℝ) < antiSlope jVal / 1000 := by
  rw [antiSlope_eq]; norm_num

lemma htail_le :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 ≤ 2 * (antiSlope jVal / 1000) / 3 := by
  rw [hlhs_eq, antiSlope_eq]
  have hq : lhsM435Q kVal c0 c1 c2 c3 ≤ 2 * ((17243 : ℚ) / 1000) / 3 := by
    unfold kVal lhsM435Q remSum8Q shiftPow8 cubicSumQ c0 c1 c2 c3
    norm_num [powSqrt2, mulSqrt2]
  have hr : ((lhsM435Q kVal c0 c1 c2 c3 : ℚ) : ℝ) ≤ ((2 * ((17243 : ℚ) / 1000) / 3 : ℚ) : ℝ) := by
    exact_mod_cast hq
  simpa using hr

def h_csQ : List ℚ := [((20043020322516327105160498863185937 : ℚ) / 2048000000000000000000000000000000), ((198479448748822059292180364124849 : ℚ) / 20480000000000000000000000000000), ((489056731084543575111571775061 : ℚ) / 51200000000000000000000000000), ((38352216333137035445930970351 : ℚ) / 4096000000000000000000000000), ((46696831537076699649261201 : ℚ) / 5120000000000000000000000), ((451462626642668152041387 : ℚ) / 51200000000000000000000), ((1081425633381313530633 : ℚ) / 128000000000000000000), ((20497475469179994741 : ℚ) / 2560000000000000000), ((11975951323939797 : ℚ) / 1600000000000000), ((110004017189409 : ℚ) / 16000000000000), ((246769422561 : ℚ) / 40000000000), ((8572652091 : ℚ) / 1600000000), ((8864127 : ℚ) / 2000000), ((67689 : ℚ) / 20000), ((111 : ℚ) / 50), (1 : ℚ)]
def h_iv : List IV := h_csQ.map fun q => ivRat q.num q.den
lemma hh : List.Forall₂ InIV h_iv (h_csQ.map fun q : ℚ => (q : ℝ)) := inIV_mkIVList_rat h_csQ

lemma hR_eq (u : ℝ) :
    Rfn u = (3 / 4 * (1 + u) - A_val) ^ 2 * (3 / 4 * (1 + u) - B_val) ^ 2 *
      evalAscR (h_csQ.map fun q : ℚ => (q : ℝ)) (3 / 4 * (1 + u)) := by
  unfold Rfn remPower
  dsimp only
  rw [hc_eq u]
  unfold A_val B_val kVal c0 c1 c2 c3 h_csQ
  simp only [evalAscR, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  push_cast
  ring

def B_cs : List ℚ := [((3073754058224224074381739060662831086186181 : ℚ) / 3276800000000000000000000000000000000000000), ((-52327451363066005717454483774327349807657 : ℚ) / 5242880000000000000000000000000000000000), ((1126231361523 : ℚ) / 34359738368), ((7883619530661 : ℚ) / 34359738368), ((43923023099397 : ℚ) / 68719476736), ((53683694899263 : ℚ) / 68719476736), ((14641007699799 : ℚ) / 34359738368), ((3378694084569 : ℚ) / 34359738368), ((1126231361523 : ℚ) / 137438953472), ((22082967873 : ℚ) / 137438953472)]
def dB_cs : List ℚ := derivCoeffs 1 B_cs.tail
def B_iv_cs : List IV := B_cs.map fun q => ivRat q.num q.den
def dB_iv_cs : List IV := dB_cs.map fun q => ivRat q.num q.den
lemma hB_cs : List.Forall₂ InIV B_iv_cs (B_cs.map fun q : ℚ => (q : ℝ)) := inIV_mkIVList_rat B_cs
lemma hdB_cs : List.Forall₂ InIV dB_iv_cs (dB_cs.map fun q : ℚ => (q : ℝ)) := inIV_mkIVList_rat dB_cs
lemma hge2B : allGe2Nonneg 0 B_cs = true := by
  simp only [B_cs, allGe2Nonneg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  norm_num
lemma hdB_rel (t : ℝ) : evalPowDerivR 0 B_cs t = evalAscR (dB_cs.map fun q : ℚ => (q : ℝ)) t :=
  evalPowDerivR_zero B_cs t

lemma hB_poly (x : ℝ) : Rfn x + Rfn (-x) = evalPowR 0 B_cs (x ^ 2) := by
  unfold Rfn remPower
  dsimp only
  rw [hc_eq x, hc_eq (-x)]
  unfold kVal c0 c1 c2 c3 B_cs
  simp only [evalPowR]
  push_cast
  ring

lemma hB_eq (t : ℝ) (ht : 0 ≤ t) : Rfn (Real.sqrt t) + Rfn (-Real.sqrt t) = evalPowR 0 B_cs t := by
  simpa only [Real.sq_sqrt ht] using hB_poly (Real.sqrt t)

def Rb_cs : List ℚ := [(0 : ℚ), (0 : ℚ), ((9114441229238889856868968734801062091261 : ℚ) / 327680000000000000000000000000000000000), ((2112914109506528579163369218600056671843 : ℚ) / 13107200000000000000000000000000000000), ((1100869547981333448554361342509815715661 : ℚ) / 2097152000000000000000000000000000000), ((52422359427682545169255302024276938841 : ℚ) / 41943040000000000000000000000000000), ((1941568867691946117379826000899145883 : ℚ) / 838860800000000000000000000000000), ((57234456417222901419359950139884119 : ℚ) / 16777216000000000000000000000000), ((2725450305582042924731426197137339 : ℚ) / 671088640000000000000000000000), ((52874697286424113178211090244287 : ℚ) / 13421772800000000000000000000), ((839280909308319256797001432449 : ℚ) / 268435456000000000000000000), ((10899752068939211127233784837 : ℚ) / 5368709120000000000000000), ((57670645867403233477427433 : ℚ) / 53687091200000000000000), ((492911503140198576730149 : ℚ) / 1073741824000000000000), ((3353139477144208004967 : ℚ) / 21474836480000000000), ((17741478715048719603 : ℚ) / 429496729600000000), ((281610773254741581 : ℚ) / 34359738368000000), ((788825695391433 : ℚ) / 687194767360000), ((1391226975999 : ℚ) / 13743895347200), ((1162261467 : ℚ) / 274877906944)]
def dRb_cs : List ℚ := derivCoeffs 1 Rb_cs.tail
def Rb_iv_cs : List IV := Rb_cs.map fun q => ivRat q.num q.den
def dRb_iv_cs : List IV := dRb_cs.map fun q => ivRat q.num q.den
lemma hRb_cs : List.Forall₂ InIV Rb_iv_cs (Rb_cs.map fun q : ℚ => (q : ℝ)) := inIV_mkIVList_rat Rb_cs
lemma hdRb_cs : List.Forall₂ InIV dRb_iv_cs (dRb_cs.map fun q : ℚ => (q : ℝ)) := inIV_mkIVList_rat dRb_cs
lemma hge2R : allGe2Nonneg 0 Rb_cs = true := by
  simp only [Rb_cs, allGe2Nonneg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  norm_num
lemma hdRb_nn : ∀ c ∈ Rb_cs, (0 : ℚ) ≤ c := by
  have hall : (Rb_cs.all fun x : ℚ => decide (0 ≤ x)) = true := by
    simp only [Rb_cs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    norm_num
  exact fun c hc => decide_eq_true_eq.mp (List.all_eq_true.mp hall c hc)
lemma hdRb_rel (u : ℝ) : evalPowDerivR 0 Rb_cs u = evalAscR (dRb_cs.map fun q : ℚ => (q : ℝ)) u :=
  evalPowDerivR_zero Rb_cs u

lemma hRb_eq (u : ℝ) : Rfn (13 / 50 + u) = evalPowR 0 Rb_cs u := by
  unfold Rfn remPower
  dsimp only
  rw [hc_eq]
  unfold kVal c0 c1 c2 c3 Rb_cs
  simp only [evalPowR]
  push_cast
  ring

end Sphere.Work.M435.C19
