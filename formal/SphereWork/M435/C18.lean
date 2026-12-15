import SphereWork.M435.Leaf

namespace Sphere.Work.M435.C18

open Sphere Sphere.Tasks Sphere.Work.M435

def kVal : ℕ := 18
def jVal : Fin 16 := 14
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

def c0 : ℚ := ((-29485511678274605596756097826039624202137 : ℚ) / 65536000000000000000000000000000000000000)
def c1 : ℚ := ((1780349340375402925773653462011341622149 : ℚ) / 1310720000000000000000000000000000000000)
def c2 : ℚ := ((597827175763685015184508531989984845457 : ℚ) / 104857600000000000000000000000000000000)
def c3 : ℚ := ((541161548707940831839333469306020299 : ℚ) / 131072000000000000000000000000000000)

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

def thr : ℤ := 27935852602622

lemma hlhs_le : (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 ≤ (thr : ℝ) / S_nat := by
  rw [hlhs_eq]
  have hq : lhsM435Q kVal c0 c1 c2 c3 ≤ (thr : ℚ) / S_nat := by
    unfold kVal lhsM435Q remSum8Q shiftPow8 cubicSumQ c0 c1 c2 c3 thr S_nat
    norm_num [powSqrt2, mulSqrt2]
  have hr : ((lhsM435Q kVal c0 c1 c2 c3 : ℚ) : ℝ) ≤ (((thr : ℚ) / S_nat : ℚ) : ℝ) := by exact_mod_cast hq
  simpa using hr

def s_iv : IV := ivRat 15439 1000

lemma antiSlope_eq : antiSlope jVal / 1000 = (((15439 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ)) := by
  have hj : jVal = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0)))))))))))))) := rfl
  rw [hj]; unfold antiSlope
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

lemma hs : InIV s_iv (antiSlope jVal / 1000) := by
  unfold s_iv
  exact inIV_eq (inIV_ivRat (p := 15439) (q := 1000) (by decide : 0 < 1000)) antiSlope_eq.symm

lemma hs_pos : (0 : ℝ) < antiSlope jVal / 1000 := by
  rw [antiSlope_eq]; norm_num

lemma htail_le :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 ≤ 2 * (antiSlope jVal / 1000) / 3 := by
  rw [hlhs_eq, antiSlope_eq]
  have hq : lhsM435Q kVal c0 c1 c2 c3 ≤ 2 * ((15439 : ℚ) / 1000) / 3 := by
    unfold kVal lhsM435Q remSum8Q shiftPow8 cubicSumQ c0 c1 c2 c3
    norm_num [powSqrt2, mulSqrt2]
  have hr : ((lhsM435Q kVal c0 c1 c2 c3 : ℚ) : ℝ) ≤ ((2 * ((15439 : ℚ) / 1000) / 3 : ℚ) : ℝ) := by
    exact_mod_cast hq
  simpa using hr

def h_csQ : List ℚ := [((198479448748822059292180364124849 : ℚ) / 20480000000000000000000000000000), ((489056731084543575111571775061 : ℚ) / 51200000000000000000000000000), ((38352216333137035445930970351 : ℚ) / 4096000000000000000000000000), ((46696831537076699649261201 : ℚ) / 5120000000000000000000000), ((451462626642668152041387 : ℚ) / 51200000000000000000000), ((1081425633381313530633 : ℚ) / 128000000000000000000), ((20497475469179994741 : ℚ) / 2560000000000000000), ((11975951323939797 : ℚ) / 1600000000000000), ((110004017189409 : ℚ) / 16000000000000), ((246769422561 : ℚ) / 40000000000), ((8572652091 : ℚ) / 1600000000), ((8864127 : ℚ) / 2000000), ((67689 : ℚ) / 20000), ((111 : ℚ) / 50), (1 : ℚ)]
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

def B_cs : List ℚ := [((29854984648283455694412347826039624202137 : ℚ) / 32768000000000000000000000000000000000000), ((-507380192705518511278258531989984845457 : ℚ) / 52428800000000000000000000000000000000), ((296376674085 : ℚ) / 8589934592), ((1798018489449 : ℚ) / 8589934592), ((8476372878831 : ℚ) / 17179869184), ((8476372878831 : ℚ) / 17179869184), ((1798018489449 : ℚ) / 8589934592), ((296376674085 : ℚ) / 8589934592), ((59275334817 : ℚ) / 34359738368), ((387420489 : ℚ) / 34359738368)]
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

def Rb_cs : List ℚ := [(0 : ℚ), (0 : ℚ), ((42417807452165004496819050047875412301 : ℚ) / 1638400000000000000000000000000000000), ((9386169646534919483679994164555899637 : ℚ) / 65536000000000000000000000000000000), ((919690516275132371390443895162753313 : ℚ) / 2097152000000000000000000000000000), ((102187835141681374598938210573639257 : ℚ) / 104857600000000000000000000000000), ((7028792893343163332202099139985769 : ℚ) / 4194304000000000000000000000000), ((47814917641790226749674143809427 : ℚ) / 20971520000000000000000000000), ((8348636413645912607085961617519 : ℚ) / 3355443200000000000000000000), ((14724226479093320294684235657 : ℚ) / 6710886400000000000000000), ((2103460925584760042097747951 : ℚ) / 1342177280000000000000000), ((3035297150915959656706707 : ℚ) / 3355443200000000000000), ((112418412996887394692841 : ℚ) / 268435456000000000000), ((411789058596657123417 : ℚ) / 2684354560000000000), ((933762037634143137 : ℚ) / 21474836480000000), ((4940539881662133 : ℚ) / 536870912000000), ((235263803888673 : ℚ) / 171798691840000), ((219667417263 : ℚ) / 1717986918400), ((387420489 : ℚ) / 68719476736)]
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

end Sphere.Work.M435.C18
