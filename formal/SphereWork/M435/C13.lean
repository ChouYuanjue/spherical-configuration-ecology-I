import SphereWork.M435.Leaf

namespace Sphere.Work.M435.C13

open Sphere Sphere.Tasks Sphere.Work.M435

def kVal : ℕ := 13
def jVal : Fin 16 := 9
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

def c0 : ℚ := ((-130590537195382391875214158929 : ℚ) / 409600000000000000000000000000)
def c1 : ℚ := ((23686530057990182211786670401 : ℚ) / 16384000000000000000000000000)
def c2 : ℚ := ((216230487376521168474234129 : ℚ) / 40960000000000000000000000)
def c3 : ℚ := ((12189490919352040105117449 : ℚ) / 3276800000000000000000000)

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

def thr : ℤ := 18836221919330

lemma hlhs_le : (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 ≤ (thr : ℝ) / S_nat := by
  rw [hlhs_eq]
  have hq : lhsM435Q kVal c0 c1 c2 c3 ≤ (thr : ℚ) / S_nat := by
    unfold kVal lhsM435Q remSum8Q shiftPow8 cubicSumQ c0 c1 c2 c3 thr S_nat
    norm_num [powSqrt2, mulSqrt2]
  have hr : ((lhsM435Q kVal c0 c1 c2 c3 : ℚ) : ℝ) ≤ (((thr : ℚ) / S_nat : ℚ) : ℝ) := by exact_mod_cast hq
  simpa using hr

def s_iv : IV := ivRat 7459 1000

lemma antiSlope_eq : antiSlope jVal / 1000 = (((7459 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ)) := by
  have hj : jVal = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0))))))))) := rfl
  rw [hj]; unfold antiSlope
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

lemma hs : InIV s_iv (antiSlope jVal / 1000) := by
  unfold s_iv
  exact inIV_eq (inIV_ivRat (p := 7459) (q := 1000) (by decide : 0 < 1000)) antiSlope_eq.symm

lemma hs_pos : (0 : ℝ) < antiSlope jVal / 1000 := by
  rw [antiSlope_eq]; norm_num

lemma htail_le :
    (remSum8 kVal (-39 / 50) (13 / 50) - Rfn (-1)) / 6 ≤ 2 * (antiSlope jVal / 1000) / 3 := by
  rw [hlhs_eq, antiSlope_eq]
  have hq : lhsM435Q kVal c0 c1 c2 c3 ≤ 2 * ((7459 : ℚ) / 1000) / 3 := by
    unfold kVal lhsM435Q remSum8Q shiftPow8 cubicSumQ c0 c1 c2 c3
    norm_num [powSqrt2, mulSqrt2]
  have hr : ((lhsM435Q kVal c0 c1 c2 c3 : ℚ) : ℝ) ≤ ((2 * ((7459 : ℚ) / 1000) / 3 : ℚ) : ℝ) := by
    exact_mod_cast hq
  simpa using hr

def h_csQ : List ℚ := [((1081425633381313530633 : ℚ) / 128000000000000000000), ((20497475469179994741 : ℚ) / 2560000000000000000), ((11975951323939797 : ℚ) / 1600000000000000), ((110004017189409 : ℚ) / 16000000000000), ((246769422561 : ℚ) / 40000000000), ((8572652091 : ℚ) / 1600000000), ((8864127 : ℚ) / 2000000), ((67689 : ℚ) / 20000), ((111 : ℚ) / 50), (1 : ℚ)]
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

def B_cs : List ℚ := [((140321512537179266875214158929 : ℚ) / 204800000000000000000000000000), ((-140328879710505543474234129 : ℚ) / 20480000000000000000000000), ((1139940945 : ℚ) / 33554432), ((683964567 : ℚ) / 8388608), ((2051893701 : ℚ) / 33554432), ((227988189 : ℚ) / 16777216), ((20726199 : ℚ) / 33554432)]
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

def Rb_cs : List ℚ := [(0 : ℚ), (0 : ℚ), ((314738459654478898351723839 : ℚ) / 20480000000000000000000000), ((53090745654504714408791253 : ℚ) / 819200000000000000000000), ((3564324976783665043496547 : ℚ) / 26214400000000000000000), ((509189282397666434785221 : ℚ) / 2621440000000000000000), ((2694123187289240395689 : ℚ) / 13107200000000000000), ((42763860115702228503 : ℚ) / 262144000000000000), ((2036374291223915643 : ℚ) / 20971520000000000), ((3591489049777629 : ℚ) / 83886080000000), ((57007762694883 : ℚ) / 4194304000000), ((246786851493 : ℚ) / 83886080000), ((1305750537 : ℚ) / 3355443200), ((1594323 : ℚ) / 67108864)]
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

end Sphere.Work.M435.C13
