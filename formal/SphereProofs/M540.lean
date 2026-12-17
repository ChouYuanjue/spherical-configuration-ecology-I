import SphereWork.M540.Formula

namespace Sphere.Work.M540

open Sphere.Tasks Sphere.Work.M540.Reused
noncomputable section

def lowS : IV := ivRat 1 10
def highS : IV := ivRat 20 1
def window : IV :=
  (idivDn (14344626*S_val) 10000000,idivUp (14344628*S_val) 10000000)

def wBox : IV := IJet.quot (ivNeg (curve2 lowS)) (curve2 highS)
def mixQuartic : IV := ivAdd (curve4 lowS) (ivMul wBox (curve4 highS))
def mixAlpha : IV := ivAdd (alphaBox lowS) (ivMul wBox (alphaBox highS))

private lemma lower {I : IV} {x : ℝ} {p : ℤ} {q : ℕ}
    (h : InIV I x) (hq : 0 < q) (hb : p*S_val < (q : ℤ)*I.1) :
    (p : ℝ)/q < x := by
  apply lt_of_iv_lo h
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ hqr).2
  have hh : (p : ℝ)*(S_val : ℝ) < (q : ℝ)*(I.1 : ℝ) := by exact_mod_cast hb
  rw [S_val_eq] at hh
  linarith only [hh]

private lemma upper {I : IV} {x : ℝ} {p : ℤ} {q : ℕ}
    (h : InIV I x) (hq : 0 < q) (hb : (q : ℤ)*I.2 < p*S_val) :
    x < (p : ℝ)/q := by
  apply lt_of_iv_hi h
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ hqr).2
  have hh : (q : ℝ)*(I.2 : ℝ) < (p : ℝ)*(S_val : ℝ) := by exact_mod_cast hb
  rw [S_val_eq] at hh
  linarith only [hh]

private lemma window_mem (h : M536) : InIV window eightT1 := by
  unfold M536 at h
  have he := h.1.le
  have hf := h.2.1.le
  rw [show (1.4344626 : ℝ) =
    ((14344626 : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) by norm_num] at he
  rw [show (1.4344628 : ℝ) =
    ((14344628 : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) by norm_num] at hf
  exact inIV_bounds (by decide : 0 < (10000000 : ℕ)) he hf

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem numeric_result (hM536 : M536) : M540 := by
  have hl : InIV lowS (1/10 : ℝ) := inIV_ivRat (p := 1) (q := 10) (by decide)
  have hu : InIV highS (20 : ℝ) := by
    unfold highS
    rw [show (20 : ℝ) = ((20 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) by norm_num]
    exact inIV_ivRat (p:=20) (q:=1) (by decide)
  have hL := curve_bounds hl (by decide +kernel)
  have hU := curve_bounds hu (by decide +kernel)
  have hC := curve_bounds (window_mem hM536) (by decide +kernel)
  have L2lo : -0.035411 < curveCoef 2 (1/10) := by
    rw [show (-0.035411 : ℝ) = ((-35411 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) by norm_num]
    exact lower hL.1 (by decide) (by decide +kernel)
  have L2hi : curveCoef 2 (1/10) < -0.035410 := by
    rw [show (-0.035410 : ℝ) = ((-35410 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) by norm_num]
    exact upper hL.1 (by decide) (by decide +kernel)
  have L4lo : 0.35606 < curveCoef 4 (1/10) := by
    rw [show (0.35606 : ℝ) = ((35606 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) by norm_num]
    exact lower hL.2 (by decide) (by decide +kernel)
  have L4hi : curveCoef 4 (1/10) < 0.35607 := by
    rw [show (0.35607 : ℝ) = ((35607 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) by norm_num]
    exact upper hL.2 (by decide) (by decide +kernel)
  have U2lo : 5107.71 < curveCoef 2 20 := by
    rw [show (5107.71 : ℝ) = ((510771 : ℤ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num]
    exact lower hU.1 (by decide) (by decide +kernel)
  have U2hi : curveCoef 2 20 < 5107.72 := by
    rw [show (5107.72 : ℝ) = ((510772 : ℤ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num]
    exact upper hU.1 (by decide) (by decide +kernel)
  have U4lo : 34818.29 < curveCoef 4 20 := by
    rw [show (34818.29 : ℝ) = ((3481829 : ℤ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num]
    exact lower hU.2 (by decide) (by decide +kernel)
  have U4hi : curveCoef 4 20 < 34818.30 := by
    rw [show (34818.30 : ℝ) = ((3481830 : ℤ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num]
    exact upper hU.2 (by decide) (by decide +kernel)
  have C4lo : -3.77725 < curveCoef 4 eightT1 := by
    rw [show (-3.77725 : ℝ) = ((-377725 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) by norm_num]
    exact lower hC.2 (by decide) (by decide +kernel)
  have C4hi : curveCoef 4 eightT1 < -3.77723 := by
    rw [show (-3.77723 : ℝ) = ((-377723 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) by norm_num]
    exact upper hC.2 (by decide) (by decide +kernel)
  have wmem : InIV wBox mixW0 := by
    unfold wBox mixW0
    exact IJet.quot_mem (inIV_ivNeg hL.1) hU.1 (by decide +kernel)
  have wpos : 0 < mixW0 := by
    unfold mixW0
    exact div_pos (neg_pos.2 (lt_trans L2hi (by norm_num)))
      (lt_trans (by norm_num) U2lo)
  have hM4 : InIV mixQuartic (curveCoef 4 (1/10) + mixW0 * curveCoef 4 20) :=
    inIV_ivAdd hL.2 (inIV_ivMul wmem hU.2)
  have hA1 := alpha_bound hl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA2 := alpha_bound hu (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hMA : InIV mixAlpha (eightAlpha (1/10) + mixW0 * eightAlpha 20) :=
    inIV_ivAdd hA1 (inIV_ivMul wmem hA2)
  have mixed4 : 0.59745 < curveCoef 4 (1/10) + mixW0 * curveCoef 4 20 := by
    rw [show (0.59745 : ℝ) = ((59745 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) by norm_num]
    exact lower hM4 (by decide) (by decide +kernel)
  have mixedA : eightAlpha (1/10) + mixW0 * eightAlpha 20 < -0.14286 := by
    rw [show (-0.14286 : ℝ) = ((-14286 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) by norm_num]
    exact upper hMA (by decide) (by decide +kernel)
  exact ⟨L2lo,L2hi,L4lo,L4hi,U2lo,U2hi,U4lo,U4hi,C4lo,C4hi,wpos,mixed4,mixedA⟩

end
end Sphere.Work.M540

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Work.M540

theorem verifiedM540 (hM536 : M536) (hM538 : M538) : M540 :=
  numeric_result hM536

end Sphere.Proofs
