import SphereWork.M546.Slopes

namespace Sphere.Work.M546

open Sphere.Tasks Sphere.Work.M546.Reused
noncomputable section

private lemma lower_iv {I : IV} {x : ℝ} {p : ℤ} {q : ℕ}
    (h : InIV I x) (hq : 0 < q) (hb : p*S_val < (q : ℤ)*I.1) :
    (p : ℝ)/q < x := by
  apply lt_of_iv_lo h
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ hqr).2
  have hh : (p : ℝ)*(S_val : ℝ) < (q : ℝ)*(I.1 : ℝ) := by exact_mod_cast hb
  rw [S_val_eq] at hh
  linarith only [hh]

private lemma upper_iv {I : IV} {x : ℝ} {p : ℤ} {q : ℕ}
    (h : InIV I x) (hq : 0 < q) (hb : (q : ℤ)*I.2 < p*S_val) :
    x < (p : ℝ)/q := by
  apply lt_of_iv_hi h
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ hqr).2
  have hh : (q : ℝ)*(I.2 : ℝ) < (p : ℝ)*(S_val : ℝ) := by exact_mod_cast hb
  rw [S_val_eq] at hh
  linarith only [hh]

private lemma pos_iv {I : IV} {x : ℝ} (h : InIV I x) (hp : 0 < I.1) : 0 < x := by
  apply lt_of_iv_lo h
  simpa using (show (0:ℝ) < (I.1:ℝ) by exact_mod_cast hp)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem certificate (h : M536) : M546 := by
  have ht := t_mem h
  have hs := t_pos h
  have hf : 0 < factor eightT2 := Real.exp_pos _
  obtain ⟨a,b,ha,hb,hA,hB⟩ := slopes h (by decide +kernel) (by decide +kernel)
  have hap : 0 < a := pos_iv ha (by decide +kernel)
  have hbp : 0 < b := pos_iv hb (by decide +kernel)
  have hShift : InIV shiftBox (-a/b) := by
    simpa only [shiftBox,div_eq_mul_inv] using
      inIV_ivMul (inIV_ivNeg ha) (inIV_recip hb (by decide +kernel) (by decide +kernel))
  have hr : -(factor eightT2*a)/(factor eightT2*b) = -a/b := by
    field_simp [hf.ne',hbp.ne'] <;> ring
  obtain ⟨_,_,hDA,_⟩ := Expr.sound rawDE q_mem ht (by decide +kernel)
  obtain ⟨_,_,hPA,_⟩ := Expr.sound pureAE q_mem ht (by decide +kernel)
  obtain ⟨_,_,hPB,_⟩ := Expr.sound pureBE q_mem ht (by decide +kernel)
  rw [eval_D] at hDA
  rw [eval_pureA] at hPA
  rw [eval_pureB] at hPB
  have hD : 0 < rawD eightT2 := pos_iv hDA (by decide +kernel)
  have hquart := quartic_eq eightT2 hs.ne' hD.ne'
  have shiftLo : -44.9790 < -a/b := by
    rw [show (-44.9790 : ℝ) = ((-449790 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) by norm_num]
    exact lower_iv hShift (by decide) (by decide +kernel)
  have shiftHi : -a/b < -44.9789 := by
    rw [show (-44.9789 : ℝ) = ((-449789 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) by norm_num]
    exact upper_iv hShift (by decide) (by decide +kernel)
  have ALo : -0.78840 < pureA eightT2 := by
    rw [show (-0.78840 : ℝ) = ((-78840 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) by norm_num]
    exact lower_iv hPA (by decide) (by decide +kernel)
  have AHi : pureA eightT2 < -0.78838 := by
    rw [show (-0.78838 : ℝ) = ((-78838 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) by norm_num]
    exact upper_iv hPA (by decide) (by decide +kernel)
  have BLo : 7.11667 < pureB eightT2 := by
    rw [show (7.11667 : ℝ) = ((711667 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) by norm_num]
    exact lower_iv hPB (by decide) (by decide +kernel)
  have BHi : pureB eightT2 < 7.11669 := by
    rw [show (7.11669 : ℝ) = ((711669 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) by norm_num]
    exact upper_iv hPB (by decide) (by decide +kernel)
  unfold M546
  dsimp only
  rw [hA,hB,hr,hquart.1,hquart.2]
  exact ⟨mul_pos hf hap,mul_pos hf hbp,shiftLo,shiftHi,ALo,AHi,BLo,BHi⟩

end
end Sphere.Work.M546

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Work.M546

theorem verifiedM546 (hM536 : M536) : M546 := certificate hM536

end Sphere.Proofs
