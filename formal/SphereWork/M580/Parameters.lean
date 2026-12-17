import SphereTasks.Part5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Sphere.Proofs.M580Work

noncomputable section

structure ZData (q a b p r : ℝ) : Prop where
  qpos : 0 < q
  apos : 0 < a
  bpos : 0 < b
  ppos : 0 < p
  rpos : 0 < r
  aupper : a^2 < 3/5
  bupper : b^2 < 3/5
  anu : a ≠ b
  pnu : p ≠ r
  ab : a*b = q
  pr : p*r = q
  psq : p^2 = (1-a^2)/2
  rsq : r^2 = (1-b^2)/2

/-- A rational neighborhood sufficient to separate all unlisted edge values. -/
theorem zData_near {q a b : ℝ} (hlo : (8:ℝ)/25 < q) (hhi : q < 1/3)
    (hab : b ≤ a) (hb : 0 < b) (hprod : a*b = q) (hsum : a^2+b^2 = 1-3*q^2) :
    ZData q a b (Real.sqrt ((1-a^2)/2)) (Real.sqrt ((1-b^2)/2)) := by
  let p := Real.sqrt ((1-a^2)/2)
  let r := Real.sqrt ((1-b^2)/2)
  have hq : 0 < q := by linarith
  have ha : 0 < a := lt_of_lt_of_le hb hab
  have hqSq : 1/10 < q^2 := by nlinarith only [hlo,sq_nonneg (q-8/25)]
  have hsumUpper : a^2+b^2 < 7/10 := by linarith
  have haLoose : a^2 < 7/10 := by linarith [sq_nonneg b]
  have hprodSq : a^2*b^2 = q^2 := by rw [← mul_pow,hprod]
  have hbLower : 1/7 < b^2 := by
    by_contra! hsmall
    have hmul : a^2*b^2 ≤ (7/10:ℝ)*(1/7) :=
      mul_le_mul haLoose.le hsmall (sq_nonneg b) (by norm_num)
    nlinarith only [hmul,hprodSq,hqSq]
  have haUpper : a^2 < 3/5 := by linarith
  have hbUpper : b^2 < 3/5 := by
    have h : b^2 ≤ a^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha.le hb.le)]
    exact lt_of_le_of_lt h haUpper
  have hprad : 0 < (1-a^2)/2 := by linarith
  have hrrad : 0 < (1-b^2)/2 := by linarith
  have hp0 : 0 < p := Real.sqrt_pos.mpr hprad
  have hr0 : 0 < r := Real.sqrt_pos.mpr hrrad
  have hp2 : p^2 = (1-a^2)/2 := Real.sq_sqrt hprad.le
  have hr2 : r^2 = (1-b^2)/2 := Real.sq_sqrt hrrad.le
  have hpr : p*r = q := by
    apply (sq_eq_sq₀ (mul_nonneg hp0.le hr0.le) hq.le).mp
    rw [mul_pow,hp2,hr2]
    nlinarith only [hsum,hprodSq]
  have habNe : a ≠ b := by
    intro e
    have hdisc : 0 < (1+q)*(1-3*q) :=
      mul_pos (by linarith) (by linarith)
    have e' : a^2+b^2 = 2*(a*b) := by rw [e]; ring
    nlinarith only [hdisc,e',hsum,hprod]
  have hprNe : p ≠ r := by
    intro e
    have habSq : a^2 = b^2 := by rw [e] at hp2; linarith only [hp2,hr2]
    exact habNe ((sq_eq_sq₀ ha.le hb.le).mp habSq)
  exact ⟨hq,ha,hb,hp0,hr0,haUpper,hbUpper,habNe,hprNe,hprod,hpr,hp2,hr2⟩

end

end Sphere.Proofs.M580Work
