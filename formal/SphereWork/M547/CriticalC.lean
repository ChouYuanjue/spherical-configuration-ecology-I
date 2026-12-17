import SphereWork.M547.MixC
import SphereWork.M547.IntervalDataC

namespace Sphere.Work.M547C
noncomputable section
open scoped BigOperators
open Sphere Sphere.Tasks
open Sphere.Work.M547

lemma ivH_01_hi_neg : ivH_01.2 < 0 := by decide +kernel
lemma ivH_5_lo_pos : 0 < ivH_5.1 := by decide +kernel
lemma ivH_200_lo_pos : 0 < ivH_200.1 := by decide +kernel

lemma rawH2_01_neg : rawH2 (1 / 10) < 0 := by
  have hb := (bounds_of_inIV ivH_01_mem).2
  have hZ : (ivH_01.2 : ℝ) < 0 := by exact_mod_cast ivH_01_hi_neg
  have hneg : (ivH_01.2 : ℝ) / (S_nat : ℝ) < 0 := div_neg_of_neg_of_pos hZ S_posR
  exact hb.trans_lt hneg

lemma rawH2_5_pos : 0 < rawH2 5 := by
  have hb := (bounds_of_inIV ivH_5_mem).1
  have hZ : (0 : ℝ) < (ivH_5.1 : ℝ) := by exact_mod_cast ivH_5_lo_pos
  have hpos : 0 < (ivH_5.1 : ℝ) / (S_nat : ℝ) := div_pos hZ S_posR
  exact hpos.trans_le hb

lemma rawH2_200_pos : 0 < rawH2 200 := by
  have hb := (bounds_of_inIV ivH_200_mem).1
  have hZ : (0 : ℝ) < (ivH_200.1 : ℝ) := by exact_mod_cast ivH_200_lo_pos
  have hpos : 0 < (ivH_200.1 : ℝ) / (S_nat : ℝ) := div_pos hZ S_posR
  exact hpos.trans_le hb

lemma critC5_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < critC5 p := by
  unfold critC5
  have hneg1 : -(1 - p) < 0 := by linarith
  have hnum : 0 < (-(1 - p)) * rawH2 (1 / 10) := mul_pos_of_neg_of_neg hneg1 rawH2_01_neg
  exact div_pos hnum rawH2_5_pos

lemma critC200_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < critC200 p := by
  unfold critC200
  have hnegp : -p < 0 := by linarith
  have hnum : 0 < (-p) * rawH2 (1 / 10) := mul_pos_of_neg_of_neg hnegp rawH2_01_neg
  exact div_pos hnum rawH2_200_pos

lemma heightCoef_criticalMix (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    heightCoef (criticalMix p) codeQ = 0 := by
  have h5ne : rawH2 5 ≠ 0 := rawH2_5_pos.ne'
  have h200ne : rawH2 200 ≠ 0 := rawH2_200_pos.ne'
  rw [criticalMix_eq_mixF p]
  have h := heightCoef_linear3 (1 / 10) 5 200 1 (critC5 p) (critC200 p)
    (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  unfold critC5 critC200
  field_simp [h5ne, h200ne]
  ring

def atomA (s : ℝ) : ℝ := Real.exp (-s * codeQ) / s

lemma atomA_pos (s : ℝ) (hs : 0 < s) : 0 < atomA s := by
  unfold atomA
  positivity

lemma atomA_mul_expPot (s t : ℝ) (hs : s ≠ 0) :
    atomA s * expPot s t = scaledAtom s t := by
  unfold atomA expPot scaledAtom
  calc (Real.exp (-s * codeQ) / s) * Real.exp (s * t)
      = Real.exp (-s * codeQ) * Real.exp (s * t) / s := by ring
    _ = Real.exp (-s * codeQ + s * t) / s := by rw [Real.exp_add]
    _ = Real.exp (s * (t - codeQ)) / s := by
        congr 2
        ring

lemma finiteSpectrum_criticalMix {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    FiniteSpectrum (criticalMix p) 3 := by
  have hc5 := critC5_pos hp0 hp1
  have hc200 := critC200_pos hp0 hp1
  unfold FiniteSpectrum
  refine ⟨by norm_num, ?_⟩
  let lam : Fin 3 → ℝ := ![1/10, 5, 200]
  let w : Fin 3 → ℝ := ![atomA (1/10), critC5 p * atomA 5, critC200 p * atomA 200]
  refine ⟨w, lam, 0, ?_, ?_⟩
  · intro j
    fin_cases j
    · simp only [w, lam, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
      exact ⟨atomA_pos (1/10) (by norm_num), by norm_num⟩
    · simp only [w, lam, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
      exact ⟨mul_pos hc5 (atomA_pos 5 (by norm_num)), by norm_num⟩
    · simp only [w, lam, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one]
      exact ⟨mul_pos hc200 (atomA_pos 200 (by norm_num)), by norm_num⟩
  · intro t ht
    simp only [Fin.sum_univ_three, w, lam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one, zero_add]
    rw [criticalMix_eq_mixF p]
    simp only [mixF, one_mul]
    rw [show atomA (1/10) * expPot (1/10) t = scaledAtom (1/10) t by
          exact atomA_mul_expPot (1/10) t (by norm_num)]
    rw [show critC5 p * atomA 5 * expPot 5 t = critC5 p * scaledAtom 5 t by
          rw [mul_assoc, atomA_mul_expPot 5 t (by norm_num)]]
    rw [show critC200 p * atomA 200 * expPot 200 t = critC200 p * scaledAtom 200 t by
          rw [mul_assoc, atomA_mul_expPot 200 t (by norm_num)]]

end
end Sphere.Work.M547C
