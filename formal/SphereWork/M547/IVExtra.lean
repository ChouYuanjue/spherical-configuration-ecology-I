import SphereWork.M547.ExpIV

namespace Sphere.Work.M547
open scoped BigOperators

noncomputable section

/-- Reciprocal interval for a strictly positive input interval. -/
def ivInvPos (b : IV) : IV :=
  (idivDn (S_val * S_val) b.2, idivUp (S_val * S_val) b.1)

lemma inIV_ivInvPos {b : IV} {y : ℝ} (hb : InIV b y) (hb1 : 0 < b.1) :
    InIV (ivInvPos b) (1 / y) := by
  have hS : (0 : ℝ) < (S_nat : ℝ) := S_posR
  have hb1R : (0 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hb1
  have hy_pos : 0 < y := by
    nlinarith only [hb.1, hb1R, hS]
  have hb2R : (0 : ℝ) < (b.2 : ℝ) := by
    have h12 : (b.1 : ℝ) ≤ (b.2 : ℝ) := by linarith only [hb.1, hb.2]
    linarith only [hb1R, h12]
  have hb2Z : (0 : ℤ) < b.2 := by exact_mod_cast hb2R
  set l := idivDn (S_val * S_val) b.2
  have hlZ : l * b.2 ≤ S_val * S_val := by
    dsimp only [l]; exact idivDn_mul_le (S_val * S_val) b.2 hb2Z
  have hlR : (l : ℝ) * (b.2 : ℝ) ≤ (S_nat : ℝ) ^ 2 := by
    have hcast : ((l * b.2 : ℤ) : ℝ) ≤ ((S_val * S_val : ℤ) : ℝ) := by exact_mod_cast hlZ
    push_cast at hcast
    rw [S_val_eq] at hcast
    simpa [pow_two] using hcast
  have hl_le : (l : ℝ) ≤ (S_nat : ℝ) ^ 2 / (b.2 : ℝ) :=
    (le_div_iff₀ hb2R).2 (by simpa [mul_comm] using hlR)
  have hfrac : (S_nat : ℝ) ^ 2 / (b.2 : ℝ) ≤ (S_nat : ℝ) / y := by
    rw [div_le_div_iff₀ hb2R hy_pos]
    have hm := mul_le_mul_of_nonneg_left hb.2 hS.le
    nlinarith only [hm, hS]
  have hlo : (l : ℝ) ≤ (S_nat : ℝ) * y⁻¹ := by
    have := hl_le.trans hfrac
    simpa [div_eq_mul_inv] using this
  set u := idivUp (S_val * S_val) b.1
  have hupZ : S_val * S_val ≤ u * b.1 := by
    dsimp only [u]; exact le_idivUp_mul (S_val * S_val) b.1 hb1
  have hupR : (S_nat : ℝ) ^ 2 ≤ (u : ℝ) * (b.1 : ℝ) := by
    have hcast : ((S_val * S_val : ℤ) : ℝ) ≤ ((u * b.1 : ℤ) : ℝ) := by exact_mod_cast hupZ
    push_cast at hcast
    rw [S_val_eq] at hcast
    simpa [pow_two] using hcast
  have hu_ge : (S_nat : ℝ) ^ 2 / (b.1 : ℝ) ≤ (u : ℝ) :=
    (div_le_iff₀ hb1R).2 (by simpa [mul_comm] using hupR)
  have hfrac2 : (S_nat : ℝ) / y ≤ (S_nat : ℝ) ^ 2 / (b.1 : ℝ) := by
    rw [div_le_div_iff₀ hy_pos hb1R]
    have hm := mul_le_mul_of_nonneg_left hb.1 hS.le
    nlinarith only [hm, hS]
  have hhi : (S_nat : ℝ) * y⁻¹ ≤ (u : ℝ) := by
    have := hfrac2.trans hu_ge
    simpa [div_eq_mul_inv] using this
  simpa [InIV, ivInvPos, l, u] using ⟨hlo, hhi⟩

/-- Division interval for a strictly positive denominator. -/
def ivDivPos (a b : IV) : IV := ivMul a (ivInvPos b)

lemma inIV_ivDivPos {a b : IV} {x y : ℝ} (ha : InIV a x) (hb : InIV b y) (hb1 : 0 < b.1) :
    InIV (ivDivPos a b) (x / y) := by
  rw [div_eq_mul_inv]
  simpa [ivDivPos, one_div] using inIV_ivMul ha (inIV_ivInvPos hb hb1)

end
end Sphere.Work.M547
