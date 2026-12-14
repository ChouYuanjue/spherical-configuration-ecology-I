import SphereWork.M439.Trig
import SphereWork.M439.Loc

open Sphere.Tasks

namespace Sphere.Work.M439

private lemma inNIV_one : InNIV (nRat 1 1) (1 : ℝ) :=
  inNIV_eq (inNIV_nRat 1 1 (by decide)) (by norm_num)

private lemma inNIV_U {q_iv : NIV} {q : ℝ} (hq : InNIV q_iv q) (hq1 : q ≤ 1) :
    InNIV (nDiv (nScale (nSubClamped (nRat 1 1) q_iv) 3) 2) (3 * (1 - q) / 2) := by
  refine inNIV_eq (inNIV_nDiv (by decide : 0 < 2) (inNIV_nScale (k := 3) (inNIV_nSub hq1 inNIV_one hq))) ?_
  push_cast; ring

private lemma trigBox_inIV {right : Bool} {xl xh : ℕ} {x : ℝ}
    (hx : InNIV (ndn (xl * S_nat) D_nat, nup (xh * S_nat) D_nat) x)
    (hdom : if !right then xh ≤ 51200 else 51200 ≤ xl ∧ xh ≤ 55296)
    (hx_lo : (xl : ℝ) ≤ D_nat * x) (hx_hi : D_nat * x ≤ xh) :
    InIV (trigBox right xl xh).1 (Real.cos (Real.pi * x)) ∧
    InIV (trigBox right xl xh).2 (Real.sin (Real.pi * x)) := by
  have hS_val : (S_nat : ℝ) = 35184372088832 := by unfold S_nat; norm_num
  have hD_val : (D_nat : ℝ) = 102400 := by unfold D_nat; norm_num
  have hD_posN : 0 < D_nat := by unfold D_nat; decide
  cases right
  · simp only [Bool.not_false, ↓reduceIte] at hdom
    have hx_le : x ≤ 1 / 2 := by
      have : (xh : ℝ) ≤ 51200 := by exact_mod_cast hdom
      nlinarith only [hx_hi, this, hD_val]
    have hx2_hi : ((nup (xh * S_nat) D_nat : ℕ) : ℝ) ≤ (S_nat : ℝ) * (5001 / 10000) := by
      have hdiv := Nat.div_add_mod (D_nat - 1 + xh * S_nat) D_nat
      have hmod := Nat.mod_lt (D_nat - 1 + xh * S_nat) hD_posN
      rw [Nat.mul_comm] at hdiv
      have hup : (nup (xh * S_nat) D_nat : ℝ) * D_nat ≤ (xh : ℝ) * S_nat + D_nat := by
        exact_mod_cast (by unfold nup; omega : nup (xh * S_nat) D_nat * D_nat ≤ xh * S_nat + D_nat)
      have hxhR : (xh : ℝ) ≤ 51200 := by exact_mod_cast hdom
      nlinarith only [hup, hxhR, hD_val, hS_val]
    have htr := trig_inNIV hx hx_le hx2_hi
    simp only [trigBox, Bool.not_false, ↓reduceIte]
    exact ⟨toIV_inIV htr.1, toIV_inIV htr.2⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdom
    have hx_ge : (1 / 2 : ℝ) ≤ x := by
      have : (51200 : ℝ) ≤ xl := by exact_mod_cast hdom.1
      nlinarith only [hx_lo, this, hD_val]
    have hx_le : x ≤ 54 / 100 := by
      have : (xh : ℝ) ≤ 55296 := by exact_mod_cast hdom.2
      nlinarith only [hx_hi, this, hD_val]
    set xp_iv : NIV := (ndn ((xl - 51200) * S_nat) D_nat, nup ((xh - 51200) * S_nat) D_nat)
    have hxp_box : ((xl - 51200 : ℕ) : ℝ) ≤ D_nat * (x - 1 / 2) ∧ D_nat * (x - 1 / 2) ≤ (xh - 51200 : ℕ) := by
      have hxlR : (51200 : ℝ) ≤ xl := by exact_mod_cast hdom.1
      have hle : xl ≤ xh := by
        have : (xl : ℝ) ≤ xh := le_trans hx_lo hx_hi
        exact_mod_cast this
      rw [Nat.cast_sub hdom.1, Nat.cast_sub (le_trans hdom.1 hle)]
      constructor <;> nlinarith only [hx_lo, hx_hi, hD_val]
    have hxp_iv : InNIV xp_iv (x - 1 / 2) := by
      have h1 : ((ndn ((xl - 51200) * S_nat) D_nat : ℕ) : ℝ) * D_nat ≤ ((xl - 51200 : ℕ) : ℝ) * S_nat := by
        exact_mod_cast ndn_mul_le ((xl - 51200) * S_nat) D_nat
      have h2 : ((xh - 51200 : ℕ) : ℝ) * S_nat ≤ ((nup ((xh - 51200) * S_nat) D_nat : ℕ) : ℝ) * D_nat := by
        exact_mod_cast le_nup_mul ((xh - 51200) * S_nat) D_nat hD_posN
      constructor <;> simp only [xp_iv] <;> nlinarith only [h1, h2, hxp_box.1, hxp_box.2, D_posR, S_posR]
    have hxp_le : x - 1 / 2 ≤ 1 / 2 := by linarith only [hx_le]
    have hxp2_hi : ((xp_iv.2 : ℕ) : ℝ) ≤ (S_nat : ℝ) * (5001 / 10000) := by
      have hdiv := Nat.div_add_mod (D_nat - 1 + (xh - 51200) * S_nat) D_nat
      have hmod := Nat.mod_lt (D_nat - 1 + (xh - 51200) * S_nat) hD_posN
      rw [Nat.mul_comm] at hdiv
      have hup : (xp_iv.2 : ℝ) * D_nat ≤ ((xh - 51200 : ℕ) : ℝ) * S_nat + D_nat := by
        exact_mod_cast (by dsimp only [xp_iv, nup]; omega : xp_iv.2 * D_nat ≤ (xh - 51200) * S_nat + D_nat)
      have hxl_le_xh : xl ≤ xh := by exact_mod_cast (by linarith only [hx_lo, hx_hi] : (xl : ℝ) ≤ xh)
      have hsubR : ((xh - 51200 : ℕ) : ℝ) ≤ 4096 := by
        exact_mod_cast (by omega : xh - 51200 ≤ 4096)
      nlinarith only [hup, hsubR, hD_val, hS_val]
    have htr := trig_inNIV hxp_iv hxp_le hxp2_hi
    have hcos_eq : Real.cos (Real.pi * x) = (-1 : ℤ) * Real.sin (Real.pi * (x - 1 / 2)) := by
      rw [show Real.pi * x = Real.pi / 2 + Real.pi * (x - 1 / 2) by ring]
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hsin_eq : Real.sin (Real.pi * x) = Real.cos (Real.pi * (x - 1 / 2)) := by
      rw [show Real.pi * x = Real.pi / 2 + Real.pi * (x - 1 / 2) by ring]
      rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    simp only [trigBox, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨inIV_eq (inIV_iScale (toIV_inIV htr.2)) hcos_eq.symm, inIV_eq (toIV_inIV htr.1) hsin_eq.symm⟩

-- Wait: avoid `|> toIV_inIV` type mismatch: compose cleanly: `inIV_iScale (toIV_inIV htr.2)`!

private lemma trigMid_inIV {right : Bool} {xl xh : ℕ}
    (hlh : xl ≤ xh)
    (hdom : if !right then xh ≤ 51200 else 51200 ≤ xl ∧ xh ≤ 55296) :
    InIV (trigMid right xl xh) (Real.cos (Real.pi * (((xl + xh : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ)))) := by
  have hS_val : (S_nat : ℝ) = 35184372088832 := by unfold S_nat; norm_num
  have hD_val : (D_nat : ℝ) = 102400 := by unfold D_nat; norm_num
  have hD_posN : 0 < D_nat := by unfold D_nat; decide
  set xc : ℝ := ((xl + xh : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ)
  have hxc_eq : 2 * (D_nat : ℝ) * xc = (xl : ℝ) + xh := by
    simp only [xc]; push_cast; field_simp [D_posR.ne']
  cases right
  · simp only [Bool.not_false, ↓reduceIte] at hdom
    have hxc_le : xc ≤ 1 / 2 := by
      have : (xl : ℝ) ≤ xh := by exact_mod_cast hlh
      have : (xh : ℝ) ≤ 51200 := by exact_mod_cast hdom
      nlinarith only [hxc_eq, hD_val, ‹(xl : ℝ) ≤ xh›, ‹(xh : ℝ) ≤ 51200›]
    have hxc_iv := inNIV_nRat (xl + xh) (2 * D_nat) (by positivity)
    have hxc2_hi : ((nRat (xl + xh) (2 * D_nat)).2 : ℝ) ≤ (S_nat : ℝ) * (5001 / 10000) := by
      have hdiv := Nat.div_add_mod ((2 * D_nat) - 1 + (xl + xh) * S_nat) (2 * D_nat)
      have hmod := Nat.mod_lt ((2 * D_nat) - 1 + (xl + xh) * S_nat) (by positivity : 0 < 2 * D_nat)
      rw [Nat.mul_comm] at hdiv
      have hup : (nup ((xl + xh) * S_nat) (2 * D_nat) : ℝ) * (2 * D_nat) ≤
          ((xl + xh : ℕ) : ℝ) * S_nat + 2 * D_nat := by
        exact_mod_cast (by unfold nup; omega : nup ((xl + xh) * S_nat) (2 * D_nat) * (2 * D_nat) ≤ (xl + xh) * S_nat + 2 * D_nat)
      have hsum : ((xl + xh : ℕ) : ℝ) ≤ 102400 := by
        exact_mod_cast (by omega : xl + xh ≤ 102400)
      unfold nRat; nlinarith only [hup, hsum, hD_val, hS_val]
    have htr := trig_inNIV hxc_iv hxc_le hxc2_hi
    simp only [trigMid, Bool.not_false, ↓reduceIte]
    exact toIV_inIV htr.1
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdom
    have hxpc_eq : xc - 1 / 2 = ((xl + xh - 102400 : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ) := by
      have hsub : 102400 ≤ xl + xh := by omega
      rw [Nat.cast_sub hsub]; push_cast [xc]; field_simp [D_posR.ne']; rw [hD_val]
    have hxp_iv := inNIV_nRat (xl + xh - 102400) (2 * D_nat) (by positivity)
    rw [← hxpc_eq] at hxp_iv
    have hxp_le : xc - 1 / 2 ≤ 1 / 2 := by
      have h1 : xl + xh ≤ 110592 := by omega
      have h2 : ((xl + xh : ℕ) : ℝ) ≤ 110592 := by exact_mod_cast h1
      push_cast at h2
      nlinarith only [hxc_eq, h2, hD_val]
    have hxp2_hi : ((nRat (xl + xh - 102400) (2 * D_nat)).2 : ℝ) ≤ (S_nat : ℝ) * (5001 / 10000) := by
      have hdiv := Nat.div_add_mod ((2 * D_nat) - 1 + (xl + xh - 102400) * S_nat) (2 * D_nat)
      have hmod := Nat.mod_lt ((2 * D_nat) - 1 + (xl + xh - 102400) * S_nat) (by positivity : 0 < 2 * D_nat)
      rw [Nat.mul_comm] at hdiv
      have hup : (nup ((xl + xh - 102400) * S_nat) (2 * D_nat) : ℝ) * (2 * D_nat) ≤
          ((xl + xh - 102400 : ℕ) : ℝ) * S_nat + 2 * D_nat := by
        exact_mod_cast (by unfold nup; omega : nup ((xl + xh - 102400) * S_nat) (2 * D_nat) * (2 * D_nat) ≤ (xl + xh - 102400) * S_nat + 2 * D_nat)
      have hsum : ((xl + xh - 102400 : ℕ) : ℝ) ≤ 8192 := by
        exact_mod_cast (by omega : xl + xh - 102400 ≤ 8192)
      unfold nRat; nlinarith only [hup, hsum, hD_val, hS_val]
    have htr := trig_inNIV hxp_iv hxp_le hxp2_hi
    have hcos_eq : Real.cos (Real.pi * xc) = (-1 : ℤ) * Real.sin (Real.pi * (xc - 1 / 2)) := by
      rw [show Real.pi * xc = Real.pi / 2 + Real.pi * (xc - 1 / 2) by ring]
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    simp only [trigMid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact inIV_eq (inIV_iScale (toIV_inIV htr.2)) hcos_eq.symm

private lemma inNIV_of_box {lo hi : ℕ} {z : ℝ} (hz : (lo : ℝ) ≤ (D_nat : ℝ) * z ∧ (D_nat : ℝ) * z ≤ hi) :
    InNIV (ndn (lo * S_nat) D_nat, nup (hi * S_nat) D_nat) z := by
  have hD_posN : 0 < D_nat := by unfold D_nat; decide
  have h1 : ((ndn (lo * S_nat) D_nat : ℕ) : ℝ) * (D_nat : ℝ) ≤ (lo * S_nat : ℕ) := by
    exact_mod_cast ndn_mul_le (lo * S_nat) D_nat
  have h2 : ((hi * S_nat : ℕ) : ℝ) ≤ ((nup (hi * S_nat) D_nat : ℕ) : ℝ) * (D_nat : ℝ) := by
    exact_mod_cast le_nup_mul (hi * S_nat) D_nat hD_posN
  push_cast at h1 h2
  constructor <;> nlinarith only [h1, h2, hz.1, hz.2, D_posR, S_posR]

private lemma inIV_delta {lo hi : ℕ} {z c : ℝ}
    (hz : (lo : ℝ) ≤ (D_nat : ℝ) * z ∧ (D_nat : ℝ) * z ≤ hi)
    (hc_eq : c = ((lo + hi : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ)) :
    InIV (idivDn (((lo : ℤ) - hi) * S_val) (2 * D_val), idivUp (((hi : ℤ) - lo) * S_val) (2 * D_val)) (z - c) := by
  have hD2 : (0 : ℤ) < 2 * D_val := by unfold D_val; decide
  have hdnR : (idivDn (((lo : ℤ) - hi) * S_val) (2 * D_val) : ℝ) * (2 * (D_val : ℝ)) ≤ ((lo : ℝ) - hi) * S_val := by
    exact_mod_cast idivDn_mul_le (((lo : ℤ) - hi) * S_val) (2 * D_val) hD2
  have hupR : ((hi : ℝ) - lo) * S_val ≤ (idivUp (((hi : ℤ) - lo) * S_val) (2 * D_val) : ℝ) * (2 * (D_val : ℝ)) := by
    exact_mod_cast le_idivUp_mul (((hi : ℤ) - lo) * S_val) (2 * D_val) hD2
  have hdiff : (lo : ℝ) - hi ≤ 2 * (D_nat : ℝ) * (z - c) ∧ 2 * (D_nat : ℝ) * (z - c) ≤ hi - lo := by
    have hcancel : (2 * (D_nat : ℝ)) * c = (lo : ℝ) + hi := by
      rw [hc_eq]; push_cast; field_simp [D_posR.ne']
    constructor <;> linarith only [hz.1, hz.2, hcancel]
  have hD2R : (0 : ℝ) < 2 * (D_val : ℝ) := by rw [D_val_eq]; exact mul_pos two_pos D_posR
  rw [D_val_eq] at hdnR hupR hD2R
  rw [S_val_eq] at hdnR hupR
  have h1 : (idivDn (((lo : ℤ) - hi) * S_val) (2 * D_val) : ℝ) ≤ (S_nat : ℝ) * (z - c) :=
    le_of_mul_le_mul_right (by nlinarith only [hdnR, hdiff.1]) hD2R
  have h2 : (S_nat : ℝ) * (z - c) ≤ (idivUp (((hi : ℤ) - lo) * S_val) (2 * D_val) : ℝ) :=
    le_of_mul_le_mul_right (by nlinarith only [hupR, hdiff.2]) hD2R
  simpa only [InNIV, InIV, S_val_eq] using And.intro h1 h2

private lemma boxV_inNIV {q_iv r_iv : NIV} {co_iv : IV} {q r x : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hq : InNIV q_iv q) (hr : InNIV r_iv r) (hco : InIV co_iv (Real.cos (Real.pi * x)))
    {vB : NIV} (hb : boxV q_iv r_iv co_iv = some vB) :
    InNIV vB (3 * (1 + gapBase q r x + Real.sqrt (q * r)) / 4) := by
  have omq_nn : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have omr_nn : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have h1mq := inNIV_nSub hq1 inNIV_one hq
  have h1mr := inNIV_nSub hr1 inNIV_one hr
  have hgB := inIV_iMul (toIV_inIV (inNIV_nRoot (mul_nonneg omq_nn omr_nn) (inNIV_nMul h1mq h1mr))) hco
  have hsqr := toIV_inIV (inNIV_nRoot (mul_nonneg hq0 hr0) (inNIV_nMul hq hr))
  have h1 : InIV (S_val, S_val) (1 : ℝ) := ⟨by rw [mul_one], by rw [mul_one]⟩
  have hsum := inIV_iAdd (inIV_iAdd h1 hgB) hsqr
  have hinner := inIV_iDivPos (by decide : (0 : ℤ) < 4) (inIV_iScale (k := (3 : ℤ)) hsum)
  unfold boxV at hb
  dsimp only at hb
  split_ifs at hb with hnn
  · cases hb
    have hin1 : ((Int.toNat (ivDivPosInt (ivScale (ivAdd (ivAdd (S_val, S_val)
        (ivMul (toIV (nRoot (nMul (nSubClamped (nRat 1 1) q_iv) (nSubClamped (nRat 1 1) r_iv)))) co_iv))
        (toIV (nRoot (nMul q_iv r_iv)))) 3) 4).1 : ℕ) : ℝ) =
        ((ivDivPosInt (ivScale (ivAdd (ivAdd (S_val, S_val)
          (ivMul (toIV (nRoot (nMul (nSubClamped (nRat 1 1) q_iv) (nSubClamped (nRat 1 1) r_iv)))) co_iv))
          (toIV (nRoot (nMul q_iv r_iv)))) 3) 4).1 : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    have hlo_nn : 0 ≤ (ivDivPosInt (ivScale (ivAdd (ivAdd (S_val, S_val)
        (ivMul (toIV (nRoot (nMul (nSubClamped (nRat 1 1) q_iv) (nSubClamped (nRat 1 1) r_iv)))) co_iv))
        (toIV (nRoot (nMul q_iv r_iv)))) 3) 4).2 :=
      le_trans hnn (by
        have h1R := hinner.1; have h2R := hinner.2
        have : ((ivDivPosInt (ivScale (ivAdd (ivAdd (S_val, S_val)
            (ivMul (toIV (nRoot (nMul (nSubClamped (nRat 1 1) q_iv) (nSubClamped (nRat 1 1) r_iv)))) co_iv))
            (toIV (nRoot (nMul q_iv r_iv)))) 3) 4).1 : ℝ) ≤
            ((ivDivPosInt (ivScale (ivAdd (ivAdd (S_val, S_val)
            (ivMul (toIV (nRoot (nMul (nSubClamped (nRat 1 1) q_iv) (nSubClamped (nRat 1 1) r_iv)))) co_iv))
            (toIV (nRoot (nMul q_iv r_iv)))) 3) 4).2 : ℝ) := le_trans h1R h2R
        exact_mod_cast this)
    have hin2 : ((Int.toNat (ivDivPosInt (ivScale (ivAdd (ivAdd (S_val, S_val)
        (ivMul (toIV (nRoot (nMul (nSubClamped (nRat 1 1) q_iv) (nSubClamped (nRat 1 1) r_iv)))) co_iv))
        (toIV (nRoot (nMul q_iv r_iv)))) 3) 4).2 : ℕ) : ℝ) =
        ((ivDivPosInt (ivScale (ivAdd (ivAdd (S_val, S_val)
          (ivMul (toIV (nRoot (nMul (nSubClamped (nRat 1 1) q_iv) (nSubClamped (nRat 1 1) r_iv)))) co_iv))
          (toIV (nRoot (nMul q_iv r_iv)))) 3) 4).2 : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg hlo_nn
    refine ⟨?_, ?_⟩
    · rw [hin1, ← S_val_eq]
      exact hinner.1.trans_eq (by unfold gapBase; push_cast; ring)
    · rw [hin2, ← S_val_eq]
      exact (le_of_eq (by unfold gapBase; push_cast; ring)).trans hinner.2

private lemma tailFN_inIV {q_iv r_iv x_iv : NIV} {co_iv : IV} {q r x : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hq : InNIV q_iv q) (hr : InNIV r_iv r) (hx : InNIV x_iv x)
    (hco : InIV co_iv (Real.cos (Real.pi * x)))
    {out : IV} (ht : tailFN q_iv r_iv x_iv co_iv = some out) :
    InIV out (objF q r x) := by
  have hUq := inNIV_U hq hq1
  have hUr := inNIV_U hr hr1
  have husum := inNIV_nDiv (by decide : 0 < 2) (inNIV_nAdd (inNIV_nPow24 hUq) (inNIV_nPow24 hUr))
  have hb : boxV q_iv r_iv co_iv =
      let one := nRat 1 1
      let omq := nSubClamped one q_iv
      let omr := nSubClamped one r_iv
      let gB := ivMul (toIV (nRoot (nMul omq omr))) co_iv
      let sqr := toIV (nRoot (nMul q_iv r_iv))
      let inner := ivDivPosInt (ivScale (ivAdd (ivAdd (S_val, S_val) gB) sqr) 3) 4
      if 0 ≤ inner.1 then some (inner.1.toNat, inner.2.toNat) else none := rfl
  unfold tailFN at ht
  dsimp only at ht
  split_ifs at ht with hnn
  cases ht
  have hvB : InNIV (Int.toNat (ivDivPosInt (ivScale (ivAdd (ivAdd (S_val, S_val)
      (ivMul (toIV (nRoot (nMul (nSubClamped (nRat 1 1) q_iv) (nSubClamped (nRat 1 1) r_iv)))) co_iv))
      (toIV (nRoot (nMul q_iv r_iv)))) 3) 4).1,
      Int.toNat (ivDivPosInt (ivScale (ivAdd (ivAdd (S_val, S_val)
      (ivMul (toIV (nRoot (nMul (nSubClamped (nRat 1 1) q_iv) (nSubClamped (nRat 1 1) r_iv)))) co_iv))
      (toIV (nRoot (nMul q_iv r_iv)))) 3) 4).2)
      (3 * (1 + gapBase q r x + Real.sqrt (q * r)) / 4) := by
    apply boxV_inNIV hq0 hq1 hr0 hr1 hq hr hco
    unfold boxV; dsimp only; split_ifs; rfl
  have hv24 := inNIV_nScale (k := 2) (inNIV_nPow24 hvB)
  have hhalf : InIV (idivDn S_val 2, idivUp S_val 2) ((1 : ℝ) / 2) := by
    have h1 : (idivDn S_val 2 : ℝ) * 2 ≤ S_val := by exact_mod_cast idivDn_mul_le S_val 2 (by decide)
    have h2 : (S_val : ℝ) ≤ (idivUp S_val 2 : ℝ) * 2 := by exact_mod_cast le_idivUp_mul S_val 2 (by decide)
    constructor <;> linarith only [h1, h2]
  have hlin := inIV_iScale (k := (24 : ℤ)) (inIV_iMul (toIV_inIV inNIV_PI) (inIV_iSub (toIV_inIV hx) hhalf))
  have h3 : InIV (3 * S_val, 3 * S_val) (3 : ℝ) := ⟨le_of_eq (by push_cast; ring), le_of_eq (by push_cast; ring)⟩
  have htot := inIV_iSub (inIV_iAdd (inIV_iAdd (toIV_inIV husum) (toIV_inIV hv24)) hlin) h3
  refine inIV_eq htot ?_
  unfold objF; push_cast; ring

private noncomputable def objFq_deriv (t r xc : ℝ) : ℝ :=
  (3 * (1 + gapBase t r xc + Real.sqrt (t * r)) / 4) ^ 23 *
    (18 * (Real.sqrt r / Real.sqrt t - Real.sqrt (1 - r) / Real.sqrt (1 - t) * Real.cos (Real.pi * xc))) -
  18 * (3 * (1 - t) / 2) ^ 23

private noncomputable def objFx_deriv (q r s : ℝ) : ℝ :=
  -36 * ((3 * (1 + gapBase q r s + Real.sqrt (q * r)) / 4) ^ 23 *
    (Real.sqrt (1 - q) * Real.sqrt (1 - r)) * (Real.pi * Real.sin (Real.pi * s))) + 24 * Real.pi

private lemma dfqIV_inIV {q_iv r_iv : NIV} {co_iv v23 : IV} {wq r xc : ℝ}
    (hwq0 : 0 < wq) (hwq1 : wq < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hq : InNIV q_iv wq) (hr : InNIV r_iv r)
    (hco : InIV co_iv (Real.cos (Real.pi * xc)))
    (hv23 : InIV v23 ((3 * (1 + gapBase wq r xc + Real.sqrt (wq * r)) / 4) ^ 23))
    (haL : 0 < (nRoot q_iv).1) (hcL : 0 < (nRoot (nSubClamped (nRat 1 1) q_iv)).1) :
    InIV (dfqIV q_iv r_iv co_iv v23) (objFq_deriv wq r xc) := by
  have homq := inNIV_nSub hwq1.le inNIV_one hq
  have homr := inNIV_nSub hr1.le inNIV_one hr
  have ha := inNIV_nRoot hwq0.le hq
  have hb := inNIV_nRoot hr0.le hr
  have hc := inNIV_nRoot (sub_pos.mpr hwq1).le homq
  have hd := inNIV_nRoot (sub_pos.mpr hr1).le homr
  have ha_pos : 0 < Real.sqrt wq := Real.sqrt_pos.mpr hwq0
  have hc_pos : 0 < Real.sqrt (1 - wq) := Real.sqrt_pos.mpr (sub_pos.mpr hwq1)
  have hdiv1 := toIV_inIV (inNIV_nDivNIV ha_pos haL hb ha)
  have hdiv2 := inIV_iMul (toIV_inIV (inNIV_nDivNIV hc_pos hcL hd hc)) hco
  have hgq := inIV_iScale (k := (18 : ℤ)) (inIV_iSub hdiv1 hdiv2)
  have hU23 := inIV_iScale (k := (18 : ℤ)) (toIV_inIV (inNIV_nPow23 (inNIV_U hq hwq1.le)))
  have htot := inIV_iSub (inIV_iMul hv23 hgq) hU23
  refine inIV_eq htot ?_
  unfold objFq_deriv; push_cast; ring

private lemma dfxIV_inIV {q_iv r_iv : NIV} {si_iv v23 : IV} {q r s : ℝ}
    (hq1 : q ≤ 1) (hr1 : r ≤ 1)
    (hq : InNIV q_iv q) (hr : InNIV r_iv r)
    (hsi : InIV si_iv (Real.sin (Real.pi * s)))
    (hv23 : InIV v23 ((3 * (1 + gapBase q r s + Real.sqrt (q * r)) / 4) ^ 23)) :
    InIV (dfxIV q_iv r_iv si_iv v23) (objFx_deriv q r s) := by
  have homq := inNIV_nSub hq1 inNIV_one hq
  have homr := inNIV_nSub hr1 inNIV_one hr
  have hc := inNIV_nRoot (sub_nonneg.mpr hq1) homq
  have hd := inNIV_nRoot (sub_nonneg.mpr hr1) homr
  have hmul3 := inIV_iMul (inIV_iMul hv23 (toIV_inIV (inNIV_nMul hc hd)))
    (inIV_iMul (toIV_inIV inNIV_PI) hsi)
  have htot := inIV_iAdd (inIV_iScale (k := (-36 : ℤ)) hmul3) (inIV_iScale (k := (24 : ℤ)) (toIV_inIV inNIV_PI))
  refine inIV_eq htot ?_
  unfold objFx_deriv; push_cast; ring

private lemma hasDerivAt_objFq {r xc t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun s => objF s r xc) (objFq_deriv t r xc) t := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have htr : t * r ≠ 0 := (mul_pos ht0 hr0).ne'
  have hom : (1 - t) * (1 - r) ≠ 0 := (mul_pos h1mt h1mr).ne'
  have hd_u : HasDerivAt (fun s => ((3 * (1 - s) / 2) ^ 24 + (3 * (1 - r) / 2) ^ 24) / 2)
      (-18 * (3 * (1 - t) / 2) ^ 23) t := by
    have hi : HasDerivAt (fun s : ℝ => 3 * (1 - s) / 2) (-3 / 2) t := by
      have h := (((hasDerivAt_id' t).const_sub 1).const_mul 3).div_const 2
      exact h.congr_deriv (by ring)
    have hp := ((hi.fun_pow 24).add_const ((3 * (1 - r) / 2) ^ 24)).div_const 2
    exact hp.congr_deriv (by ring)
  have hd_sqr : HasDerivAt (fun s => Real.sqrt (s * r)) (Real.sqrt r / (2 * Real.sqrt t)) t := by
    have hi : HasDerivAt (fun s : ℝ => s * r) r t := (hasDerivAt_id' t).mul_const r |>.congr_deriv (by ring)
    have h := (Real.hasDerivAt_sqrt htr).comp t hi
    refine h.congr_deriv ?_
    rw [Real.sqrt_mul ht0.le]
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
    have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
    field_simp [hst, hsr]; linarith
  have hd_som : HasDerivAt (fun s => Real.sqrt ((1 - s) * (1 - r))) (-Real.sqrt (1 - r) / (2 * Real.sqrt (1 - t))) t := by
    have hi : HasDerivAt (fun s : ℝ => (1 - s) * (1 - r)) (-(1 - r)) t :=
      ((hasDerivAt_id' t).const_sub 1).mul_const (1 - r) |>.congr_deriv (by ring)
    have h := (Real.hasDerivAt_sqrt hom).comp t hi
    refine h.congr_deriv ?_
    rw [Real.sqrt_mul h1mt.le]
    have hst : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1mt).ne'
    have hsr : Real.sqrt (1 - r) ≠ 0 := (Real.sqrt_pos.mpr h1mr).ne'
    have hsq : Real.sqrt (1 - r) * Real.sqrt (1 - r) = 1 - r := Real.mul_self_sqrt h1mr.le
    field_simp [hst, hsr]; linarith
  have hd_gb : HasDerivAt (fun s => gapBase s r xc)
      (-Real.sqrt (1 - r) / (2 * Real.sqrt (1 - t)) * Real.cos (Real.pi * xc)) t := by
    simpa [gapBase] using hd_som.mul_const (Real.cos (Real.pi * xc))
  have hd_in : HasDerivAt (fun s => 3 * (1 + gapBase s r xc + Real.sqrt (s * r)) / 4)
      (3 / 4 * (-Real.sqrt (1 - r) / (2 * Real.sqrt (1 - t)) * Real.cos (Real.pi * xc) +
        Real.sqrt r / (2 * Real.sqrt t))) t := by
    have h := ((((hd_gb.const_add 1).fun_add hd_sqr).const_mul 3).div_const 4)
    exact h.congr_deriv (by ring)
  have hd_v : HasDerivAt (fun s => 2 * (3 * (1 + gapBase s r xc + Real.sqrt (s * r)) / 4) ^ 24)
      (48 * (3 * (1 + gapBase t r xc + Real.sqrt (t * r)) / 4) ^ 23 *
        (3 / 4 * (-Real.sqrt (1 - r) / (2 * Real.sqrt (1 - t)) * Real.cos (Real.pi * xc) +
          Real.sqrt r / (2 * Real.sqrt t)))) t := by
    have h := (hd_in.fun_pow 24).const_mul 2
    exact h.congr_deriv (by ring)
  have hd_tot := ((hd_u.fun_add hd_v).add_const (24 * Real.pi * (xc - 1 / 2))).sub_const 3
  refine hd_tot.congr_deriv ?_
  unfold objFq_deriv
  have h1 : -Real.sqrt (1 - r) / (2 * Real.sqrt (1 - t)) * Real.cos (Real.pi * xc) =
      -(Real.sqrt (1 - r) / Real.sqrt (1 - t) * Real.cos (Real.pi * xc)) / 2 := by ring
  have h2 : Real.sqrt r / (2 * Real.sqrt t) = (Real.sqrt r / Real.sqrt t) / 2 := by ring
  rw [h1, h2]
  generalize (3 * (1 - t) / 2) ^ 23 = u
  generalize (3 * (1 + gapBase t r xc + Real.sqrt (t * r)) / 4) ^ 23 = v
  generalize Real.sqrt r / Real.sqrt t = a
  generalize Real.sqrt (1 - r) / Real.sqrt (1 - t) * Real.cos (Real.pi * xc) = b
  ring

private lemma objF_swap (q r x : ℝ) : objF q r x = objF r q x := by
  unfold objF gapBase
  rw [mul_comm (1 - q) (1 - r), mul_comm q r]
  ring

private lemma hasDerivAt_objFr {q xc t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s => objF q s xc) (objFq_deriv t q xc) t := by
  have h := hasDerivAt_objFq ht0 ht1 hq0 hq1 (xc := xc)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => objF_swap q s xc)

private lemma hasDerivAt_objFx {q r s : ℝ} (hq1 : q ≤ 1) (_hr1 : r ≤ 1) :
    HasDerivAt (fun t => objF q r t) (objFx_deriv q r s) s := by
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t)) (-Real.pi * Real.sin (Real.pi * s)) s := by
    have h := (Real.hasDerivAt_cos (Real.pi * s)).comp s ((hasDerivAt_id' s).const_mul Real.pi)
    exact h.congr_deriv (by ring)
  have hd_gb : HasDerivAt (fun t => gapBase q r t)
      (Real.sqrt ((1 - q) * (1 - r)) * (-Real.pi * Real.sin (Real.pi * s))) s := by
    simpa [gapBase] using hcos.const_mul (Real.sqrt ((1 - q) * (1 - r)))
  have hd_in : HasDerivAt (fun t => 3 * (1 + gapBase q r t + Real.sqrt (q * r)) / 4)
      (3 / 4 * (Real.sqrt ((1 - q) * (1 - r)) * (-Real.pi * Real.sin (Real.pi * s)))) s := by
    have h := (((hd_gb.const_add 1).add_const (Real.sqrt (q * r))).const_mul 3).div_const 4
    exact h.congr_deriv (by ring)
  have hd_v : HasDerivAt (fun t => 2 * (3 * (1 + gapBase q r t + Real.sqrt (q * r)) / 4) ^ 24)
      (48 * (3 * (1 + gapBase q r s + Real.sqrt (q * r)) / 4) ^ 23 *
        (3 / 4 * (Real.sqrt ((1 - q) * (1 - r)) * (-Real.pi * Real.sin (Real.pi * s))))) s := by
    have h := (hd_in.fun_pow 24).const_mul 2
    exact h.congr_deriv (by ring)
  have hd_lin : HasDerivAt (fun t : ℝ => 24 * Real.pi * (t - 1 / 2)) (24 * Real.pi) s := by
    have h := ((hasDerivAt_id' s).sub_const (1 / 2 : ℝ)).const_mul (24 * Real.pi)
    exact h.congr_deriv (by ring)
  have hd_tot := ((hd_v.const_add (((3 * (1 - q) / 2) ^ 24 + (3 * (1 - r) / 2) ^ 24) / 2)).fun_add hd_lin).sub_const 3
  refine hd_tot.congr_deriv ?_
  unfold objFx_deriv
  rw [Real.sqrt_mul (sub_nonneg.mpr hq1)]
  generalize (3 * (1 + gapBase q r s + Real.sqrt (q * r)) / 4) ^ 23 = v
  ring

private lemma mvt_box {f f' : ℝ → ℝ} {lo hi c z : ℝ} (hc : lo ≤ c ∧ c ≤ hi) (hz : lo ≤ z ∧ z ≤ hi)
    (hf : ∀ t ∈ Set.Icc lo hi, HasDerivAt f (f' t) t) :
    ∃ w ∈ Set.Icc lo hi, f z - f c = f' w * (z - c) := by
  rcases lt_trichotomy c z with hcz | rfl | hzc
  · have hmvt := exists_hasDerivAt_eq_slope f f' hcz
      (fun t ht => (hf t ⟨le_trans hc.1 ht.1, le_trans ht.2 hz.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => hf t ⟨le_trans hc.1 ht.1.le, le_trans ht.2.le hz.2⟩)
    rcases hmvt with ⟨w, hw, heq⟩
    refine ⟨w, ⟨le_trans hc.1 hw.1.le, le_trans hw.2.le hz.2⟩, ?_⟩
    rw [heq, div_mul_cancel₀ _ (sub_ne_zero.mpr hcz.ne')]
  · exact ⟨c, hc, by ring⟩
  · have hmvt := exists_hasDerivAt_eq_slope f f' hzc
      (fun t ht => (hf t ⟨le_trans hz.1 ht.1, le_trans ht.2 hc.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => hf t ⟨le_trans hz.1 ht.1.le, le_trans ht.2.le hc.2⟩)
    rcases hmvt with ⟨w, hw, heq⟩
    refine ⟨w, ⟨le_trans hz.1 hw.1.le, le_trans hw.2.le hc.2⟩, ?_⟩
    have : f c - f z = f' w * (c - z) := by rw [heq, div_mul_cancel₀ _ (sub_ne_zero.mpr hzc.ne')]
    linarith only [this]

private lemma iv_pos_sound {iv : IV} {val : ℝ} (hv : InIV iv val) (hpos : (0 : ℤ) < iv.1) : 0 ≤ val := by
  have h0 : (0 : ℝ) < iv.1 := by exact_mod_cast hpos
  have hS : (0 : ℝ) < S_val := by rw [S_val_eq]; exact S_posR
  nlinarith only [h0, hv.1, hS]

lemma leaf_sound {right : Bool} {kind ql qh rl rh xl xh : ℕ} {q r x : ℝ}
    (hq : (ql : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ qh)
    (hr : (rl : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ rh)
    (hx : (xl : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ xh)
    (hok : leafOK right kind ql qh rl rh xl xh = true) :
    0 ≤ objF q r x := by
  unfold leafOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hqlh, hqh_bd⟩, hrlh⟩, hrh_bd⟩, hxlh⟩, hxh_bd⟩, hdom_b⟩, hk⟩
  have hD_val : (D_nat : ℝ) = 102400 := by unfold D_nat; norm_num
  have hq0 : 0 ≤ q := by
    have : (0 : ℝ) ≤ ql := Nat.cast_nonneg ql
    nlinarith only [this, hq.1, D_posR]
  have hr0 : 0 ≤ r := by
    have : (0 : ℝ) ≤ rl := Nat.cast_nonneg rl
    nlinarith only [this, hr.1, D_posR]
  have hq1 : q ≤ 1 := by
    have : (qh : ℝ) ≤ 102400 := by exact_mod_cast hqh_bd
    nlinarith only [this, hq.2, hD_val]
  have hr1 : r ≤ 1 := by
    have : (rh : ℝ) ≤ 102400 := by exact_mod_cast hrh_bd
    nlinarith only [this, hr.2, hD_val]
  have hdom : if !right then xh ≤ 51200 else 51200 ≤ xl ∧ xh ≤ 55296 := by
    cases right
    · simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hdom_b ⊢; exact hdom_b
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hdom_b ⊢; exact ⟨hdom_b, hxh_bd⟩
  by_cases hk0 : kind = 0
  · simp only [hk0, ↓reduceIte, beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
    rcases hk with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    have h1R : (33622 : ℝ) ≤ ql := by exact_mod_cast h1
    have h2R : (qh : ℝ) ≤ 34644 := by exact_mod_cast h2
    have h3R : (33622 : ℝ) ≤ rl := by exact_mod_cast h3
    have h4R : (rh : ℝ) ≤ 34644 := by exact_mod_cast h4
    have h5R : (50688 : ℝ) ≤ xl := by exact_mod_cast h5
    have h6R : (xh : ℝ) ≤ 51712 := by exact_mod_cast h6
    apply loc_nonneg
    · exact ⟨by nlinarith only [h1R, hq.1, hD_val], by nlinarith only [h2R, hq.2, hD_val]⟩
    · exact ⟨by nlinarith only [h3R, hr.1, hD_val], by nlinarith only [h4R, hr.2, hD_val]⟩
    · exact ⟨by nlinarith only [h5R, hx.1, hD_val], by nlinarith only [h6R, hx.2, hD_val]⟩
  · have hk0b : (kind == 0) = false := beq_false_of_ne hk0
    simp only [hk0b, Bool.false_eq_true, ↓reduceIte] at hk
    have hq_iv := inNIV_of_box hq
    have hr_iv := inNIV_of_box hr
    have hx_iv := inNIV_of_box hx
    have htr := trigBox_inIV hx_iv hdom hx.1 hx.2
    by_cases hk1 : kind = 1
    · simp only [hk1, ↓reduceIte, beq_self_eq_true] at hk
      cases htf : tailFN (ndn (ql * S_nat) D_nat, nup (qh * S_nat) D_nat)
          (ndn (rl * S_nat) D_nat, nup (rh * S_nat) D_nat)
          (ndn (xl * S_nat) D_nat, nup (xh * S_nat) D_nat) (trigBox right xl xh).1 with
      | none => rw [htf] at hk; simp at hk
      | some iv =>
        rw [htf] at hk
        simp only [decide_eq_true_eq] at hk
        exact iv_pos_sound (tailFN_inIV hq0 hq1 hr0 hr1 hq_iv hr_iv hx_iv htr.1 htf) hk
    · have hk1b : (kind == 1) = false := beq_false_of_ne hk1
      simp only [hk1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hk
      rcases hk with ⟨⟨⟨⟨hql10, hqh99⟩, hrl10⟩, hrh99⟩, hlin⟩
      unfold linearOK at hlin
      dsimp only at hlin
      set q_iv := (ndn (ql * S_nat) D_nat, nup (qh * S_nat) D_nat)
      set r_iv := (ndn (rl * S_nat) D_nat, nup (rh * S_nat) D_nat)
      set qc_iv := nRat (ql + qh) (2 * D_nat)
      set rc_iv := nRat (rl + rh) (2 * D_nat)
      set xc_iv := nRat (xl + xh) (2 * D_nat)
      split_ifs at hlin with hpos_ab
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos_ab
        rcases hpos_ab with ⟨⟨⟨haL, hbL⟩, hcL⟩, hdL⟩
        cases htf : tailFN qc_iv rc_iv xc_iv (trigMid right xl xh) with
        | none => rw [htf] at hlin; simp at hlin
        | some fc =>
          cases hbv : boxV q_iv r_iv (trigBox right xl xh).1 with
          | none => rw [htf, hbv] at hlin; simp at hlin
          | some vB =>
            rw [htf, hbv] at hlin
            simp only [decide_eq_true_eq] at hlin
            set qc : ℝ := ((ql + qh : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ)
            set rc : ℝ := ((rl + rh : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ)
            set xc : ℝ := ((xl + xh : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ)
            have hD2N : 0 < 2 * D_nat := Nat.mul_pos (by decide) (by unfold D_nat; decide)
            have hqc_iv : InNIV qc_iv qc := inNIV_nRat (ql + qh) (2 * D_nat) hD2N
            have hrc_iv : InNIV rc_iv rc := inNIV_nRat (rl + rh) (2 * D_nat) hD2N
            have hxc_iv : InNIV xc_iv xc := inNIV_nRat (xl + xh) (2 * D_nat) hD2N
            have hq_mem : (ql : ℝ) / D_nat ≤ q ∧ q ≤ qh / D_nat := ⟨(div_le_iff₀' D_posR).mpr hq.1, (le_div_iff₀' D_posR).mpr hq.2⟩
            have hr_mem : (rl : ℝ) / D_nat ≤ r ∧ r ≤ rh / D_nat := ⟨(div_le_iff₀' D_posR).mpr hr.1, (le_div_iff₀' D_posR).mpr hr.2⟩
            have hx_mem : (xl : ℝ) / D_nat ≤ x ∧ x ≤ xh / D_nat := ⟨(div_le_iff₀' D_posR).mpr hx.1, (le_div_iff₀' D_posR).mpr hx.2⟩
            have hqlhR : (ql : ℝ) ≤ qh := by exact_mod_cast hqlh
            have hrlhR : (rl : ℝ) ≤ rh := by exact_mod_cast hrlh
            have hxlhR : (xl : ℝ) ≤ xh := by exact_mod_cast hxlh
            have hqc_mem : (ql : ℝ) / D_nat ≤ qc ∧ qc ≤ qh / D_nat := by
              have hmul : 2 * (D_nat : ℝ) * qc = (ql : ℝ) + qh := by simp only [qc]; push_cast; field_simp [D_posR.ne']
              constructor <;> [refine (div_le_iff₀ D_posR).mpr ?_; refine (le_div_iff₀ D_posR).mpr ?_] <;> nlinarith only [hqlhR, hmul]
            have hrc_mem : (rl : ℝ) / D_nat ≤ rc ∧ rc ≤ rh / D_nat := by
              have hmul : 2 * (D_nat : ℝ) * rc = (rl : ℝ) + rh := by simp only [rc]; push_cast; field_simp [D_posR.ne']
              constructor <;> [refine (div_le_iff₀ D_posR).mpr ?_; refine (le_div_iff₀ D_posR).mpr ?_] <;> nlinarith only [hrlhR, hmul]
            have hxc_mem : (xl : ℝ) / D_nat ≤ xc ∧ xc ≤ xh / D_nat := by
              have hmul : 2 * (D_nat : ℝ) * xc = (xl : ℝ) + xh := by simp only [xc]; push_cast; field_simp [D_posR.ne']
              constructor <;> [refine (div_le_iff₀ D_posR).mpr ?_; refine (le_div_iff₀ D_posR).mpr ?_] <;> nlinarith only [hxlhR, hmul]
            have hq_box_open : ∀ t ∈ Set.Icc ((ql : ℝ) / D_nat) (qh / D_nat), 0 < t ∧ t < 1 := by
              intro t ht
              have hlo : (10240 : ℝ) ≤ ql := by exact_mod_cast hql10
              have hhi : (qh : ℝ) ≤ 101376 := by exact_mod_cast hqh99
              have hlo' : (10240 : ℝ) / D_nat ≤ t := le_trans ((div_le_div_iff_of_pos_right D_posR).mpr hlo) ht.1
              have hhi' : t ≤ (101376 : ℝ) / D_nat := le_trans ht.2 ((div_le_div_iff_of_pos_right D_posR).mpr hhi)
              rw [hD_val] at hlo' hhi'; constructor <;> linarith only [hlo', hhi']
            have hr_box_open : ∀ t ∈ Set.Icc ((rl : ℝ) / D_nat) (rh / D_nat), 0 < t ∧ t < 1 := by
              intro t ht
              have hlo : (10240 : ℝ) ≤ rl := by exact_mod_cast hrl10
              have hhi : (rh : ℝ) ≤ 101376 := by exact_mod_cast hrh99
              have hlo' : (10240 : ℝ) / D_nat ≤ t := le_trans ((div_le_div_iff_of_pos_right D_posR).mpr hlo) ht.1
              have hhi' : t ≤ (101376 : ℝ) / D_nat := le_trans ht.2 ((div_le_div_iff_of_pos_right D_posR).mpr hhi)
              rw [hD_val] at hlo' hhi'; constructor <;> linarith only [hlo', hhi']
            have hrc_op := hr_box_open rc hrc_mem
            have hq_op := hq_box_open q hq_mem
            have hr_op := hr_box_open r hr_mem
            rcases mvt_box hqc_mem hq_mem (fun t ht => hasDerivAt_objFq (xc := xc) (hq_box_open t ht).1 (hq_box_open t ht).2 hrc_op.1 hrc_op.2) with ⟨wq, hwq, hFq_eq⟩
            rcases mvt_box hrc_mem hr_mem (fun t ht => hasDerivAt_objFr (xc := xc) hq_op.1 hq_op.2 (hr_box_open t ht).1 (hr_box_open t ht).2) with ⟨wr, hwr, hFr_eq⟩
            rcases mvt_box hxc_mem hx_mem (fun s _ => hasDerivAt_objFx hq1 hr1) with ⟨wx, hwx, hFx_eq⟩
            have hwq_op := hq_box_open wq hwq
            have hwr_op := hr_box_open wr hwr
            have hwq_iv := inNIV_of_box ⟨(div_le_iff₀' D_posR).mp hwq.1, (le_div_iff₀' D_posR).mp hwq.2⟩
            have hwr_iv := inNIV_of_box ⟨(div_le_iff₀' D_posR).mp hwr.1, (le_div_iff₀' D_posR).mp hwr.2⟩
            have hwx_box : (xl : ℝ) ≤ D_nat * wx ∧ D_nat * wx ≤ xh := ⟨(div_le_iff₀' D_posR).mp hwx.1, (le_div_iff₀' D_posR).mp hwx.2⟩
            have hwx_iv := inNIV_of_box hwx_box
            have hxc_box : (xl : ℝ) ≤ D_nat * xc ∧ D_nat * xc ≤ xh := ⟨(div_le_iff₀' D_posR).mp hxc_mem.1, (le_div_iff₀' D_posR).mp hxc_mem.2⟩
            have hrc_box : (rl : ℝ) ≤ D_nat * rc ∧ D_nat * rc ≤ rh := ⟨(div_le_iff₀' D_posR).mp hrc_mem.1, (le_div_iff₀' D_posR).mp hrc_mem.2⟩
            have hxc_tr := trigBox_inIV (inNIV_of_box hxc_box) hdom hxc_box.1 hxc_box.2
            have hwx_tr := trigBox_inIV hwx_iv hdom hwx_box.1 hwx_box.2
            have hq_r_v23 := toIV_inIV (inNIV_nPow23 (boxV_inNIV hwq_op.1.le hwq_op.2.le hrc_op.1.le hrc_op.2.le hwq_iv (inNIV_of_box hrc_box) hxc_tr.1 hbv))
            have hqr_wr_v23 : InIV (toIV (nPow23 vB)) ((3 * (1 + gapBase wr q xc + Real.sqrt (wr * q)) / 4) ^ 23) := by
              refine inIV_eq (toIV_inIV (inNIV_nPow23 (boxV_inNIV hq_op.1.le hq_op.2.le hwr_op.1.le hwr_op.2.le hq_iv hwr_iv hxc_tr.1 hbv))) ?_
              have hswap : gapBase q wr xc = gapBase wr q xc := by unfold gapBase; rw [mul_comm (1 - q) (1 - wr)]
              rw [hswap, mul_comm q wr]
            have hqr_wx_v23 := toIV_inIV (inNIV_nPow23 (boxV_inNIV hq_op.1.le hq_op.2.le hr_op.1.le hr_op.2.le hq_iv hr_iv hwx_tr.1 hbv))
            have hdfq := dfqIV_inIV hwq_op.1 hwq_op.2 hrc_op.1 hrc_op.2 hwq_iv (inNIV_of_box hrc_box) hxc_tr.1 hq_r_v23 haL hcL
            have hdfr := dfqIV_inIV hwr_op.1 hwr_op.2 hq_op.1 hq_op.2 hwr_iv hq_iv hxc_tr.1 hqr_wr_v23 hbL hdL
            have hdfx := dfxIV_inIV hq1 hr1 hq_iv hr_iv hwx_tr.2 hqr_wx_v23
            have hqc_op := hq_box_open qc hqc_mem
            have hfc := tailFN_inIV hqc_op.1.le hqc_op.2.le hrc_op.1.le hrc_op.2.le hqc_iv hrc_iv hxc_iv (trigMid_inIV hxlh hdom) htf
            have hdq_iv := inIV_delta hq (rfl : qc = ((ql + qh : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ))
            have hdr_iv := inIV_delta hr (rfl : rc = ((rl + rh : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ))
            have hdx_iv := inIV_delta hx (rfl : xc = ((xl + xh : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ))
            have htot := inIV_iAdd hfc (inIV_iAdd (inIV_iMul hdfq hdq_iv) (inIV_iAdd (inIV_iMul hdfr hdr_iv) (inIV_iMul hdfx hdx_iv)))
            have heq : objF q r x = objF qc rc xc + (objFq_deriv wq rc xc * (q - qc) + (objFq_deriv wr q xc * (r - rc) + objFx_deriv q r wx * (x - xc))) := by
              linarith only [hFq_eq, hFr_eq, hFx_eq]
            rw [← heq] at htot
            exact iv_pos_sound htot hlin

lemma tree_covers (right : Bool) (t : BTree) (ql qh rl rh xl xh : ℕ) (q r x : ℝ)
    (hq : (ql : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ qh)
    (hr : (rl : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ rh)
    (hx : (xl : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ xh)
    (hok : treeCheck right t ql qh rl rh xl xh = true) :
    0 ≤ objF q r x := by
  induction t generalizing ql qh rl rh xl xh with
  | leaf k => exact leaf_sound hq hr hx hok
  | splitQ m l r_t ihl ihr =>
    simp only [treeCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases hm : (D_nat : ℝ) * q ≤ m
    · exact ihl ql m rl rh xl xh ⟨hq.1, hm⟩ hr hx hok.1.2
    · exact ihr m qh rl rh xl xh ⟨by linarith only [not_le.mp hm], hq.2⟩ hr hx hok.2
  | splitR m l r_t ihl ihr =>
    simp only [treeCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases hm : (D_nat : ℝ) * r ≤ m
    · exact ihl ql qh rl m xl xh hq ⟨hr.1, hm⟩ hx hok.1.2
    · exact ihr ql qh m rh xl xh hq ⟨by linarith only [not_le.mp hm], hr.2⟩ hx hok.2
  | splitX m l r_t ihl ihr =>
    simp only [treeCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases hm : (D_nat : ℝ) * x ≤ m
    · exact ihl ql qh rl rh xl m hq hr ⟨hx.1, hm⟩ hok.1.2
    · exact ihr ql qh rl rh m xh hq hr ⟨by linarith only [not_le.mp hm], hx.2⟩ hok.2

end Sphere.Work.M439
