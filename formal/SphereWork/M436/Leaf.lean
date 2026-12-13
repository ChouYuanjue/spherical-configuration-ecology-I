import SphereWork.M436.Trig

namespace Sphere.Work.M436

private lemma inNIV_one : InNIV (nRat 1 1) (1 : ℝ) :=
  inNIV_eq (inNIV_nRat 1 1 (by decide)) (by norm_num)

private lemma inNIV_U {a_iv : NIV} {a : ℝ} (ha : InNIV a_iv a) :
    InNIV (nDiv (nScale (nAdd (nRat 1 1) a_iv) 3) 4) (3 * (1 + a) / 4) := by
  refine inNIV_eq (inNIV_nDiv (by decide : 0 < 4) (inNIV_nScale (k := 3) (inNIV_nAdd inNIV_one ha))) ?_
  push_cast; ring

private lemma inNIV_V {a_iv x_iv : NIV} {a x : ℝ} (ha : InNIV a_iv a) (ha1 : a ^ 2 ≤ 1)
    (hco : InNIV (nCos x_iv) (Real.cos (Real.pi * x))) :
    InNIV (nMul (nDiv (nScale (nSubClamped (nRat 1 1) (nSq a_iv)) 3) 4) (nAdd (nRat 1 1) (nCos x_iv)))
      (3 * (1 - a ^ 2) * (1 + Real.cos (Real.pi * x)) / 4) := by
  have h1pco := inNIV_nAdd inNIV_one hco
  have h1ma2 := inNIV_nSub ha1 inNIV_one (inNIV_nSq ha)
  have hV := inNIV_nMul (inNIV_nDiv (by decide : 0 < 4) (inNIV_nScale (k := 3) h1ma2)) h1pco
  refine inNIV_eq hV ?_; push_cast; ring

private lemma tailFN_inIV {a_iv x_iv : NIV} {a x : ℝ}
    (ha : InNIV a_iv a) (hx : InNIV x_iv x)
    (ha_hi : a ≤ 1 / 2) (hx_hi : x ≤ 2 / 5) (hx2_hi : (x_iv.2 : ℝ) ≤ (S_nat : ℝ) * (41 / 100)) :
    InIV (tailFN a_iv x_iv) (objF a x) := by
  have ha_iv_nn : (0 : ℝ) ≤ (a_iv.1 : ℝ) := Nat.cast_nonneg _
  have ha0 : 0 ≤ a := by nlinarith only [ha.1, ha_iv_nn, S_posR]
  have h1a : a ^ 2 ≤ 1 := by nlinarith only [ha0, ha_hi]
  have htrig := trig_inNIV hx hx_hi hx2_hi
  have huv := inNIV_nAdd (inNIV_nPow20 (inNIV_U ha)) (inNIV_nPow20 (inNIV_V ha h1a htrig.1))
  have h13 : InIV (idivDn S_val 3, idivUp S_val 3) ((1 : ℝ) / 3) := by
    have h1R : (idivDn S_val 3 : ℝ) * 3 ≤ (S_val : ℝ) := by
      exact_mod_cast idivDn_mul_le S_val 3 (by decide)
    have h2R : (S_val : ℝ) ≤ (idivUp S_val 3 : ℝ) * 3 := by
      exact_mod_cast le_idivUp_mul S_val 3 (by decide)
    constructor <;> linarith only [h1R, h2R]
  have hslope := inIV_iMul (toIV_inIV inNIV_TS) (inIV_iSub (toIV_inIV hx) h13)
  have h2 : InIV (2 * S_val, 2 * S_val) (2 : ℝ) := ⟨le_of_eq (by push_cast; ring), le_of_eq (by push_cast; ring)⟩
  have hfin := inIV_iSub (inIV_iAdd (toIV_inIV huv) hslope) h2
  unfold tailFN objF
  exact hfin

private noncomputable def objFa_deriv (t xc : ℝ) : ℝ :=
  20 * ((3 * (1 + t) / 4) ^ 19 * (3 / 4) +
    ((3 * (1 - t ^ 2) * (1 + Real.cos (Real.pi * xc)) / 4) ^ 19 *
      (-3 * t / 2 * (1 + Real.cos (Real.pi * xc)))))

private noncomputable def objFx_deriv (a s : ℝ) : ℝ :=
  -15 * ((3 * (1 - a ^ 2) * (1 + Real.cos (Real.pi * s)) / 4) ^ 19 *
    (1 - a ^ 2) * Real.pi * Real.sin (Real.pi * s)) + 20 * Real.pi / Real.sqrt 3

private lemma gaIV_inIV {a_iv x_iv : NIV} {wa xc : ℝ}
    (hwa : InNIV a_iv wa) (hwa1 : wa ^ 2 ≤ 1)
    (hco : InNIV (nCos x_iv) (Real.cos (Real.pi * xc))) :
    InIV (gaIV a_iv x_iv) (objFa_deriv wa xc) := by
  let hU := inNIV_U hwa
  let hV := inNIV_V hwa hwa1 hco
  let h1pco := inNIV_nAdd inNIV_one hco
  let hu19 := toIV_inIV (inNIV_nDiv (by decide : 0 < 4) (inNIV_nScale (k := 3) (inNIV_nPow19 hU)))
  let hv19c := inNIV_nMul (inNIV_nPow19 hV) h1pco
  let hneg := inIV_iScale (k := (1 : ℤ)) (inIV_iDivPos (by decide : (0 : ℤ) < 2) (inIV_iScale (k := (-3 : ℤ)) (toIV_inIV (inNIV_nMul hv19c hwa))))
  let htot := inIV_iScale (k := (20 : ℤ)) (inIV_iAdd hu19 hneg)
  unfold gaIV objFa_deriv
  refine inIV_eq htot ?_
  generalize (3 * (1 + wa) / 4) = u
  generalize (3 * (1 - wa ^ 2) * (1 + Real.cos (Real.pi * xc)) / 4) = v
  generalize (Real.cos (Real.pi * xc)) = c
  push_cast; ring

private lemma gxIV_inIV {a_iv x_iv : NIV} {a wx : ℝ}
    (ha : InNIV a_iv a) (ha1 : a ^ 2 ≤ 1)
    (hco : InNIV (nCos x_iv) (Real.cos (Real.pi * wx)))
    (hsi : InNIV (nSin x_iv) (Real.sin (Real.pi * wx))) :
    InIV (gxIV a_iv x_iv) (objFx_deriv a wx) := by
  let hV := inNIV_V ha ha1 hco
  let h1ma2 := inNIV_nSub ha1 inNIV_one (inNIV_nSq ha)
  let hneg := inIV_iScale (k := (-15 : ℤ)) (toIV_inIV (inNIV_nMul (inNIV_nMul (inNIV_nMul (inNIV_nPow19 hV) h1ma2) inNIV_PI) hsi))
  let htot := inIV_iAdd hneg (toIV_inIV inNIV_TS)
  unfold gxIV objFx_deriv
  refine inIV_eq htot ?_
  generalize (3 * (1 - a ^ 2) * (1 + Real.cos (Real.pi * wx)) / 4) = v
  generalize Real.sin (Real.pi * wx) = s
  push_cast; ring

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hf : ∀ y, f y = g y) (hd : f' = g') : HasDerivAt g g' x := by
  have h1 : f = g := funext hf
  subst h1; subst hd; exact h

private lemma hasDerivAt_objFa (xc t : ℝ) :
    HasDerivAt (fun s => objF s xc) (objFa_deriv t xc) t := by
  have hi1 : HasDerivAt (fun s : ℝ => 3 * (1 + s) / 4) (3 / 4) t := by
    have h := (((hasDerivAt_id' t).const_add 1).const_mul 3).div_const 4
    exact h.congr_deriv (by ring)
  have hi2 : HasDerivAt (fun s : ℝ => 3 * (1 - s ^ 2) * (1 + Real.cos (Real.pi * xc)) / 4)
      (-3 * t / 2 * (1 + Real.cos (Real.pi * xc))) t := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id' t).fun_pow 2
    have h := (((hsq.const_sub 1).const_mul 3).mul_const (1 + Real.cos (Real.pi * xc))).div_const 4
    exact h.congr_deriv (by ring)
  have hd := (((hi1.fun_pow 20).fun_add (hi2.fun_pow 20)).add_const (20 * Real.pi / Real.sqrt 3 * (xc - 1 / 3))).sub_const 2
  refine hd.congr_deriv ?_
  unfold objFa_deriv
  generalize (3 * (1 + t) / 4) ^ 19 = u
  generalize (3 * (1 - t ^ 2) * (1 + Real.cos (Real.pi * xc)) / 4) ^ 19 = v
  ring

private lemma hasDerivAt_objFx (a s : ℝ) :
    HasDerivAt (fun t => objF a t) (objFx_deriv a s) s := by
  have hcos : HasDerivAt (fun t : ℝ => 1 + Real.cos (Real.pi * t)) (-Real.pi * Real.sin (Real.pi * s)) s := by
    have h := ((Real.hasDerivAt_cos (Real.pi * s)).comp s ((hasDerivAt_id' s).const_mul Real.pi)).const_add 1
    exact h.congr_deriv (by ring)
  have hinner : HasDerivAt (fun t : ℝ => 3 * (1 - a ^ 2) * (1 + Real.cos (Real.pi * t)) / 4)
      (3 * (1 - a ^ 2) * (-Real.pi * Real.sin (Real.pi * s)) / 4) s := by
    have h := (hcos.const_mul (3 * (1 - a ^ 2) / 4))
    refine hasDerivAt_of_eq h (fun _ => by ring) (by ring)
  have hlin : HasDerivAt (fun t : ℝ => 20 * Real.pi / Real.sqrt 3 * (t - 1 / 3)) (20 * Real.pi / Real.sqrt 3) s := by
    have h := ((hasDerivAt_id' s).sub_const (1 / 3 : ℝ)).const_mul (20 * Real.pi / Real.sqrt 3)
    exact h.congr_deriv (by ring)
  have hd := (((hinner.fun_pow 20).const_add ((3 * (1 + a) / 4) ^ 20)).fun_add hlin).sub_const 2
  refine hd.congr_deriv ?_
  unfold objFx_deriv
  generalize (3 * (1 - a ^ 2) * (1 + Real.cos (Real.pi * s)) / 4) ^ 19 = v
  ring

lemma mvt_box {f f' : ℝ → ℝ} {lo hi c z : ℝ} (hc : lo ≤ c ∧ c ≤ hi) (hz : lo ≤ z ∧ z ≤ hi)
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

private lemma nup_mul_le_add (m d : ℕ) (hd : 0 < d) : nup m d * d ≤ m + d := by
  have hdiv := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [Nat.mul_comm] at hdiv
  unfold nup
  omega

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
  rw [D_val_eq] at hD2R
  rw [D_val_eq, S_val_eq] at hdnR hupR
  have h1 : (idivDn (((lo : ℤ) - hi) * S_val) (2 * D_val) : ℝ) ≤ (S_nat : ℝ) * (z - c) := by
    refine le_of_mul_le_mul_right ?_ hD2R
    nlinarith only [hdnR, hdiff.1]
  have h2 : (S_nat : ℝ) * (z - c) ≤ (idivUp (((hi : ℤ) - lo) * S_val) (2 * D_val) : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hD2R
    nlinarith only [hupR, hdiff.2]
  simpa only [InNIV, InIV, S_val_eq] using And.intro h1 h2

private lemma leaf_kind1_ok {tF : IV} {val : ℝ}
    (htF : InIV tF val) (hpos : (0 : ℤ) < tF.1) : 0 ≤ val := by
  have h0 : (0 : ℝ) < (tF.1 : ℝ) := by exact_mod_cast hpos
  have hle : (tF.1 : ℝ) ≤ (S_nat : ℝ) * val := by
    simpa [InIV, S_val_eq] using htF.1
  nlinarith only [h0, hle, S_posR]

private lemma leaf_kind2_ok {fc ga gx da dx : IV}
    {fval gaval gxval daval dxval fpt : ℝ}
    (hfc : InIV fc fval) (hga : InIV ga gaval) (hgx : InIV gx gxval)
    (hda : InIV da daval) (hdx : InIV dx dxval)
    (heq : fpt - fval = gaval * daval + gxval * dxval)
    (hpos : (0 : ℤ) < (ivAdd (ivAdd fc (ivMul ga da)) (ivMul gx dx)).1) :
    0 ≤ fpt := by
  have hmulA := inIV_iMul hga hda
  have hmulX := inIV_iMul hgx hdx
  have htot := inIV_iAdd (inIV_iAdd hfc hmulA) hmulX
  have hpt : fpt = fval + gaval * daval + gxval * dxval := by linarith only [heq]
  rw [← hpt] at htot
  exact leaf_kind1_ok htot hpos

lemma leaf_sound {kind al ah xl xh : ℕ} {a x : ℝ}
    (ha : (al : ℝ) ≤ (D_nat : ℝ) * a ∧ (D_nat : ℝ) * a ≤ ah)
    (hx : (xl : ℝ) ≤ (D_nat : ℝ) * x ∧ (D_nat : ℝ) * x ≤ xh)
    (hok : leafOK kind al ah xl xh = true) :
    (332 / 1000 : ℝ) ≤ a ∧ a ≤ 335 / 1000 ∧ (332 / 1000 : ℝ) ≤ x ∧ x ≤ 335 / 1000 ∨ 0 ≤ objF a x := by
  unfold leafOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨halh, hah10240⟩, hxlh⟩, hxh8192⟩, hk⟩
  have hD_posN : 0 < D_nat := by unfold D_nat; decide
  have hal_nn : (0 : ℝ) ≤ (al : ℝ) := Nat.cast_nonneg al
  have hxl_nn : (0 : ℝ) ≤ (xl : ℝ) := Nat.cast_nonneg xl
  have ha0 : 0 ≤ a := by nlinarith only [hal_nn, ha.1, D_posR]
  have hx0 : 0 ≤ x := by nlinarith only [hxl_nn, hx.1, D_posR]
  have hD_val : (D_nat : ℝ) = 20480 := by unfold D_nat; norm_num
  have ha_hi : a ≤ 1 / 2 := by
    have : (ah : ℝ) ≤ 10240 := by exact_mod_cast hah10240
    nlinarith only [ha.2, this, hD_val]
  have hx_hi : x ≤ 2 / 5 := by
    have : (xh : ℝ) ≤ 8192 := by exact_mod_cast hxh8192
    nlinarith only [hx.2, this, hD_val]
  have ha_iv := inNIV_of_box ha
  have hx_iv := inNIV_of_box hx
  have hx2_hi : ((nup (xh * S_nat) D_nat : ℕ) : ℝ) ≤ (S_nat : ℝ) * (41 / 100) := by
    have hxhR : (xh : ℝ) ≤ 8192 := by exact_mod_cast hxh8192
    have hup : (nup (xh * S_nat) D_nat : ℝ) * (D_nat : ℝ) ≤ (xh : ℝ) * (S_nat : ℝ) + (D_nat : ℝ) := by
      exact_mod_cast nup_mul_le_add (xh * S_nat) D_nat hD_posN
    have hS_val : (S_nat : ℝ) = 35184372088832 := by unfold S_nat; norm_num
    nlinarith only [hxhR, hup, hD_val, hS_val]
  by_cases hk0 : kind = 0
  · simp only [hk0, ↓reduceIte, beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
    rcases hk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have h1R : 332 * (D_nat : ℝ) ≤ 1000 * al := by exact_mod_cast h1
    have h2R : 1000 * (ah : ℝ) ≤ 335 * D_nat := by exact_mod_cast h2
    have h3R : 332 * (D_nat : ℝ) ≤ 1000 * xl := by exact_mod_cast h3
    have h4R : 1000 * (xh : ℝ) ≤ 335 * D_nat := by exact_mod_cast h4
    left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith only [hD_val, D_posR, ha.1, ha.2, hx.1, hx.2, h1R, h2R, h3R, h4R]
  · have hk0b : (kind == 0) = false := beq_false_of_ne hk0
    simp only [hk0b, Bool.false_eq_true, ↓reduceIte] at hk
    by_cases hk1 : kind = 1
    · simp only [hk1, ↓reduceIte, beq_self_eq_true, decide_eq_true_eq] at hk
      right
      exact leaf_kind1_ok (tailFN_inIV ha_iv hx_iv ha_hi hx_hi hx2_hi) hk
    · have hk1b : (kind == 1) = false := beq_false_of_ne hk1
      simp only [hk1b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hk
      right
      set ac : ℝ := ((al + ah : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ)
      set xc : ℝ := ((xl + xh : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ)
      have hac_iv : InNIV (nRat (al + ah) (2 * D_nat)) ac := inNIV_nRat (al + ah) (2 * D_nat) (by positivity)
      have hxc_iv : InNIV (nRat (xl + xh) (2 * D_nat)) xc := inNIV_nRat (xl + xh) (2 * D_nat) (by positivity)
      have halhR : (al : ℝ) ≤ ah := by exact_mod_cast halh
      have hxlhR : (xl : ℝ) ≤ xh := by exact_mod_cast hxlh
      have hac_mem : (al : ℝ) / D_nat ≤ ac ∧ ac ≤ ah / D_nat := by
        have hac_mul : 2 * (D_nat : ℝ) * ac = (al : ℝ) + ah := by
          simp only [ac]; push_cast; field_simp [D_posR.ne']
        constructor
        · refine (div_le_iff₀ D_posR).mpr ?_; nlinarith only [halhR, hac_mul]
        · refine (le_div_iff₀ D_posR).mpr ?_; nlinarith only [halhR, hac_mul]
      have hxc_mem : (xl : ℝ) / D_nat ≤ xc ∧ xc ≤ xh / D_nat := by
        have hxc_mul : 2 * (D_nat : ℝ) * xc = (xl : ℝ) + xh := by
          simp only [xc]; push_cast; field_simp [D_posR.ne']
        constructor
        · refine (div_le_iff₀ D_posR).mpr ?_; nlinarith only [hxlhR, hxc_mul]
        · refine (le_div_iff₀ D_posR).mpr ?_; nlinarith only [hxlhR, hxc_mul]
      have ha_mem : (al : ℝ) / D_nat ≤ a ∧ a ≤ ah / D_nat :=
        ⟨(div_le_iff₀' D_posR).mpr ha.1, (le_div_iff₀' D_posR).mpr ha.2⟩
      have hx_mem : (xl : ℝ) / D_nat ≤ x ∧ x ≤ xh / D_nat :=
        ⟨(div_le_iff₀' D_posR).mpr hx.1, (le_div_iff₀' D_posR).mpr hx.2⟩
      have hac_hi : ac ≤ 1 / 2 := le_trans hac_mem.2 ((div_le_iff₀ D_posR).mpr (by
        have : (ah : ℝ) ≤ 10240 := by exact_mod_cast hah10240
        nlinarith only [this, hD_val]))
      have hxc_hi : xc ≤ 2 / 5 := le_trans hxc_mem.2 ((div_le_iff₀ D_posR).mpr (by
        have : (xh : ℝ) ≤ 8192 := by exact_mod_cast hxh8192
        nlinarith only [this, hD_val]))
      have hxc2_hi : ((nRat (xl + xh) (2 * D_nat)).2 : ℝ) ≤ (S_nat : ℝ) * (41 / 100) := by
        have hup : (nup ((xl + xh) * S_nat) (2 * D_nat) : ℝ) * (2 * (D_nat : ℝ)) ≤
            ((xl + xh : ℕ) : ℝ) * (S_nat : ℝ) + 2 * (D_nat : ℝ) := by
          exact_mod_cast nup_mul_le_add ((xl + xh) * S_nat) (2 * D_nat) (by positivity)
        have hxhR : (xh : ℝ) ≤ 8192 := by exact_mod_cast hxh8192
        have hS_val : (S_nat : ℝ) = 35184372088832 := by unfold S_nat; norm_num
        unfold nRat
        push_cast at hup ⊢
        nlinarith only [hup, hxlhR, hxhR, hD_val, hS_val]
      rcases mvt_box hac_mem ha_mem (fun t _ => hasDerivAt_objFa xc t) with ⟨wa, hwa, hFa_eq⟩
      rcases mvt_box hxc_mem hx_mem (fun s _ => hasDerivAt_objFx a s) with ⟨wx, hwx, hFx_eq⟩
      have hwa_box : (al : ℝ) ≤ (D_nat : ℝ) * wa ∧ (D_nat : ℝ) * wa ≤ ah :=
        ⟨(div_le_iff₀' D_posR).mp hwa.1, (le_div_iff₀' D_posR).mp hwa.2⟩
      have hwx_box : (xl : ℝ) ≤ (D_nat : ℝ) * wx ∧ (D_nat : ℝ) * wx ≤ xh :=
        ⟨(div_le_iff₀' D_posR).mp hwx.1, (le_div_iff₀' D_posR).mp hwx.2⟩
      have hxc_box : (xl : ℝ) ≤ (D_nat : ℝ) * xc ∧ (D_nat : ℝ) * xc ≤ xh :=
        ⟨(div_le_iff₀' D_posR).mp hxc_mem.1, (le_div_iff₀' D_posR).mp hxc_mem.2⟩
      have hwa_iv := inNIV_of_box hwa_box
      have hwx_iv := inNIV_of_box hwx_box
      have hxc_x_iv := inNIV_of_box hxc_box
      have hwa_hi : wa ≤ 1 / 2 := le_trans hwa.2 ((div_le_iff₀ D_posR).mpr (by
        have : (ah : ℝ) ≤ 10240 := by exact_mod_cast hah10240
        nlinarith only [this, hD_val]))
      have hwa0 : 0 ≤ wa := by nlinarith only [hal_nn, hwa_box.1, D_posR]
      have hwa1 : wa ^ 2 ≤ 1 := by nlinarith only [hwa0, hwa_hi]
      have hwx_hi : wx ≤ 2 / 5 := le_trans hwx.2 ((div_le_iff₀ D_posR).mpr (by
        have : (xh : ℝ) ≤ 8192 := by exact_mod_cast hxh8192
        nlinarith only [this, hD_val]))
      have ha1 : a ^ 2 ≤ 1 := by nlinarith only [ha0, ha_hi]
      have htr_xc := trig_inNIV hxc_x_iv hxc_hi hx2_hi
      have htr_wx := trig_inNIV hwx_iv hwx_hi hx2_hi
      have hfc := tailFN_inIV hac_iv hxc_iv hac_hi hxc_hi hxc2_hi
      have hga := gaIV_inIV hwa_iv hwa1 htr_xc.1
      have hgx := gxIV_inIV ha_iv ha1 htr_wx.1 htr_wx.2
      have hda := inIV_delta ha (rfl : ac = ((al + ah : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ))
      have hdx := inIV_delta hx (rfl : xc = ((xl + xh : ℕ) : ℝ) / ((2 * D_nat : ℕ) : ℝ))
      have heq : objF a x - objF ac xc = objFa_deriv wa xc * (a - ac) + objFx_deriv a wx * (x - xc) := by
        linarith only [hFa_eq, hFx_eq]
      exact leaf_kind2_ok hfc hga hgx hda hdx heq hk

lemma tree_covers (t : BTree) (al ah xl xh : ℕ) (a x : ℝ)
    (ha : (al : ℝ) ≤ (D_nat : ℝ) * a ∧ (D_nat : ℝ) * a ≤ ah)
    (hx : (xl : ℝ) ≤ (D_nat : ℝ) * x ∧ (D_nat : ℝ) * x ≤ xh)
    (hok : treeCheck t al ah xl xh = true) :
    (332 / 1000 : ℝ) ≤ a ∧ a ≤ 335 / 1000 ∧ (332 / 1000 : ℝ) ≤ x ∧ x ≤ 335 / 1000 ∨ 0 ≤ objF a x := by
  induction t generalizing al ah xl xh with
  | leaf k => exact leaf_sound ha hx hok
  | splitA m l r ihl ihr =>
    simp only [treeCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases hm : (D_nat : ℝ) * a ≤ m
    · exact ihl al m xl xh ⟨ha.1, hm⟩ hx hok.1.2
    · exact ihr m ah xl xh ⟨by linarith only [not_le.mp hm], ha.2⟩ hx hok.2
  | splitX m l r ihl ihr =>
    simp only [treeCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases hm : (D_nat : ℝ) * x ≤ m
    · exact ihl al ah xl m ha ⟨hx.1, hm⟩ hok.1.2
    · exact ihr al ah m xh ha ⟨by linarith only [not_le.mp hm], hx.2⟩ hok.2

end Sphere.Work.M436
