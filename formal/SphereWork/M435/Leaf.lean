import SphereWork.M435.Trig

namespace Sphere.Work.M435

open Sphere.Tasks

lemma pow_tangent_ineq : ∀ (m : ℕ) {t t0 : ℝ}, 0 ≤ t → 0 ≤ t0 →
    t0 ^ m + (m : ℝ) * t0 ^ (m - 1) * (t - t0) ≤ t ^ m
  | 0, _, _, _, _ => by simp
  | 1, _, _, _, _ => by simp
  | m + 2, t, t0, ht, ht0 => by
    have ih := pow_tangent_ineq (m + 1) ht ht0
    have hm1 : 0 ≤ t * (t ^ (m + 1) - (t0 ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * t0 ^ m * (t - t0))) :=
      mul_nonneg ht (sub_nonneg.mpr (by simpa [Nat.add_sub_cancel] using ih))
    have hrem : 0 ≤ ((m + 1 : ℕ) : ℝ) * t0 ^ m * (t - t0) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht0 m)) (sq_nonneg _)
    have hid : t ^ (m + 2) - (t0 ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * t0 ^ (m + 1) * (t - t0)) =
        t * (t ^ (m + 1) - (t0 ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * t0 ^ m * (t - t0))) +
        ((m + 1 : ℕ) : ℝ) * t0 ^ m * (t - t0) ^ 2 := by
      push_cast; rw [pow_succ', pow_succ']; ring
    push_cast at hm1 hrem hid ⊢
    linarith only [hid, hm1, hrem]

def allGe2Nonneg (i : ℕ) : List ℚ → Bool
  | [] => true
  | c :: cs => (decide (i < 2) || decide (0 ≤ c)) && allGe2Nonneg (i + 1) cs

lemma evalPowR_tangent : ∀ (i : ℕ) (cs : List ℚ) {t t0 : ℝ},
    allGe2Nonneg i cs = true → 0 ≤ t → 0 ≤ t0 →
    evalPowR i cs t0 + evalPowDerivR i cs t0 * (t - t0) ≤ evalPowR i cs t
  | _, [], _, _, _, _, _ => by simp [evalPowR, evalPowDerivR]
  | i, c :: cs, t, t0, hok, ht, ht0 => by
    simp only [allGe2Nonneg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    have ih := evalPowR_tangent (i + 1) cs hok.2 ht ht0
    simp only [evalPowR, evalPowDerivR]
    have hhead : (c : ℝ) * t0 ^ i + (c : ℝ) * (i : ℝ) * t0 ^ (i - 1) * (t - t0) ≤ (c : ℝ) * t ^ i := by
      rcases hok.1 with hi | hc
      · have h01 : i = 0 ∨ i = 1 := by omega
        rcases h01 with rfl | rfl <;> [simp; (simp; ring_nf; exact le_rfl)]
      · have hcR : (0 : ℝ) ≤ c := by exact_mod_cast hc
        have hpt := pow_tangent_ineq i ht ht0
        nlinarith only [hcR, hpt]
    linarith only [hhead, ih]

lemma evalPowDerivR_nonneg : ∀ (i : ℕ) (cs : List ℚ) {t0 : ℝ},
    (∀ c ∈ cs, (0 : ℚ) ≤ c) → 0 ≤ t0 →
    0 ≤ evalPowDerivR i cs t0
  | _, [], _, _, _ => by simp [evalPowDerivR]
  | i, c :: cs, t0, h, ht0 => by
    have hc : (0 : ℚ) ≤ c := h c List.mem_cons_self
    have hrest : ∀ x ∈ cs, (0 : ℚ) ≤ x := fun x hx => h x (List.mem_cons_of_mem c hx)
    simp only [evalPowDerivR]
    have ih := evalPowDerivR_nonneg (i + 1) cs hrest ht0
    have hcR : (0 : ℝ) ≤ c := by exact_mod_cast hc
    positivity

lemma sqrt_concave_step {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.sqrt a + t * Real.sqrt b ≤ Real.sqrt ((1 - t) * a + t * b) := by
  apply Real.le_sqrt_of_sq_le
  have h1 : 0 ≤ t * (1 - t) * (Real.sqrt a - Real.sqrt b) ^ 2 :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
  have hid : ((1 - t) * Real.sqrt a + t * Real.sqrt b) ^ 2 + t * (1 - t) * (Real.sqrt a - Real.sqrt b) ^ 2 =
      (1 - t) * (Real.sqrt a) ^ 2 + t * (Real.sqrt b) ^ 2 := by ring
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at hid
  linarith only [hid, h1]

lemma am_gm_sqrt_bound {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Real.sqrt (q * r) ≤ ((p : ℝ) / (2 * d)) * q + ((d : ℝ) / (2 * p)) * r := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : 2 * (p : ℝ) * d * Real.sqrt (q * r) ≤ (p : ℝ) ^ 2 * q + (d : ℝ) ^ 2 * r := by
    rw [Real.sqrt_mul hq]
    nlinarith only [sq_nonneg ((p : ℝ) * Real.sqrt q - d * Real.sqrt r),
      Real.mul_self_sqrt hq, Real.mul_self_sqrt hr]
  rw [show ((p : ℝ) / (2 * d)) * q + ((d : ℝ) / (2 * p)) * r =
      ((p : ℝ) ^ 2 * q + (d : ℝ) ^ 2 * r) / (2 * p * d) by field_simp [hpR.ne', hdR.ne']]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hsq])

def evalRemIV (A_iv B_iv : IV) (h_iv : List IV) (t_iv : IV) : IV :=
  let u_iv := ivDivPosInt (ivScale (ivAdd (S_val, S_val) t_iv) 3) 4
  let duA := ivSub u_iv A_iv
  let duB := ivSub u_iv B_iv
  ivMul (ivMul (ivSq duA) (ivSq duB)) (evalAscIV h_iv u_iv)

lemma evalRemIV_inIV {A_iv B_iv : IV} {h_iv : List IV} {A B : ℝ} {h_cs : List ℝ}
    {R : ℝ → ℝ} {t_iv : IV} {t : ℝ}
    (hR : ∀ u : ℝ, R u = (3 / 4 * (1 + u) - A) ^ 2 * (3 / 4 * (1 + u) - B) ^ 2 * evalAscR h_cs (3 / 4 * (1 + u)))
    (hA : InIV A_iv A) (hB : InIV B_iv B) (hh : List.Forall₂ InIV h_iv h_cs) (ht : InIV t_iv t) :
    InIV (evalRemIV A_iv B_iv h_iv t_iv) (R t) := by
  have h1 : InIV (S_val, S_val) (1 : ℝ) := ⟨by rw [S_val_eq, mul_one], by rw [S_val_eq, mul_one]⟩
  have hu : InIV (ivDivPosInt (ivScale (ivAdd (S_val, S_val) t_iv) 3) 4) (3 / 4 * (1 + t)) := by
    refine inIV_eq (inIV_ivDivPosInt (by decide : (0 : ℤ) < 4) (inIV_ivScale 3 (inIV_ivAdd h1 ht))) ?_
    push_cast; ring
  have hsqA := inIV_ivSq (inIV_ivSub hu hA)
  have hsqB := inIV_ivSq (inIV_ivSub hu hB)
  have hval := evalAscIV_inIV h_iv h_cs hh hu
  exact inIV_eq (inIV_ivMul (inIV_ivMul hsqA hsqB) hval) (hR t).symm

def clampOne (a : IV) : IV := (max (-S_val) a.1, min S_val a.2)

lemma inIV_clampOne {a : IV} {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (ha : InIV a x) :
    InIV (clampOne a) x := by
  unfold InIV clampOne
  push_cast
  constructor
  · exact max_le (by rw [S_val_eq]; nlinarith only [hx1, S_posR]) ha.1
  · exact le_min (by rw [S_val_eq]; nlinarith only [hx2, S_posR]) ha.2

lemma inIV_max {a b : IV} {x y : ℝ} (ha : InIV a x) (hb : InIV b y) :
    InIV (max a.1 b.1, max a.2 b.2) (max x y) := by
  unfold InIV; push_cast
  rw [show (S_nat : ℝ) * max x y = max (S_nat * x) (S_nat * y) from (mul_max_of_nonneg x y S_posR.le)]
  exact ⟨max_le_max ha.1 hb.1, max_le_max ha.2 hb.2⟩

lemma gap_abs_le_one {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.sqrt ((1 - q) * (1 - r)) + Real.sqrt (q * r) ≤ 1 := by
  have omq : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have omr : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have h1 : 2 * Real.sqrt ((1 - q) * (1 - r)) ≤ (1 - q) + (1 - r) := by
    rw [Real.sqrt_mul omq]
    nlinarith [sq_nonneg (Real.sqrt (1 - q) - Real.sqrt (1 - r)),
      Real.mul_self_sqrt omq, Real.mul_self_sqrt omr]
  have h2 : 2 * Real.sqrt (q * r) ≤ q + r := by
    rw [Real.sqrt_mul hq0]
    nlinarith [sq_nonneg (Real.sqrt q - Real.sqrt r),
      Real.mul_self_sqrt hq0, Real.mul_self_sqrt hr0]
  linarith only [h1, h2]

def leafQIV (lo hi : ℕ) : NIV := (ndn (lo * S_nat) D_nat, nup (hi * S_nat) D_nat)
def ptQIV (z : ℕ) : IV := toIV (leafQIV z z)
def leafOne : NIV := nRat 1 1
def thirdIV : IV := ivRat 1 3
def bThIV : IV := ivRat 13 50

lemma evalPowR_zero_eq_evalAscR (cs : List ℚ) (t : ℝ) :
    evalPowR 0 cs t = evalAscR (cs.map fun q : ℚ => (q : ℝ)) t := by
  simpa only [pow_zero, one_mul] using evalPowR_eq_evalAscR 0 cs t

lemma ptQIV_inIV (z : ℕ) : InIV (ptQIV z) ((z : ℝ) / D_nat) :=
  toIV_inIV (inNIV_box (le_of_eq (mul_div_cancel₀ (z : ℝ) D_posR.ne').symm)
                       (le_of_eq (mul_div_cancel₀ (z : ℝ) D_posR.ne')))

lemma leafOne_inNIV : InNIV leafOne (1 : ℝ) := by
  simpa [leafOne] using inNIV_nRat 1 1 Nat.one_pos

def bTanLo (B_iv_cs dB_iv_cs : List IV) (t_iv : IV) (t0 : ℕ) : ℤ :=
  let t0_iv := ptQIV t0
  let v_iv := evalAscIV B_iv_cs t0_iv
  let s_iv := evalAscIV dB_iv_cs t0_iv
  (ivAdd v_iv (ivMul s_iv (ivSub t_iv t0_iv))).1

lemma bTanLo_le {B_cs dB_cs : List ℚ} {B_iv_cs dB_iv_cs : List IV}
    (hB_cs : List.Forall₂ InIV B_iv_cs (B_cs.map fun q : ℚ => (q : ℝ)))
    (hdB_cs : List.Forall₂ InIV dB_iv_cs (dB_cs.map fun q : ℚ => (q : ℝ)))
    (hge2 : allGe2Nonneg 0 B_cs = true)
    (hdB_rel : ∀ t : ℝ, evalPowDerivR 0 B_cs t = evalAscR (dB_cs.map fun q : ℚ => (q : ℝ)) t)
    {t_iv : IV} {t : ℝ} (ht0 : 0 ≤ t) (ht : InIV t_iv t) (t0 : ℕ) :
    (bTanLo B_iv_cs dB_iv_cs t_iv t0 : ℝ) ≤ S_nat * evalPowR 0 B_cs t := by
  set t0R : ℝ := (t0 : ℝ) / D_nat
  have ht0R : 0 ≤ t0R := div_nonneg (Nat.cast_nonneg t0) D_posR.le
  have ht_tan := evalPowR_tangent 0 B_cs hge2 ht0 ht0R
  have hpt : InIV (ptQIV t0) t0R := ptQIV_inIV t0
  have hv := evalAscIV_inIV B_iv_cs _ hB_cs hpt
  have hs := evalAscIV_inIV dB_iv_cs _ hdB_cs hpt
  have htot := inIV_ivAdd hv (inIV_ivMul hs (inIV_ivSub ht hpt))
  rw [← evalPowR_zero_eq_evalAscR B_cs t0R, ← hdB_rel t0R] at htot
  exact htot.1.trans (mul_le_mul_of_nonneg_left ht_tan S_posR.le)

def checkPass0 (A_iv B_iv : IV) (h_iv B_iv_cs dB_iv_cs : List IV) (s_iv : IV) (thr : ℤ)
    (t0q t0r ql qh rl rh xl xh : ℕ) : Bool :=
  let q_iv := leafQIV ql qh
  let r_iv := leafQIV rl rh
  let omq := nSubClamped leafOne q_iv
  let omr := nSubClamped leafOne r_iv
  let gb := ivMul (toIV (nRoot (nMul omq omr))) (cosBox xl xh)
  let sqr := toIV (nRoot (nMul q_iv r_iv))
  let g := clampOne (ivSub gb sqr)
  let mg : IV := (max bThIV.1 g.1, max bThIV.2 g.2)
  let Bq_lo := max (max 0 (evalAscIV B_iv_cs (toIV q_iv)).1) (bTanLo B_iv_cs dB_iv_cs (toIV q_iv) t0q)
  let Br_lo := max (max 0 (evalAscIV B_iv_cs (toIV r_iv)).1) (bTanLo B_iv_cs dB_iv_cs (toIV r_iv) t0r)
  let Rg := evalRemIV A_iv B_iv h_iv mg
  let lin := ivMul s_iv (ivSub (toIV (leafQIV xl xh)) thirdIV)
  decide (thr < (Bq_lo + Br_lo) / 2 + max 0 Rg.1 + lin.1)

lemma checkPass0_sound {A_iv B_iv : IV} {h_iv B_iv_cs dB_iv_cs : List IV} {s_iv : IV} {thr : ℤ}
    {A B s lhs : ℝ} {h_cs : List ℝ} {B_cs dB_cs : List ℚ} {R : ℝ → ℝ}
    (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ R t)
    (hR_eq : ∀ u : ℝ, R u = (3 / 4 * (1 + u) - A) ^ 2 * (3 / 4 * (1 + u) - B) ^ 2 * evalAscR h_cs (3 / 4 * (1 + u)))
    (hB_eq : ∀ t : ℝ, 0 ≤ t → R (Real.sqrt t) + R (-Real.sqrt t) = evalPowR 0 B_cs t)
    (hge2 : allGe2Nonneg 0 B_cs = true)
    (hdB_rel : ∀ t : ℝ, evalPowDerivR 0 B_cs t = evalAscR (dB_cs.map fun q : ℚ => (q : ℝ)) t)
    (hA : InIV A_iv A) (hB : InIV B_iv B) (hh : List.Forall₂ InIV h_iv h_cs)
    (hB_cs : List.Forall₂ InIV B_iv_cs (B_cs.map fun q : ℚ => (q : ℝ)))
    (hdB_cs : List.Forall₂ InIV dB_iv_cs (dB_cs.map fun q : ℚ => (q : ℝ)))
    (hs : InIV s_iv s) (hlhs : lhs ≤ (thr : ℝ) / S_nat)
    {t0q t0r ql qh rl rh xl xh : ℕ} {q r x : ℝ}
    (hq : (ql : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ qh)
    (hr : (rl : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ rh)
    (hx : (xl : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ xh)
    (hqh : qh ≤ D_nat) (hrh : rh ≤ D_nat) (hxh : xh ≤ D_nat)
    (hok : checkPass0 A_iv B_iv h_iv B_iv_cs dB_iv_cs s_iv thr t0q t0r ql qh rl rh xl xh = true) :
    lhs < (R (Real.sqrt q) + R (-Real.sqrt q) + (R (Real.sqrt r) + R (-Real.sqrt r))) / 2 +
      R (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + s * (x - 1 / 3) := by
  have hq0 : 0 ≤ q := by nlinarith only [hq.1, (Nat.cast_nonneg ql : (0 : ℝ) ≤ ql), D_posR]
  have hr0 : 0 ≤ r := by nlinarith only [hr.1, (Nat.cast_nonneg rl : (0 : ℝ) ≤ rl), D_posR]
  have hq1 : q ≤ 1 := by
    have : (qh : ℝ) ≤ D_nat := by exact_mod_cast hqh
    nlinarith only [hq.2, this, D_posR]
  have hr1 : r ≤ 1 := by
    have : (rh : ℝ) ≤ D_nat := by exact_mod_cast hrh
    nlinarith only [hr.2, this, D_posR]
  have hq_iv := inNIV_box hq.1 hq.2
  have hr_iv := inNIV_box hr.1 hr.2
  have hx_iv := inNIV_box hx.1 hx.2
  have homq := inNIV_nSub hq1 leafOne_inNIV hq_iv
  have homr := inNIV_nSub hr1 leafOne_inNIV hr_iv
  have hgb := inIV_ivMul (toIV_inIV (inNIV_nRoot (mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hr1)) (inNIV_nMul homq homr)))
    (cosBox_inIV hx hxh)
  have hsqr := toIV_inIV (inNIV_nRoot (mul_nonneg hq0 hr0) (inNIV_nMul hq_iv hr_iv))
  have hgap_bd := gap_abs_le_one hq0 hq1 hr0 hr1
  have hcos_bd := Real.abs_cos_le_one (Real.pi * x)
  have hgap_abs : |gapBase q r x| ≤ Real.sqrt ((1 - q) * (1 - r)) := by
    unfold gapBase; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hcos_bd
  have hg1 : -1 ≤ gapBase q r x - Real.sqrt (q * r) := by linarith [neg_abs_le (gapBase q r x), hgap_abs, hgap_bd]
  have hg2 : gapBase q r x - Real.sqrt (q * r) ≤ 1 := by linarith [le_abs_self (gapBase q r x), hgap_abs, hgap_bd, Real.sqrt_nonneg (q * r)]
  set g_iv := clampOne (ivSub (ivMul (toIV (nRoot (nMul (nSubClamped leafOne (leafQIV ql qh)) (nSubClamped leafOne (leafQIV rl rh))))) (cosBox xl xh)) (toIV (nRoot (nMul (leafQIV ql qh) (leafQIV rl rh)))))
  set mg_iv : IV := (max bThIV.1 g_iv.1, max bThIV.2 g_iv.2)
  have hg_iv : InIV g_iv (gapBase q r x - Real.sqrt (q * r)) :=
    inIV_clampOne hg1 hg2 (inIV_ivSub hgb hsqr)
  have hmg : InIV mg_iv (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) :=
    inIV_max (inIV_ivRat (p := 13) (q := 50) (by decide : 0 < 50)) hg_iv
  set Rg_iv := evalRemIV A_iv B_iv h_iv mg_iv
  have hRg : InIV Rg_iv (R (max (13 / 50) (gapBase q r x - Real.sqrt (q * r)))) :=
    evalRemIV_inIV hR_eq hA hB hh hmg
  have hlin := inIV_ivMul hs (inIV_ivSub (toIV_inIV hx_iv) (inIV_ivRat (p := 1) (q := 3) (by decide : 0 < 3)))
  have hBq_ev := evalAscIV_inIV B_iv_cs _ hB_cs (toIV_inIV hq_iv)
  have hBr_ev := evalAscIV_inIV B_iv_cs _ hB_cs (toIV_inIV hr_iv)
  rw [← evalPowR_zero_eq_evalAscR B_cs q, ← hB_eq q hq0] at hBq_ev
  rw [← evalPowR_zero_eq_evalAscR B_cs r, ← hB_eq r hr0] at hBr_ev
  have hBq_tan := bTanLo_le hB_cs hdB_cs hge2 hdB_rel hq0 (toIV_inIV hq_iv) t0q
  have hBr_tan := bTanLo_le hB_cs hdB_cs hge2 hdB_rel hr0 (toIV_inIV hr_iv) t0r
  rw [← hB_eq q hq0] at hBq_tan
  rw [← hB_eq r hr0] at hBr_tan
  have hBq_nn : 0 ≤ R (Real.sqrt q) + R (-Real.sqrt q) :=
    add_nonneg (hR_nn _ (by linarith [Real.sqrt_nonneg q])) (hR_nn _ (by
      have : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq1; linarith))
  have hBr_nn : 0 ≤ R (Real.sqrt r) + R (-Real.sqrt r) :=
    add_nonneg (hR_nn _ (by linarith [Real.sqrt_nonneg r])) (hR_nn _ (by
      have : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr hr1; linarith))
  have hRg_nn : 0 ≤ R (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) :=
    hR_nn _ (le_trans (by norm_num) (le_max_left _ _))
  unfold checkPass0 at hok
  dsimp only at hok
  rw [decide_eq_true_eq] at hok
  set Bq_lo := max (max 0 (evalAscIV B_iv_cs (toIV (leafQIV ql qh))).1) (bTanLo B_iv_cs dB_iv_cs (toIV (leafQIV ql qh)) t0q)
  set Br_lo := max (max 0 (evalAscIV B_iv_cs (toIV (leafQIV rl rh))).1) (bTanLo B_iv_cs dB_iv_cs (toIV (leafQIV rl rh)) t0r)
  have hBq_lo : (Bq_lo : ℝ) ≤ S_nat * (R (Real.sqrt q) + R (-Real.sqrt q)) := by
    push_cast [Bq_lo]
    exact max_le (max_le (mul_nonneg S_posR.le hBq_nn) hBq_ev.1) hBq_tan
  have hBr_lo : (Br_lo : ℝ) ≤ S_nat * (R (Real.sqrt r) + R (-Real.sqrt r)) := by
    push_cast [Br_lo]
    exact max_le (max_le (mul_nonneg S_posR.le hBr_nn) hBr_ev.1) hBr_tan
  have hsum_half : (((Bq_lo + Br_lo) / 2 : ℤ) : ℝ) ≤ S_nat * ((R (Real.sqrt q) + R (-Real.sqrt q) + (R (Real.sqrt r) + R (-Real.sqrt r))) / 2) := by
    have hdiv : (((Bq_lo + Br_lo) / 2 : ℤ) : ℝ) * 2 ≤ ((Bq_lo + Br_lo : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_le (Bq_lo + Br_lo) (by decide : (2 : ℤ) ≠ 0)
    push_cast at hdiv
    linarith only [hdiv, hBq_lo, hBr_lo]
  have hRg_lo : ((max (0 : ℤ) Rg_iv.1 : ℤ) : ℝ) ≤ S_nat * R (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) := by
    rw [Int.cast_max, Int.cast_zero]
    exact max_le (mul_nonneg S_posR.le hRg_nn) hRg.1
  have hlin_lo : ((ivMul s_iv (ivSub (toIV (leafQIV xl xh)) thirdIV)).1 : ℝ) ≤ S_nat * (s * (x - 1 / 3)) := by
    have heq1 : leafQIV xl xh = (ndn (xl * S_nat) D_nat, nup (xh * S_nat) D_nat) := rfl
    have heq2 : thirdIV = ivRat 1 3 := rfl
    have heq3 : ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3 := by norm_num
    rw [heq1, heq2]
    rw [← heq3]
    exact hlin.1
  have hthrR : (thr : ℝ) < S_nat * ((R (Real.sqrt q) + R (-Real.sqrt q) + (R (Real.sqrt r) + R (-Real.sqrt r))) / 2 +
      R (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + s * (x - 1 / 3)) := by
    have hsum3 : (((Bq_lo + Br_lo) / 2 : ℤ) : ℝ) + ((max (0 : ℤ) Rg_iv.1 : ℤ) : ℝ) +
        ((ivMul s_iv (ivSub (toIV (leafQIV xl xh)) thirdIV)).1 : ℝ) ≤
        S_nat * ((R (Real.sqrt q) + R (-Real.sqrt q) + (R (Real.sqrt r) + R (-Real.sqrt r))) / 2 +
          R (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + s * (x - 1 / 3)) := by
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add hsum_half hRg_lo) hlin_lo
    have h1 : (thr : ℝ) < (((Bq_lo + Br_lo) / 2 : ℤ) : ℝ) + ((max (0 : ℤ) Rg_iv.1 : ℤ) : ℝ) +
        ((ivMul s_iv (ivSub (toIV (leafQIV xl xh)) thirdIV)).1 : ℝ) := by
      have h1z : thr < (Bq_lo + Br_lo) / 2 + max (0 : ℤ) Rg_iv.1 +
          (ivMul s_iv (ivSub (toIV (leafQIV xl xh)) thirdIV)).1 := hok
      have h1R : (thr : ℝ) < (((Bq_lo + Br_lo) / 2 + max (0 : ℤ) Rg_iv.1 +
          (ivMul s_iv (ivSub (toIV (leafQIV xl xh)) thirdIV)).1 : ℤ) : ℝ) := by exact_mod_cast h1z
      simpa only [Int.cast_add] using h1R
    exact h1.trans_le hsum3
  exact hlhs.trans_lt ((div_lt_iff₀ S_posR).mpr (by linarith only [hthrR]))

def cornerVal (C0_iv Cq_iv Cr_iv rp_iv s_iv : IV) (qc rc xc : ℕ) : ℤ :=
  let q_pt := ptQIV qc
  let r_pt := ptQIV rc
  let x_pt := ptQIV xc
  let omq := nSubClamped leafOne (leafQIV qc qc)
  let omr := nSubClamped leafOne (leafQIV rc rc)
  let sq1m := toIV (nRoot (nMul omq omr))
  let cx := toIV (cosPtIV xc)
  (ivAdd C0_iv (ivAdd (ivMul Cq_iv q_pt) (ivAdd (ivMul Cr_iv r_pt)
    (ivAdd (ivMul rp_iv (ivMul cx sq1m)) (ivMul s_iv x_pt))))).1

def checkPass1 (B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs : List IV) (s_iv : IV) (thr : ℤ)
    (q0 r0 u0 p ql qh rl rh xl xh : ℕ) : Bool :=
  if !(0 < q0 && 0 < r0 && 0 < p && qh ≤ D_nat && rh ≤ D_nat && xh ≤ D_nat / 2) then false
  else
    let q0_iv := ptQIV q0
    let r0_iv := ptQIV r0
    let u0_iv := toIV (ndn (u0 * S_nat) U0_den, nup (u0 * S_nat) U0_den)
    let g0_iv := ivAdd bThIV u0_iv
    let bq_iv := ivDivPosInt (evalAscIV dB_iv_cs q0_iv) 2
    let br_iv := ivDivPosInt (evalAscIV dB_iv_cs r0_iv) 2
    let Bq0_iv := ivDivPosInt (evalAscIV B_iv_cs q0_iv) 2
    let Br0_iv := ivDivPosInt (evalAscIV B_iv_cs r0_iv) 2
    let Rg0_iv := evalAscIV Rb_iv_cs u0_iv
    let rp_raw := evalAscIV dRb_iv_cs u0_iv
    let rp_iv : IV := (max 0 rp_raw.1, max 0 rp_raw.2)
    let aq_iv := ivRat p (2 * AM_den)
    let ar_iv := ivRat AM_den (2 * p)
    let C0_iv := ivSub (ivAdd (ivSub Bq0_iv (ivMul bq_iv q0_iv))
                    (ivAdd (ivSub Br0_iv (ivMul br_iv r0_iv))
                           (ivSub Rg0_iv (ivMul rp_iv g0_iv))))
                    (ivMul s_iv thirdIV)
    let Cq_iv := ivSub bq_iv (ivMul rp_iv aq_iv)
    let Cr_iv := ivSub br_iv (ivMul rp_iv ar_iv)
    let m1 := min (cornerVal C0_iv Cq_iv Cr_iv rp_iv s_iv ql rl xl) (cornerVal C0_iv Cq_iv Cr_iv rp_iv s_iv ql rl xh)
    let m2 := min (cornerVal C0_iv Cq_iv Cr_iv rp_iv s_iv ql rh xl) (cornerVal C0_iv Cq_iv Cr_iv rp_iv s_iv ql rh xh)
    let m3 := min (cornerVal C0_iv Cq_iv Cr_iv rp_iv s_iv qh rl xl) (cornerVal C0_iv Cq_iv Cr_iv rp_iv s_iv qh rl xh)
    let m4 := min (cornerVal C0_iv Cq_iv Cr_iv rp_iv s_iv qh rh xl) (cornerVal C0_iv Cq_iv Cr_iv rp_iv s_iv qh rh xh)
    decide (thr < min (min m1 m2) (min m3 m4))

noncomputable def evalCornerR (C0 Cq Cr rp s q r x : ℝ) : ℝ :=
  C0 + Cq * q + Cr * r + rp * (Real.cos (Real.pi * x) * Real.sqrt ((1 - q) * (1 - r))) + s * x

lemma cornerVal_sound {C0_iv Cq_iv Cr_iv rp_iv s_iv : IV}
    {C0 Cq Cr rp s : ℝ} {qc rc xc : ℕ}
    (hC0 : InIV C0_iv C0) (hCq : InIV Cq_iv Cq) (hCr : InIV Cr_iv Cr)
    (hrp : InIV rp_iv rp) (hs : InIV s_iv s)
    (hqc : qc ≤ D_nat) (hrc : rc ≤ D_nat) (hxc : xc ≤ D_nat / 2) :
    (cornerVal C0_iv Cq_iv Cr_iv rp_iv s_iv qc rc xc : ℝ) ≤
      S_nat * evalCornerR C0 Cq Cr rp s ((qc : ℝ) / D_nat) ((rc : ℝ) / D_nat) ((xc : ℝ) / D_nat) := by
  have hq_pt := ptQIV_inIV qc
  have hr_pt := ptQIV_inIV rc
  have hx_pt := ptQIV_inIV xc
  have hqc1 : (qc : ℝ) / D_nat ≤ 1 := (div_le_one D_posR).mpr (by exact_mod_cast hqc)
  have hrc1 : (rc : ℝ) / D_nat ≤ 1 := (div_le_one D_posR).mpr (by exact_mod_cast hrc)
  have hq_niv : InNIV (leafQIV qc qc) ((qc : ℝ) / D_nat) :=
    inNIV_box (by rw [mul_div_cancel₀ _ D_posR.ne']) (by rw [mul_div_cancel₀ _ D_posR.ne'])
  have hr_niv : InNIV (leafQIV rc rc) ((rc : ℝ) / D_nat) :=
    inNIV_box (by rw [mul_div_cancel₀ _ D_posR.ne']) (by rw [mul_div_cancel₀ _ D_posR.ne'])
  have homq := inNIV_nSub hqc1 leafOne_inNIV hq_niv
  have homr := inNIV_nSub hrc1 leafOne_inNIV hr_niv
  have hsq := toIV_inIV (inNIV_nRoot (mul_nonneg (sub_nonneg.mpr hqc1) (sub_nonneg.mpr hrc1)) (inNIV_nMul homq homr))
  have hcx := toIV_inIV (inNIV_cosPtIV hxc)
  have htot := inIV_ivAdd hC0 (inIV_ivAdd (inIV_ivMul hCq hq_pt) (inIV_ivAdd (inIV_ivMul hCr hr_pt)
    (inIV_ivAdd (inIV_ivMul hrp (inIV_ivMul hcx hsq)) (inIV_ivMul hs hx_pt))))
  simpa only [cornerVal, evalCornerR, add_assoc] using htot.1

private lemma exists_convex_combo {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) * a + t * b := by
  by_cases hlt : a < b
  · refine ⟨(x - a) / (b - a), div_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hlt).le,
      (div_le_one (sub_pos.mpr hlt)).mpr (by linarith), ?_⟩
    field_simp [(sub_pos.mpr hlt).ne']
    ring
  · have heq : a = b := le_antisymm (ha.trans hb) (not_lt.mp hlt)
    refine ⟨0, le_rfl, zero_le_one, ?_⟩
    linarith only [ha, hb, heq]

lemma L_box_min_corner {C0 Cq Cr rp s ql qh rl rh xl xh q r x : ℝ}
    (hrp : 0 ≤ rp)
    (hq : ql ≤ q ∧ q ≤ qh) (hq0 : 0 ≤ ql) (hq1 : qh ≤ 1)
    (hr : rl ≤ r ∧ r ≤ rh) (hr0 : 0 ≤ rl) (hr1 : rh ≤ 1)
    (hx : xl ≤ x ∧ x ≤ xh) (hx0 : 0 ≤ xl) (hx1 : xh ≤ 1 / 2) :
    min (min (min (evalCornerR C0 Cq Cr rp s ql rl xl) (evalCornerR C0 Cq Cr rp s ql rl xh))
             (min (evalCornerR C0 Cq Cr rp s ql rh xl) (evalCornerR C0 Cq Cr rp s ql rh xh)))
        (min (min (evalCornerR C0 Cq Cr rp s qh rl xl) (evalCornerR C0 Cq Cr rp s qh rl xh))
             (min (evalCornerR C0 Cq Cr rp s qh rh xl) (evalCornerR C0 Cq Cr rp s qh rh xh))) ≤
      evalCornerR C0 Cq Cr rp s q r x := by
  have hx_step : ∀ (qc rc : ℝ), qc ≤ 1 → rc ≤ 1 →
      min (evalCornerR C0 Cq Cr rp s qc rc xl) (evalCornerR C0 Cq Cr rp s qc rc xh) ≤
        evalCornerR C0 Cq Cr rp s qc rc x := by
    intro qc rc hqc hrc
    obtain ⟨tx, htx0, htx1, hxeq⟩ := exists_convex_combo hx.1 hx.2
    have hcos := cos_concave_step hx0 ((hx.1.trans hx.2).trans hx1) (hx0.trans (hx.1.trans hx.2)) hx1 htx0 htx1
    rw [← hxeq] at hcos
    have hsq0 : 0 ≤ Real.sqrt ((1 - qc) * (1 - rc)) := Real.sqrt_nonneg _
    have hlin : (1 - tx) * evalCornerR C0 Cq Cr rp s qc rc xl + tx * evalCornerR C0 Cq Cr rp s qc rc xh ≤
        evalCornerR C0 Cq Cr rp s qc rc x := by
      unfold evalCornerR
      have h1 : (1 - tx) * (C0 + Cq * qc + Cr * rc + rp * (Real.cos (Real.pi * xl) * Real.sqrt ((1 - qc) * (1 - rc))) + s * xl) +
          tx * (C0 + Cq * qc + Cr * rc + rp * (Real.cos (Real.pi * xh) * Real.sqrt ((1 - qc) * (1 - rc))) + s * xh) =
          C0 + Cq * qc + Cr * rc + rp * (((1 - tx) * Real.cos (Real.pi * xl) + tx * Real.cos (Real.pi * xh)) *
            Real.sqrt ((1 - qc) * (1 - rc))) + s * ((1 - tx) * xl + tx * xh) := by ring
      rw [h1, ← hxeq]
      have hterm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcos hsq0) hrp
      linarith only [hterm]
    rcases le_total (evalCornerR C0 Cq Cr rp s qc rc xl) (evalCornerR C0 Cq Cr rp s qc rc xh) with hle | hle
    · rw [min_eq_left hle]
      have : (1 - tx) * evalCornerR C0 Cq Cr rp s qc rc xl + tx * evalCornerR C0 Cq Cr rp s qc rc xl ≤
          (1 - tx) * evalCornerR C0 Cq Cr rp s qc rc xl + tx * evalCornerR C0 Cq Cr rp s qc rc xh := by
        nlinarith only [hle, htx0]
      linarith only [this, hlin]
    · rw [min_eq_right hle]
      have : (1 - tx) * evalCornerR C0 Cq Cr rp s qc rc xh + tx * evalCornerR C0 Cq Cr rp s qc rc xh ≤
          (1 - tx) * evalCornerR C0 Cq Cr rp s qc rc xl + tx * evalCornerR C0 Cq Cr rp s qc rc xh := by
        nlinarith only [hle, sub_nonneg.mpr htx1]
      linarith only [this, hlin]
  have hr_step : ∀ (qc xc : ℝ), qc ≤ 1 → 0 ≤ xc → xc ≤ 1 / 2 →
      min (evalCornerR C0 Cq Cr rp s qc rl xc) (evalCornerR C0 Cq Cr rp s qc rh xc) ≤
        evalCornerR C0 Cq Cr rp s qc r xc := by
    intro qc xc hqc hxc0 hxc1
    obtain ⟨tr, htr0, htr1, hreq⟩ := exists_convex_combo hr.1 hr.2
    have hcos_nn : 0 ≤ Real.cos (Real.pi * xc) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have homq : 0 ≤ 1 - qc := sub_nonneg.mpr hqc
    have homrl : 0 ≤ 1 - rl := sub_nonneg.mpr (hr.1.trans (hr.2.trans hr1))
    have homrh : 0 ≤ 1 - rh := sub_nonneg.mpr hr1
    have hsq := sqrt_concave_step homrl homrh htr0 htr1
    have hcomb : (1 - tr) * (1 - rl) + tr * (1 - rh) = 1 - r := by rw [hreq]; ring
    rw [hcomb] at hsq
    have hprod : (1 - tr) * Real.sqrt ((1 - qc) * (1 - rl)) + tr * Real.sqrt ((1 - qc) * (1 - rh)) ≤
        Real.sqrt ((1 - qc) * (1 - r)) := by
      rw [Real.sqrt_mul homq, Real.sqrt_mul homq, Real.sqrt_mul homq]
      have : (1 - tr) * (Real.sqrt (1 - qc) * Real.sqrt (1 - rl)) + tr * (Real.sqrt (1 - qc) * Real.sqrt (1 - rh)) =
          Real.sqrt (1 - qc) * ((1 - tr) * Real.sqrt (1 - rl) + tr * Real.sqrt (1 - rh)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    have hlin2 : (1 - tr) * evalCornerR C0 Cq Cr rp s qc rl xc + tr * evalCornerR C0 Cq Cr rp s qc rh xc ≤
        evalCornerR C0 Cq Cr rp s qc r xc := by
      unfold evalCornerR
      have h1 : (1 - tr) * (C0 + Cq * qc + Cr * rl + rp * (Real.cos (Real.pi * xc) * Real.sqrt ((1 - qc) * (1 - rl))) + s * xc) +
          tr * (C0 + Cq * qc + Cr * rh + rp * (Real.cos (Real.pi * xc) * Real.sqrt ((1 - qc) * (1 - rh))) + s * xc) =
          C0 + Cq * qc + Cr * ((1 - tr) * rl + tr * rh) +
            rp * (Real.cos (Real.pi * xc) * ((1 - tr) * Real.sqrt ((1 - qc) * (1 - rl)) + tr * Real.sqrt ((1 - qc) * (1 - rh)))) + s * xc := by ring
      rw [h1, ← hreq]
      have hterm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hcos_nn) hrp
      linarith only [hterm]
    rcases le_total (evalCornerR C0 Cq Cr rp s qc rl xc) (evalCornerR C0 Cq Cr rp s qc rh xc) with hle | hle
    · rw [min_eq_left hle]; nlinarith only [hle, htr0, hlin2]
    · rw [min_eq_right hle]; nlinarith only [hle, sub_nonneg.mpr htr1, hlin2]
  have hq_step : ∀ (rc xc : ℝ), rc ≤ 1 → 0 ≤ xc → xc ≤ 1 / 2 →
      min (evalCornerR C0 Cq Cr rp s ql rc xc) (evalCornerR C0 Cq Cr rp s qh rc xc) ≤
        evalCornerR C0 Cq Cr rp s q rc xc := by
    intro rc xc hrc hxc0 hxc1
    obtain ⟨tq, htq0, htq1, hqeq⟩ := exists_convex_combo hq.1 hq.2
    have hcos_nn : 0 ≤ Real.cos (Real.pi * xc) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have homrc : 0 ≤ 1 - rc := sub_nonneg.mpr hrc
    have homql : 0 ≤ 1 - ql := sub_nonneg.mpr (hq.1.trans (hq.2.trans hq1))
    have homqh : 0 ≤ 1 - qh := sub_nonneg.mpr hq1
    have hsq := sqrt_concave_step homql homqh htq0 htq1
    have hcomb : (1 - tq) * (1 - ql) + tq * (1 - qh) = 1 - q := by rw [hqeq]; ring
    rw [hcomb] at hsq
    have hprod : (1 - tq) * Real.sqrt ((1 - ql) * (1 - rc)) + tq * Real.sqrt ((1 - qh) * (1 - rc)) ≤
        Real.sqrt ((1 - q) * (1 - rc)) := by
      rw [Real.sqrt_mul homql, Real.sqrt_mul homqh, Real.sqrt_mul (sub_nonneg.mpr (hq.2.trans hq1))]
      have : (1 - tq) * (Real.sqrt (1 - ql) * Real.sqrt (1 - rc)) + tq * (Real.sqrt (1 - qh) * Real.sqrt (1 - rc)) =
          ((1 - tq) * Real.sqrt (1 - ql) + tq * Real.sqrt (1 - qh)) * Real.sqrt (1 - rc) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    have hlin2 : (1 - tq) * evalCornerR C0 Cq Cr rp s ql rc xc + tq * evalCornerR C0 Cq Cr rp s qh rc xc ≤
        evalCornerR C0 Cq Cr rp s q rc xc := by
      unfold evalCornerR
      have h1 : (1 - tq) * (C0 + Cq * ql + Cr * rc + rp * (Real.cos (Real.pi * xc) * Real.sqrt ((1 - ql) * (1 - rc))) + s * xc) +
          tq * (C0 + Cq * qh + Cr * rc + rp * (Real.cos (Real.pi * xc) * Real.sqrt ((1 - qh) * (1 - rc))) + s * xc) =
          C0 + Cq * ((1 - tq) * ql + tq * qh) + Cr * rc +
            rp * (Real.cos (Real.pi * xc) * ((1 - tq) * Real.sqrt ((1 - ql) * (1 - rc)) + tq * Real.sqrt ((1 - qh) * (1 - rc)))) + s * xc := by ring
      rw [h1, ← hqeq]
      have hterm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hcos_nn) hrp
      linarith only [hterm]
    rcases le_total (evalCornerR C0 Cq Cr rp s ql rc xc) (evalCornerR C0 Cq Cr rp s qh rc xc) with hle | hle
    · rw [min_eq_left hle]; nlinarith only [hle, htq0, hlin2]
    · rw [min_eq_right hle]; nlinarith only [hle, sub_nonneg.mpr htq1, hlin2]
  have _ := hq0
  have hr1_le := hr.1.trans (hr.2.trans hr1)
  have hq1_le := hq.1.trans (hq.2.trans hq1)
  have hxr := hx.1.trans (hx.2.trans hx1)
  have hx_l := hq_step rl x hr1_le (hx0.trans hx.1) (hx.2.trans hx1)
  have hx_h := hq_step rh x hr1 (hx0.trans hx.1) (hx.2.trans hx1)
  have hm_ql := min_le_min (hx_step ql rl hq1_le hr1_le) (hx_step ql rh hq1_le hr1)
  have hm_qh := min_le_min (hx_step qh rl hq1 hr1_le) (hx_step qh rh hq1 hr1)
  have hr_l := (hr_step ql x hq1_le (hx0.trans hx.1) (hx.2.trans hx1))
  have hr_h := (hr_step qh x hq1 (hx0.trans hx.1) (hx.2.trans hx1))
  -- combine cleanly: min of 8 corners <= evalCornerR q r x
  have c_ql : min (min (evalCornerR C0 Cq Cr rp s ql rl xl) (evalCornerR C0 Cq Cr rp s ql rl xh))
                  (min (evalCornerR C0 Cq Cr rp s ql rh xl) (evalCornerR C0 Cq Cr rp s ql rh xh)) ≤
      evalCornerR C0 Cq Cr rp s ql r x :=
    hm_ql.trans (hr_step ql x hq1_le (hx0.trans hx.1) (hx.2.trans hx1))
  have c_qh : min (min (evalCornerR C0 Cq Cr rp s qh rl xl) (evalCornerR C0 Cq Cr rp s qh rl xh))
                  (min (evalCornerR C0 Cq Cr rp s qh rh xl) (evalCornerR C0 Cq Cr rp s qh rh xh)) ≤
      evalCornerR C0 Cq Cr rp s qh r x :=
    hm_qh.trans (hr_step qh x hq1 (hx0.trans hx.1) (hx.2.trans hx1))
  have hq_final : min (evalCornerR C0 Cq Cr rp s ql r x) (evalCornerR C0 Cq Cr rp s qh r x) ≤
      evalCornerR C0 Cq Cr rp s q r x := by
    have hr0_le := hr0.trans hr.1
    obtain ⟨tq, htq0, htq1, hqeq⟩ := exists_convex_combo hq.1 hq.2
    have hcos_nn : 0 ≤ Real.cos (Real.pi * x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hx0.trans hx.1], by nlinarith [Real.pi_pos, hx.2.trans hx1]⟩
    have homr : 0 ≤ 1 - r := sub_nonneg.mpr (hr.2.trans hr1)
    have hsq := sqrt_concave_step (sub_nonneg.mpr hq1_le) (sub_nonneg.mpr hq1) htq0 htq1
    have hcomb : (1 - tq) * (1 - ql) + tq * (1 - qh) = 1 - q := by rw [hqeq]; ring
    rw [hcomb] at hsq
    have hprod : (1 - tq) * Real.sqrt ((1 - ql) * (1 - r)) + tq * Real.sqrt ((1 - qh) * (1 - r)) ≤
        Real.sqrt ((1 - q) * (1 - r)) := by
      rw [Real.sqrt_mul (sub_nonneg.mpr hq1_le), Real.sqrt_mul (sub_nonneg.mpr hq1), Real.sqrt_mul (sub_nonneg.mpr (hq.2.trans hq1))]
      have : (1 - tq) * (Real.sqrt (1 - ql) * Real.sqrt (1 - r)) + tq * (Real.sqrt (1 - qh) * Real.sqrt (1 - r)) =
          ((1 - tq) * Real.sqrt (1 - ql) + tq * Real.sqrt (1 - qh)) * Real.sqrt (1 - r) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    have hlin2 : (1 - tq) * evalCornerR C0 Cq Cr rp s ql r x + tq * evalCornerR C0 Cq Cr rp s qh r x ≤
        evalCornerR C0 Cq Cr rp s q r x := by
      unfold evalCornerR
      have h1 : (1 - tq) * (C0 + Cq * ql + Cr * r + rp * (Real.cos (Real.pi * x) * Real.sqrt ((1 - ql) * (1 - r))) + s * x) +
          tq * (C0 + Cq * qh + Cr * r + rp * (Real.cos (Real.pi * x) * Real.sqrt ((1 - qh) * (1 - r))) + s * x) =
          C0 + Cq * ((1 - tq) * ql + tq * qh) + Cr * r +
            rp * (Real.cos (Real.pi * x) * ((1 - tq) * Real.sqrt ((1 - ql) * (1 - r)) + tq * Real.sqrt ((1 - qh) * (1 - r)))) + s * x := by ring
      rw [h1, ← hqeq]
      have hterm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hcos_nn) hrp
      linarith only [hterm]
    rcases le_total (evalCornerR C0 Cq Cr rp s ql r x) (evalCornerR C0 Cq Cr rp s qh r x) with hle | hle
    · rw [min_eq_left hle]; nlinarith only [hle, htq0, hlin2]
    · rw [min_eq_right hle]; nlinarith only [hle, sub_nonneg.mpr htq1, hlin2]
  exact (min_le_min c_ql c_qh).trans hq_final

lemma checkPass1_sound {B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs : List IV} {s_iv : IV} {thr : ℤ}
    {s lhs : ℝ} {B_cs dB_cs Rb_cs dRb_cs : List ℚ} {R : ℝ → ℝ}
    (hB_eq : ∀ t : ℝ, 0 ≤ t → R (Real.sqrt t) + R (-Real.sqrt t) = evalPowR 0 B_cs t)
    (hge2B : allGe2Nonneg 0 B_cs = true)
    (hdB_rel : ∀ t : ℝ, evalPowDerivR 0 B_cs t = evalAscR (dB_cs.map fun q : ℚ => (q : ℝ)) t)
    (hRb_eq : ∀ u : ℝ, R (13 / 50 + u) = evalPowR 0 Rb_cs u)
    (hge2R : allGe2Nonneg 0 Rb_cs = true)
    (hdRb_nn : ∀ c ∈ Rb_cs, (0 : ℚ) ≤ c)
    (hdRb_rel : ∀ u : ℝ, evalPowDerivR 0 Rb_cs u = evalAscR (dRb_cs.map fun q : ℚ => (q : ℝ)) u)
    (hB_cs : List.Forall₂ InIV B_iv_cs (B_cs.map fun q : ℚ => (q : ℝ)))
    (hdB_cs : List.Forall₂ InIV dB_iv_cs (dB_cs.map fun q : ℚ => (q : ℝ)))
    (hRb_cs : List.Forall₂ InIV Rb_iv_cs (Rb_cs.map fun q : ℚ => (q : ℝ)))
    (hdRb_cs : List.Forall₂ InIV dRb_iv_cs (dRb_cs.map fun q : ℚ => (q : ℝ)))
    (hs : InIV s_iv s) (hlhs : lhs ≤ (thr : ℝ) / S_nat)
    {q0 r0 u0 p ql qh rl rh xl xh : ℕ} {q r x : ℝ}
    (hq : (ql : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ qh)
    (hr : (rl : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ rh)
    (hx : (xl : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ xh)
    (hok : checkPass1 B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr q0 r0 u0 p ql qh rl rh xl xh = true) :
    lhs < (R (Real.sqrt q) + R (-Real.sqrt q) + (R (Real.sqrt r) + R (-Real.sqrt r))) / 2 +
      R (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + s * (x - 1 / 3) := by
  unfold checkPass1 at hok
  split_ifs at hok with hbad
  · have hpre : (0 < q0 && 0 < r0 && 0 < p && qh ≤ D_nat && rh ≤ D_nat && xh ≤ D_nat / 2) = true := by
      cases hc : (0 < q0 && 0 < r0 && 0 < p && qh ≤ D_nat && rh ≤ D_nat && xh ≤ D_nat / 2) <;> simp_all
    rw [decide_eq_true_eq] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
    rcases hpre with ⟨⟨⟨⟨⟨hq0p, hr0p⟩, hp⟩, hqhD⟩, hrhD⟩, hxhD⟩
    have hq0 : 0 ≤ q := by nlinarith only [hq.1, (Nat.cast_nonneg ql : (0 : ℝ) ≤ ql), D_posR]
    have hr0 : 0 ≤ r := by nlinarith only [hr.1, (Nat.cast_nonneg rl : (0 : ℝ) ≤ rl), D_posR]
    have hx0 : 0 ≤ x := by nlinarith only [hx.1, (Nat.cast_nonneg xl : (0 : ℝ) ≤ xl), D_posR]
    have hq_le : (ql : ℝ) / D_nat ≤ q ∧ q ≤ (qh : ℝ) / D_nat :=
      ⟨(div_le_iff₀ D_posR).mpr (by linarith only [hq.1]), (le_div_iff₀ D_posR).mpr (by linarith only [hq.2])⟩
    have hr_le : (rl : ℝ) / D_nat ≤ r ∧ r ≤ (rh : ℝ) / D_nat :=
      ⟨(div_le_iff₀ D_posR).mpr (by linarith only [hr.1]), (le_div_iff₀ D_posR).mpr (by linarith only [hr.2])⟩
    have hx_le : (xl : ℝ) / D_nat ≤ x ∧ x ≤ (xh : ℝ) / D_nat :=
      ⟨(div_le_iff₀ D_posR).mpr (by linarith only [hx.1]), (le_div_iff₀ D_posR).mpr (by linarith only [hx.2])⟩
    have hql_le_qh : ql ≤ qh := Nat.cast_le.mp (hq.1.trans hq.2)
    have hrl_le_rh : rl ≤ rh := Nat.cast_le.mp (hr.1.trans hr.2)
    have hxl_le_xh : xl ≤ xh := Nat.cast_le.mp (hx.1.trans hx.2)
    set q0R : ℝ := (q0 : ℝ) / D_nat
    set r0R : ℝ := (r0 : ℝ) / D_nat
    set u0R : ℝ := (u0 : ℝ) / U0_den
    set g0R : ℝ := (13 : ℝ) / 50 + u0R
    have hq0R0 : 0 ≤ q0R := by positivity
    have hr0R0 : 0 ≤ r0R := by positivity
    have hu0R0 : 0 ≤ u0R := by positivity
    have hu0_iv : InIV (toIV (ndn (u0 * S_nat) U0_den, nup (u0 * S_nat) U0_den)) u0R :=
      toIV_inIV (inNIV_box_den U0_posN)
    have hg0_iv := inIV_ivAdd (inIV_ivRat (p := 13) (q := 50) (by decide : 0 < 50)) hu0_iv
    have hbq_iv := inIV_ivDivPosInt (by decide : (0 : ℤ) < 2) (evalAscIV_inIV dB_iv_cs _ hdB_cs (ptQIV_inIV q0))
    have hbr_iv := inIV_ivDivPosInt (by decide : (0 : ℤ) < 2) (evalAscIV_inIV dB_iv_cs _ hdB_cs (ptQIV_inIV r0))
    have hBq0_iv := inIV_ivDivPosInt (by decide : (0 : ℤ) < 2) (evalAscIV_inIV B_iv_cs _ hB_cs (ptQIV_inIV q0))
    have hBr0_iv := inIV_ivDivPosInt (by decide : (0 : ℤ) < 2) (evalAscIV_inIV B_iv_cs _ hB_cs (ptQIV_inIV r0))
    have hRg0_iv := evalAscIV_inIV Rb_iv_cs _ hRb_cs hu0_iv
    have hrp_raw := evalAscIV_inIV dRb_iv_cs _ hdRb_cs hu0_iv
    rw [← evalPowR_zero_eq_evalAscR B_cs q0R] at hBq0_iv
    rw [← evalPowR_zero_eq_evalAscR B_cs r0R] at hBr0_iv
    rw [← hdB_rel q0R] at hbq_iv
    rw [← hdB_rel r0R] at hbr_iv
    rw [← evalPowR_zero_eq_evalAscR Rb_cs u0R] at hRg0_iv
    rw [← hdRb_rel u0R] at hrp_raw
    set bqR := evalPowDerivR 0 B_cs q0R / 2
    set brR := evalPowDerivR 0 B_cs r0R / 2
    set Bq0R := evalPowR 0 B_cs q0R / 2
    set Br0R := evalPowR 0 B_cs r0R / 2
    set Rg0R := evalPowR 0 Rb_cs u0R
    set rpR := evalPowDerivR 0 Rb_cs u0R
    have hrp_nn : 0 ≤ rpR := evalPowDerivR_nonneg 0 Rb_cs hdRb_nn hu0R0
    have hz_iv : InIV (0, 0) (0 : ℝ) := ⟨by simp, by simp⟩
    have hrp_max := inIV_max hz_iv hrp_raw
    have hrp_iv : InIV (max (0 : ℤ) (evalAscIV dRb_iv_cs (toIV (ndn (u0 * S_nat) U0_den, nup (u0 * S_nat) U0_den))).1,
        max (0 : ℤ) (evalAscIV dRb_iv_cs (toIV (ndn (u0 * S_nat) U0_den, nup (u0 * S_nat) U0_den))).2) rpR := by
      simpa only [max_eq_right hrp_nn] using hrp_max
    have haq := inIV_ivRat (p := (p : ℤ)) (q := 2 * AM_den) (by unfold AM_den; decide)
    have har := inIV_ivRat (p := (AM_den : ℤ)) (q := 2 * p) (by omega)
    set aqR : ℝ := (p : ℝ) / (2 * AM_den)
    set arR : ℝ := (AM_den : ℝ) / (2 * p)
    have haq' : InIV (ivRat (p : ℤ) (2 * AM_den)) aqR := by simpa [aqR] using haq
    have har' : InIV (ivRat (AM_den : ℤ) (2 * p)) arR := by simpa [arR] using har
    set C0R := (Bq0R - bqR * q0R) + ((Br0R - brR * r0R) + (Rg0R - rpR * g0R)) - s * (1 / 3)
    set CqR := bqR - rpR * aqR
    set CrR := brR - rpR * arR
    have hC0_iv := inIV_ivSub (inIV_ivAdd (inIV_ivSub hBq0_iv (inIV_ivMul hbq_iv (ptQIV_inIV q0)))
        (inIV_ivAdd (inIV_ivSub hBr0_iv (inIV_ivMul hbr_iv (ptQIV_inIV r0)))
          (inIV_ivSub hRg0_iv (inIV_ivMul hrp_iv hg0_iv))))
      (inIV_ivMul hs (inIV_ivRat (p := 1) (q := 3) (by decide : 0 < 3)))
    have hCq_iv := inIV_ivSub hbq_iv (inIV_ivMul hrp_iv haq')
    have hCr_iv := inIV_ivSub hbr_iv (inIV_ivMul hrp_iv har')
    -- Relate 8 corners to thr!
    have hxh_half : (xh : ℝ) / D_nat ≤ 1 / 2 := by
      have : 2 * xh ≤ D_nat := by unfold D_nat at *; omega
      have : (2 : ℝ) * xh ≤ D_nat := by exact_mod_cast this
      rw [div_le_iff₀ D_posR]; linarith
    have hc1 := cornerVal_sound hC0_iv hCq_iv hCr_iv hrp_iv hs (hql_le_qh.trans hqhD) (hrl_le_rh.trans hrhD) (hxl_le_xh.trans hxhD)
    have hc2 := cornerVal_sound hC0_iv hCq_iv hCr_iv hrp_iv hs (hql_le_qh.trans hqhD) (hrl_le_rh.trans hrhD) hxhD
    have hc3 := cornerVal_sound hC0_iv hCq_iv hCr_iv hrp_iv hs (hql_le_qh.trans hqhD) hrhD (hxl_le_xh.trans hxhD)
    have hc4 := cornerVal_sound hC0_iv hCq_iv hCr_iv hrp_iv hs (hql_le_qh.trans hqhD) hrhD hxhD
    have hc5 := cornerVal_sound hC0_iv hCq_iv hCr_iv hrp_iv hs hqhD (hrl_le_rh.trans hrhD) (hxl_le_xh.trans hxhD)
    have hc6 := cornerVal_sound hC0_iv hCq_iv hCr_iv hrp_iv hs hqhD (hrl_le_rh.trans hrhD) hxhD
    have hc7 := cornerVal_sound hC0_iv hCq_iv hCr_iv hrp_iv hs hqhD hrhD (hxl_le_xh.trans hxhD)
    have hc8 := cornerVal_sound hC0_iv hCq_iv hCr_iv hrp_iv hs hqhD hrhD hxhD
    have hthrR : (thr : ℝ) < S_nat * evalCornerR C0R CqR CrR rpR s q r x := by
      have hm := L_box_min_corner (C0 := C0R) (Cq := CqR) (Cr := CrR) (rp := rpR) (s := s)
        hrp_nn hq_le (by positivity) ((div_le_one D_posR).mpr (by exact_mod_cast hqhD))
        hr_le (by positivity) ((div_le_one D_posR).mpr (by exact_mod_cast hrhD))
        hx_le (by positivity) hxh_half
      have hmS := mul_le_mul_of_nonneg_left hm S_posR.le
      simp only [mul_min_of_nonneg _ _ S_posR.le] at hmS
      have hthr_int := (Int.cast_lt (R := ℝ)).mpr hok
      simp only [Int.cast_min] at hthr_int
      have hmin_le := min_le_min (min_le_min (min_le_min hc1 hc2) (min_le_min hc3 hc4))
        (min_le_min (min_le_min hc5 hc6) (min_le_min hc7 hc8))
      exact hthr_int.trans_le (hmin_le.trans hmS)
    have hlt_eval : lhs < evalCornerR C0R CqR CrR rpR s q r x :=
      hlhs.trans_lt ((div_lt_iff₀ S_posR).mpr (mul_comm (S_nat : ℝ) _ ▸ hthrR))
    -- Show evalCornerR <= RHS!
    have hBtq := evalPowR_tangent 0 B_cs hge2B hq0 hq0R0
    have hBtr := evalPowR_tangent 0 B_cs hge2B hr0 hr0R0
    rw [← hB_eq q hq0] at hBtq
    rw [← hB_eq r hr0] at hBtr
    set g := gapBase q r x - Real.sqrt (q * r)
    set u := max (0 : ℝ) (g - 13 / 50)
    have hRt := evalPowR_tangent 0 Rb_cs hge2R (le_max_left (0 : ℝ) (g - 13 / 50)) hu0R0
    have hRmax : evalPowR 0 Rb_cs u = R (max (13 / 50) g) := by
      rw [← hRb_eq u]; congr 1
      dsimp only [u]
      rcases le_total (13 / 50 : ℝ) g with hle | hle
      · rw [max_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]; ring
      · rw [max_eq_left hle, max_eq_left (sub_nonpos.mpr hle), add_zero]
    have hu_ge : g - g0R ≤ u - u0R := by
      have : g - 13 / 50 ≤ u := le_max_right (0 : ℝ) (g - 13 / 50)
      dsimp only [g0R]
      linarith only [this]
    have hRtan : Rg0R + rpR * (g - g0R) ≤ R (max (13 / 50) g) := by
      rw [← hRmax]
      have := mul_le_mul_of_nonneg_left hu_ge hrp_nn
      linarith only [hRt, this]
    have ham := am_gm_sqrt_bound hp AM_posN hq0 hr0
    have hsqrt_le : -rpR * Real.sqrt (q * r) ≥ -rpR * (aqR * q + arR * r) := by
      have := mul_le_mul_of_nonneg_left ham hrp_nn
      linarith only [this]
    have hrhs_ge : evalCornerR C0R CqR CrR rpR s q r x ≤
        (R (Real.sqrt q) + R (-Real.sqrt q) + (R (Real.sqrt r) + R (-Real.sqrt r))) / 2 +
          R (max (13 / 50) g) + s * (x - 1 / 3) := by
      have hB1 : Bq0R + bqR * (q - q0R) ≤ (R (Real.sqrt q) + R (-Real.sqrt q)) / 2 := by
        dsimp only [Bq0R, bqR]; linarith only [hBtq]
      have hB2 : Br0R + brR * (r - r0R) ≤ (R (Real.sqrt r) + R (-Real.sqrt r)) / 2 := by
        dsimp only [Br0R, brR]; linarith only [hBtr]
      have hg_eq : Real.cos (Real.pi * x) * Real.sqrt ((1 - q) * (1 - r)) - Real.sqrt (q * r) = g := by
        dsimp only [g]; unfold gapBase; ring
      have hsqrt_diff : rpR * Real.sqrt (q * r) - rpR * (aqR * q + arR * r) ≤ 0 := by
        linarith only [hsqrt_le]
      have hid : evalCornerR C0R CqR CrR rpR s q r x =
          (Bq0R + bqR * (q - q0R)) + (Br0R + brR * (r - r0R)) + (Rg0R + rpR * (g - g0R)) +
          (rpR * Real.sqrt (q * r) - rpR * (aqR * q + arR * r)) + s * (x - 1 / 3) := by
        unfold evalCornerR; dsimp only [C0R, CqR, CrR]; rw [← hg_eq]; ring
      rw [hid]
      linarith only [hB1, hB2, hRtan, hsqrt_diff]
    exact lt_of_lt_of_le hlt_eval hrhs_ge

theorem tail_x_gt1 {s lhs : ℝ} {R : ℝ → ℝ}
    (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ R t)
    (hs : 0 < s) (hle : lhs ≤ 2 * s / 3)
    {q r x : ℝ} (hq1 : q ≤ 1) (hr1 : r ≤ 1) (hx : 1 < x) :
    lhs < (R (Real.sqrt q) + R (-Real.sqrt q) + (R (Real.sqrt r) + R (-Real.sqrt r))) / 2 +
      R (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + s * (x - 1 / 3) := by
  have h1 : 0 ≤ R (Real.sqrt q) := hR_nn _ (by linarith [Real.sqrt_nonneg q])
  have h2 : 0 ≤ R (-Real.sqrt q) := hR_nn _ (by have := Real.sqrt_le_one.mpr hq1; linarith)
  have h3 : 0 ≤ R (Real.sqrt r) := hR_nn _ (by linarith [Real.sqrt_nonneg r])
  have h4 : 0 ≤ R (-Real.sqrt r) := hR_nn _ (by have := Real.sqrt_le_one.mpr hr1; linarith)
  have h5 : 0 ≤ R (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) :=
    hR_nn _ (le_trans (by norm_num) (le_max_left _ _))
  have hlin : 2 * s / 3 < s * (x - 1 / 3) := by nlinarith only [hs, hx]
  linarith only [hle, h1, h2, h3, h4, h5, hlin]

inductive BTree where
  | sym : BTree
  | pass0 : ℕ → ℕ → BTree
  | pass1 : ℕ → ℕ → ℕ → ℕ → BTree
  | splitQ : ℕ → BTree → BTree → BTree
  | splitR : ℕ → BTree → BTree → BTree
  | splitX : ℕ → BTree → BTree → BTree

def treeCheck (A_iv B_iv : IV) (h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs : List IV)
    (s_iv : IV) (thr : ℤ) : BTree → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .sym, ql, _, _, rh, _, _ => decide (rh < ql)
  | .pass0 t0q t0r, ql, qh, rl, rh, xl, xh =>
    decide (ql ≤ qh ∧ qh ≤ D_nat ∧ rl ≤ rh ∧ rh ≤ D_nat ∧ xl ≤ xh ∧ xh ≤ D_nat) &&
    checkPass0 A_iv B_iv h_iv B_iv_cs dB_iv_cs s_iv thr t0q t0r ql qh rl rh xl xh
  | .pass1 q0 r0 u0 p, ql, qh, rl, rh, xl, xh =>
    decide (ql ≤ qh ∧ qh ≤ D_nat ∧ rl ≤ rh ∧ rh ≤ D_nat ∧ xl ≤ xh ∧ xh ≤ D_nat) &&
    checkPass1 B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr q0 r0 u0 p ql qh rl rh xl xh
  | .splitQ m l r, ql, qh, rl, rh, xl, xh =>
    decide (ql ≤ m ∧ m ≤ qh) &&
    treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr l ql m rl rh xl xh &&
    treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr r m qh rl rh xl xh
  | .splitR m l r, ql, qh, rl, rh, xl, xh =>
    decide (rl ≤ m ∧ m ≤ rh) &&
    treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr l ql qh rl m xl xh &&
    treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr r ql qh m rh xl xh
  | .splitX m l r, ql, qh, rl, rh, xl, xh =>
    decide (xl ≤ m ∧ m ≤ xh) &&
    treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr l ql qh rl rh xl m &&
    treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr r ql qh rl rh m xh

theorem tree_covers {A_iv B_iv : IV} {h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs : List IV}
    {s_iv : IV} {thr : ℤ} {A B s lhs : ℝ} {h_cs : List ℝ}
    {B_cs dB_cs Rb_cs dRb_cs : List ℚ} {R : ℝ → ℝ}
    (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ R t)
    (hR_eq : ∀ u : ℝ, R u = (3 / 4 * (1 + u) - A) ^ 2 * (3 / 4 * (1 + u) - B) ^ 2 * evalAscR h_cs (3 / 4 * (1 + u)))
    (hB_eq : ∀ t : ℝ, 0 ≤ t → R (Real.sqrt t) + R (-Real.sqrt t) = evalPowR 0 B_cs t)
    (hge2B : allGe2Nonneg 0 B_cs = true)
    (hdB_rel : ∀ t : ℝ, evalPowDerivR 0 B_cs t = evalAscR (dB_cs.map fun q : ℚ => (q : ℝ)) t)
    (hRb_eq : ∀ u : ℝ, R (13 / 50 + u) = evalPowR 0 Rb_cs u)
    (hge2R : allGe2Nonneg 0 Rb_cs = true)
    (hdRb_nn : ∀ c ∈ Rb_cs, (0 : ℚ) ≤ c)
    (hdRb_rel : ∀ u : ℝ, evalPowDerivR 0 Rb_cs u = evalAscR (dRb_cs.map fun q : ℚ => (q : ℝ)) u)
    (hA : InIV A_iv A) (hB : InIV B_iv B) (hh : List.Forall₂ InIV h_iv h_cs)
    (hB_cs : List.Forall₂ InIV B_iv_cs (B_cs.map fun q : ℚ => (q : ℝ)))
    (hdB_cs : List.Forall₂ InIV dB_iv_cs (dB_cs.map fun q : ℚ => (q : ℝ)))
    (hRb_cs : List.Forall₂ InIV Rb_iv_cs (Rb_cs.map fun q : ℚ => (q : ℝ)))
    (hdRb_cs : List.Forall₂ InIV dRb_iv_cs (dRb_cs.map fun q : ℚ => (q : ℝ)))
    (hs : InIV s_iv s) (hlhs : lhs ≤ (thr : ℝ) / S_nat)
    (t : BTree) (ql qh rl rh xl xh : ℕ) (q r x : ℝ)
    (hq : (ql : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ qh)
    (hr : (rl : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ rh)
    (hx : (xl : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ xh)
    (hqr : q ≤ r)
    (hok : treeCheck A_iv B_iv h_iv B_iv_cs dB_iv_cs Rb_iv_cs dRb_iv_cs s_iv thr t ql qh rl rh xl xh = true) :
    lhs < (R (Real.sqrt q) + R (-Real.sqrt q) + (R (Real.sqrt r) + R (-Real.sqrt r))) / 2 +
      R (max (13 / 50) (gapBase q r x - Real.sqrt (q * r))) + s * (x - 1 / 3) := by
  induction t generalizing ql qh rl rh xl xh with
  | sym =>
    simp only [treeCheck, decide_eq_true_eq] at hok
    have hrhl : (rh : ℝ) < ql := by exact_mod_cast hok
    have hle := mul_le_mul_of_nonneg_left hqr D_posR.le
    linarith only [hq.1, hr.2, hrhl, hle]
  | pass0 t0q t0r =>
    simp only [treeCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok.1 with ⟨_, hqh, _, hrh, _, hxh⟩
    exact checkPass0_sound hR_nn hR_eq hB_eq hge2B hdB_rel hA hB hh hB_cs hdB_cs hs hlhs
      hq hr hx hqh hrh hxh hok.2
  | pass1 q0 r0 u0 p =>
    simp only [treeCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact checkPass1_sound hB_eq hge2B hdB_rel hRb_eq hge2R hdRb_nn hdRb_rel hB_cs hdB_cs hRb_cs hdRb_cs
      hs hlhs hq hr hx hok.2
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

end Sphere.Work.M435
