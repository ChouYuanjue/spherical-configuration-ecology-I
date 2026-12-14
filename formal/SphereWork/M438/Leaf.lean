import SphereWork.M438.Trig

namespace Sphere.Work.M438

open Sphere.Tasks

def evalRemIV (A_iv B_iv : IV) (h_iv : List IV) (t_iv : IV) : IV :=
  let u_iv := ivDivPosInt (ivScale (ivAdd (S_val, S_val) t_iv) 3) 4
  let duA := ivSub u_iv A_iv
  let duB := ivSub u_iv B_iv
  ivMul (ivMul (ivSq duA) (ivSq duB)) (evalHIV h_iv u_iv)

lemma evalRemIV_inIV {A_iv B_iv : IV} {h_iv : List IV} {A B : ℝ} {h_cs : List ℝ}
    {R : ℝ → ℝ} {t_iv : IV} {t : ℝ}
    (hR : ∀ u : ℝ, R u = (3 / 4 * (1 + u) - A) ^ 2 * (3 / 4 * (1 + u) - B) ^ 2 * evalHR h_cs (3 / 4 * (1 + u)))
    (hA : InIV A_iv A) (hB : InIV B_iv B) (hh : List.Forall₂ InIV h_iv h_cs) (ht : InIV t_iv t) :
    InIV (evalRemIV A_iv B_iv h_iv t_iv) (R t) := by
  have h1 : InIV (S_val, S_val) (1 : ℝ) := ⟨by rw [S_val_eq, mul_one], by rw [S_val_eq, mul_one]⟩
  have hu : InIV (ivDivPosInt (ivScale (ivAdd (S_val, S_val) t_iv) 3) 4) (3 / 4 * (1 + t)) := by
    refine inIV_eq (inIV_ivDivPosInt (by decide : (0 : ℤ) < 4) (inIV_ivScale 3 (inIV_ivAdd h1 ht))) ?_
    push_cast; ring
  have hsqA := inIV_ivSq (inIV_ivSub hu hA)
  have hsqB := inIV_ivSq (inIV_ivSub hu hB)
  have hval := evalHIV_inIV hh hu
  exact inIV_eq (inIV_ivMul (inIV_ivMul hsqA hsqB) hval) (hR t).symm

def clampOne (a : IV) : IV := (max (-S_val) a.1, min S_val a.2)

lemma inIV_clampOne {a : IV} {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (ha : InIV a x) :
    InIV (clampOne a) x := by
  unfold InIV clampOne
  push_cast
  constructor
  · exact max_le (by rw [S_val_eq]; nlinarith only [hx1, S_posR]) ha.1
  · exact le_min (by rw [S_val_eq]; nlinarith only [hx2, S_posR]) ha.2

def leafQIV (lo hi : ℕ) : NIV := (ndn (lo * S_nat) D_nat, nup (hi * S_nat) D_nat)
def leafOne : NIV := nRat 1 1
def leafT (z_iv : NIV) : IV := (S_val - 2 * (z_iv.2 : ℤ), S_val - 2 * (z_iv.1 : ℤ))
def leafHalf : IV := (S_val / 2, -((-S_val) / 2))
def leafLin (s_iv : IV) (x_iv : IV) : IV := ivMul s_iv (ivSub x_iv leafHalf)

def checkLeafBody (A_iv B_iv : IV) (h_iv : List IV) (s_iv : IV) (thr : ℤ)
    (tq tr gp gm x_iv : IV) : Bool :=
  decide (thr <
    max 0 ((evalRemIV A_iv B_iv h_iv tq).1 + (evalRemIV A_iv B_iv h_iv tr).1) / 2 +
    2 * max 0 (evalRemIV A_iv B_iv h_iv gp).1 +
    2 * max 0 (evalRemIV A_iv B_iv h_iv gm).1 +
    (leafLin s_iv x_iv).1)

def checkLeaf (A_iv B_iv : IV) (h_iv : List IV) (s_iv : IV) (thr : ℤ)
    (right : Bool) (ql qh rl rh xl xh : ℕ) : Bool :=
  let q_iv := leafQIV ql qh
  let r_iv := leafQIV rl rh
  let omq := nSubClamped leafOne q_iv
  let omr := nSubClamped leafOne r_iv
  let co := cosBox right xl xh
  let gb := ivMul (toIV (nRoot (nMul omq omr))) co
  let sqr := toIV (nRoot (nMul q_iv r_iv))
  let gp := clampOne (ivAdd gb sqr)
  let gm := clampOne (ivSub gb sqr)
  let tq := leafT q_iv
  let tr := leafT r_iv
  let x_iv := toIV (leafQIV xl xh)
  checkLeafBody A_iv B_iv h_iv s_iv thr tq tr gp gm x_iv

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

lemma inIV_one_sub_two {z_iv : NIV} {z : ℝ} (hz : InNIV z_iv z) :
    InIV (S_val - 2 * (z_iv.2 : ℤ), S_val - 2 * (z_iv.1 : ℤ)) (1 - 2 * z) := by
  unfold InIV; push_cast; rw [S_val_eq]
  constructor <;> linarith only [hz.1, hz.2]

private lemma leaf_lin {thr a b c d A B C D rhs : ℝ}
    (hok : thr < a + b + c + d) (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D)
    (hrhs : A + B + C + D = rhs) : thr < rhs := by
  linarith only [hok, ha, hb, hc, hd, hrhs]

private lemma leaf_step {thr : ℤ} {R_q R_r R_gp R_gm lhs s_term : ℝ}
    {Rq Rr Rgp Rgm lin : IV}
    (hnn_q : 0 ≤ R_q) (hnn_r : 0 ≤ R_r) (hnn_gp : 0 ≤ R_gp) (hnn_gm : 0 ≤ R_gm)
    (hRq : InIV Rq R_q) (hRr : InIV Rr R_r) (hRgp : InIV Rgp R_gp) (hRgm : InIV Rgm R_gm) (hlin : InIV lin s_term)
    (hlhs : lhs ≤ (thr : ℝ) / S_nat)
    (hok : decide (thr < max 0 (Rq.1 + Rr.1) / 2 + 2 * max 0 Rgp.1 + 2 * max 0 Rgm.1 + lin.1) = true) :
    lhs < (R_q + R_r) / 2 + 2 * R_gp + 2 * R_gm + s_term := by
  rw [decide_eq_true_eq] at hok
  have h_sum2 : ((max 0 (Rq.1 + Rr.1) / 2 : ℤ) : ℝ) ≤ S_nat * ((R_q + R_r) / 2) := by
    have hdiv : ((max 0 (Rq.1 + Rr.1) / 2 : ℤ) : ℝ) * 2 ≤ (max 0 (Rq.1 + Rr.1) : ℤ) := by
      exact_mod_cast Int.ediv_mul_le (max 0 (Rq.1 + Rr.1)) (by decide : (2 : ℤ) ≠ 0)
    have hmaxR : ((max 0 (Rq.1 + Rr.1) : ℤ) : ℝ) ≤ S_nat * (R_q + R_r) := by
      push_cast
      exact max_le (mul_nonneg S_posR.le (add_nonneg hnn_q hnn_r)) (by linarith only [hRq.1, hRr.1])
    linarith only [hdiv, hmaxR]
  have h_gp_le : 2 * ((max 0 Rgp.1 : ℤ) : ℝ) ≤ S_nat * (2 * R_gp) := by
    have hle : ((max 0 Rgp.1 : ℤ) : ℝ) ≤ S_nat * R_gp := by
      push_cast; exact max_le (mul_nonneg S_posR.le hnn_gp) hRgp.1
    nlinarith only [hle]
  have h_gm_le : 2 * ((max 0 Rgm.1 : ℤ) : ℝ) ≤ S_nat * (2 * R_gm) := by
    have hle : ((max 0 Rgm.1 : ℤ) : ℝ) ≤ S_nat * R_gm := by
      push_cast; exact max_le (mul_nonneg S_posR.le hnn_gm) hRgm.1
    nlinarith only [hle]
  have hthrZ : (thr : ℝ) < ((max 0 (Rq.1 + Rr.1) / 2 + 2 * max 0 Rgp.1 + 2 * max 0 Rgm.1 + lin.1 : ℤ) : ℝ) := by
    exact_mod_cast hok
  have hthrR : (thr : ℝ) < ((max 0 (Rq.1 + Rr.1) / 2 : ℤ) : ℝ) + 2 * ((max 0 Rgp.1 : ℤ) : ℝ) +
      2 * ((max 0 Rgm.1 : ℤ) : ℝ) + (lin.1 : ℝ) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using hthrZ
  have hS_lt : (thr : ℝ) < S_nat * ((R_q + R_r) / 2 + 2 * R_gp + 2 * R_gm + s_term) :=
    leaf_lin hthrR h_sum2 h_gp_le h_gm_le hlin.1 (by ring)
  have hmul_lt : (thr : ℝ) / S_nat < (R_q + R_r) / 2 + 2 * R_gp + 2 * R_gm + s_term := by
    rw [div_lt_iff₀ S_posR]; linarith only [hS_lt]
  exact hlhs.trans_lt hmul_lt

private lemma leafOne_inNIV : InNIV leafOne (1 : ℝ) := by
  simpa [leafOne] using inNIV_nRat 1 1 Nat.one_pos

private lemma leafHalf_inIV : InIV leafHalf ((1 : ℝ) / 2) := by
  have h1 : (idivDn S_val 2 : ℝ) * 2 ≤ S_val := by exact_mod_cast idivDn_mul_le S_val 2 (by decide)
  have h2 : (S_val : ℝ) ≤ (idivUp S_val 2 : ℝ) * 2 := by exact_mod_cast le_idivUp_mul S_val 2 (by decide)
  unfold idivDn at h1
  unfold idivUp at h2
  unfold InIV leafHalf; rw [← S_val_eq]
  constructor <;> linarith only [h1, h2]

private lemma checkLeafBody_sound {A_iv B_iv : IV} {h_iv : List IV} {s_iv : IV} {thr : ℤ}
    {A B s lhs : ℝ} {h_cs : List ℝ} {R : ℝ → ℝ}
    (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ R t)
    (hR_eq : ∀ u : ℝ, R u = (3 / 4 * (1 + u) - A) ^ 2 * (3 / 4 * (1 + u) - B) ^ 2 * evalHR h_cs (3 / 4 * (1 + u)))
    (hA : InIV A_iv A) (hB : InIV B_iv B) (hh : List.Forall₂ InIV h_iv h_cs) (hs : InIV s_iv s)
    (hlhs : lhs ≤ (thr : ℝ) / S_nat)
    {tq tr gp gm x_iv : IV} {q_t r_t gp_t gm_t x : ℝ}
    (hq_lo : -1 ≤ q_t) (hr_lo : -1 ≤ r_t) (hgp_lo : -1 ≤ gp_t) (hgm_lo : -1 ≤ gm_t)
    (htq : InIV tq q_t) (htr : InIV tr r_t) (hgp : InIV gp gp_t) (hgm : InIV gm gm_t) (hx : InIV x_iv x)
    (hok : checkLeafBody A_iv B_iv h_iv s_iv thr tq tr gp gm x_iv = true) :
    lhs < (R q_t + R r_t) / 2 + 2 * R gp_t + 2 * R gm_t + s * (x - 1 / 2) := by
  unfold checkLeafBody at hok
  have hRq := evalRemIV_inIV hR_eq hA hB hh htq
  have hRr := evalRemIV_inIV hR_eq hA hB hh htr
  have hRgp := evalRemIV_inIV hR_eq hA hB hh hgp
  have hRgm := evalRemIV_inIV hR_eq hA hB hh hgm
  have hlin : InIV (leafLin s_iv x_iv) (s * (x - 1 / 2)) :=
    inIV_ivMul hs (inIV_ivSub hx leafHalf_inIV)
  exact leaf_step (hR_nn _ hq_lo) (hR_nn _ hr_lo) (hR_nn _ hgp_lo) (hR_nn _ hgm_lo)
    hRq hRr hRgp hRgm hlin hlhs hok

lemma leaf_sound {A_iv B_iv : IV} {h_iv : List IV} {s_iv : IV} {thr : ℤ}
    {A B s lhs : ℝ} {h_cs : List ℝ} {R : ℝ → ℝ}
    (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ R t)
    (hR_eq : ∀ u : ℝ, R u = (3 / 4 * (1 + u) - A) ^ 2 * (3 / 4 * (1 + u) - B) ^ 2 * evalHR h_cs (3 / 4 * (1 + u)))
    (hA : InIV A_iv A) (hB : InIV B_iv B) (hh : List.Forall₂ InIV h_iv h_cs) (hs : InIV s_iv s)
    (hlhs : lhs ≤ (thr : ℝ) / S_nat)
    {right : Bool} {ql qh rl rh xl xh : ℕ} {q r x : ℝ}
    (hq : (ql : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ qh)
    (hr : (rl : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ rh)
    (hx : (xl : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ xh)
    (hqh : qh ≤ D_nat) (hrh : rh ≤ D_nat)
    (hdom : if !right then xh ≤ D_nat / 2 else D_nat / 2 ≤ xl ∧ xh ≤ D_nat)
    (hok : checkLeaf A_iv B_iv h_iv s_iv thr right ql qh rl rh xl xh = true) :
    lhs < (R (1 - 2 * q) + R (1 - 2 * r)) / 2 +
      2 * R (gapBase q r x + Real.sqrt (q * r)) +
      2 * R (gapBase q r x - Real.sqrt (q * r)) + s * (x - 1 / 2) := by
  have hq0 : 0 ≤ q := by nlinarith only [hq.1, (Nat.cast_nonneg ql : (0 : ℝ) ≤ ql), D_posR]
  have hr0 : 0 ≤ r := by nlinarith only [hr.1, (Nat.cast_nonneg rl : (0 : ℝ) ≤ rl), D_posR]
  have hqhR : (qh : ℝ) ≤ D_nat := by exact_mod_cast hqh
  have hrhR : (rh : ℝ) ≤ D_nat := by exact_mod_cast hrh
  have hq1 : q ≤ 1 := by nlinarith only [hq.2, hqhR, D_posR]
  have hr1 : r ≤ 1 := by nlinarith only [hr.2, hrhR, D_posR]
  have hq_iv : InNIV (leafQIV ql qh) q := inNIV_box hq.1 hq.2
  have hr_iv : InNIV (leafQIV rl rh) r := inNIV_box hr.1 hr.2
  have hx_iv : InNIV (leafQIV xl xh) x := inNIV_box hx.1 hx.2
  have homq := inNIV_nSub hq1 leafOne_inNIV hq_iv
  have homr := inNIV_nSub hr1 leafOne_inNIV hr_iv
  have hco := cosBox_inIV hx hdom
  have omq_nn : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have omr_nn : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hgb := inIV_ivMul (toIV_inIV (inNIV_nRoot (mul_nonneg omq_nn omr_nn) (inNIV_nMul homq homr))) hco
  have hsqr := toIV_inIV (inNIV_nRoot (mul_nonneg hq0 hr0) (inNIV_nMul hq_iv hr_iv))
  have hgap_bd := gap_abs_le_one hq0 hq1 hr0 hr1
  have hcos_bd := Real.abs_cos_le_one (Real.pi * x)
  have hgap_abs : |gapBase q r x| ≤ Real.sqrt ((1 - q) * (1 - r)) := by
    unfold gapBase
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hcos_bd
  have hgp_lo : -1 ≤ gapBase q r x + Real.sqrt (q * r) := by
    linarith [neg_abs_le (gapBase q r x), hgap_abs, hgap_bd, Real.sqrt_nonneg (q * r)]
  have hgp_hi : gapBase q r x + Real.sqrt (q * r) ≤ 1 := by
    linarith [le_abs_self (gapBase q r x), hgap_abs, hgap_bd]
  have hgm_lo : -1 ≤ gapBase q r x - Real.sqrt (q * r) := by
    linarith [neg_abs_le (gapBase q r x), hgap_abs, hgap_bd]
  have hgm_hi : gapBase q r x - Real.sqrt (q * r) ≤ 1 := by
    linarith [le_abs_self (gapBase q r x), hgap_abs, hgap_bd, Real.sqrt_nonneg (q * r)]
  have hgp := inIV_clampOne hgp_lo hgp_hi (inIV_ivAdd hgb hsqr)
  have hgm := inIV_clampOne hgm_lo hgm_hi (inIV_ivSub hgb hsqr)
  have htq : InIV (leafT (leafQIV ql qh)) (1 - 2 * q) := inIV_one_sub_two hq_iv
  have htr : InIV (leafT (leafQIV rl rh)) (1 - 2 * r) := inIV_one_sub_two hr_iv
  unfold checkLeaf at hok
  dsimp only [] at hok
  exact checkLeafBody_sound hR_nn hR_eq hA hB hh hs hlhs
    (by linarith only [hq1]) (by linarith only [hr1]) hgp_lo hgm_lo
    htq htr hgp hgm (toIV_inIV hx_iv) hok

theorem tail_x_gt1 {s lhs : ℝ} {R : ℝ → ℝ}
    (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ R t)
    (hs : 0 < s) (hle : lhs ≤ s / 2)
    {q r x : ℝ} (hq1 : q ≤ 1) (hr1 : r ≤ 1) (hq0 : 0 ≤ q) (hr0 : 0 ≤ r) (hx : 1 < x) :
    lhs < (R (1 - 2 * q) + R (1 - 2 * r)) / 2 +
      2 * R (gapBase q r x + Real.sqrt (q * r)) +
      2 * R (gapBase q r x - Real.sqrt (q * r)) + s * (x - 1 / 2) := by
  have hnn_q : 0 ≤ R (1 - 2 * q) := hR_nn _ (by linarith only [hq1])
  have hnn_r : 0 ≤ R (1 - 2 * r) := hR_nn _ (by linarith only [hr1])
  have hgap_bd := gap_abs_le_one hq0 hq1 hr0 hr1
  have hcos_bd := Real.abs_cos_le_one (Real.pi * x)
  have hgap_abs : |gapBase q r x| ≤ Real.sqrt ((1 - q) * (1 - r)) := by
    unfold gapBase; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hcos_bd
  have hgp_lo : -1 ≤ gapBase q r x + Real.sqrt (q * r) := by
    linarith [neg_abs_le (gapBase q r x), hgap_abs, hgap_bd, Real.sqrt_nonneg (q * r)]
  have hgm_lo : -1 ≤ gapBase q r x - Real.sqrt (q * r) := by
    linarith [neg_abs_le (gapBase q r x), hgap_abs, hgap_bd]
  have hnn_gp := hR_nn _ hgp_lo
  have hnn_gm := hR_nn _ hgm_lo
  have hlin : s / 2 < s * (x - 1 / 2) := by nlinarith only [hs, hx]
  linarith only [hle, hlin, hnn_q, hnn_r, hnn_gp, hnn_gm]

inductive BTree where
  | leaf : BTree
  | splitQ : ℕ → BTree → BTree → BTree
  | splitR : ℕ → BTree → BTree → BTree
  | splitX : ℕ → BTree → BTree → BTree

def treeCheck (A_iv B_iv : IV) (h_iv : List IV) (s_iv : IV) (thr : ℤ) (right : Bool) :
    BTree → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf, ql, qh, rl, rh, xl, xh =>
    decide (ql ≤ qh ∧ qh ≤ D_nat ∧ rl ≤ rh ∧ rh ≤ D_nat ∧ xl ≤ xh ∧
      (if !right then xh ≤ D_nat / 2 else D_nat / 2 ≤ xl ∧ xh ≤ D_nat)) &&
    checkLeaf A_iv B_iv h_iv s_iv thr right ql qh rl rh xl xh
  | .splitQ m l r, ql, qh, rl, rh, xl, xh =>
    decide (ql ≤ m ∧ m ≤ qh) &&
    treeCheck A_iv B_iv h_iv s_iv thr right l ql m rl rh xl xh &&
    treeCheck A_iv B_iv h_iv s_iv thr right r m qh rl rh xl xh
  | .splitR m l r, ql, qh, rl, rh, xl, xh =>
    decide (rl ≤ m ∧ m ≤ rh) &&
    treeCheck A_iv B_iv h_iv s_iv thr right l ql qh rl m xl xh &&
    treeCheck A_iv B_iv h_iv s_iv thr right r ql qh m rh xl xh
  | .splitX m l r, ql, qh, rl, rh, xl, xh =>
    decide (xl ≤ m ∧ m ≤ xh) &&
    treeCheck A_iv B_iv h_iv s_iv thr right l ql qh rl rh xl m &&
    treeCheck A_iv B_iv h_iv s_iv thr right r ql qh rl rh m xh

theorem tree_covers {A_iv B_iv : IV} {h_iv : List IV} {s_iv : IV} {thr : ℤ} {right : Bool}
    {A B s lhs : ℝ} {h_cs : List ℝ} {R : ℝ → ℝ}
    (hR_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ R t)
    (hR_eq : ∀ u : ℝ, R u = (3 / 4 * (1 + u) - A) ^ 2 * (3 / 4 * (1 + u) - B) ^ 2 * evalHR h_cs (3 / 4 * (1 + u)))
    (hA : InIV A_iv A) (hB : InIV B_iv B) (hh : List.Forall₂ InIV h_iv h_cs) (hs : InIV s_iv s)
    (hlhs : lhs ≤ (thr : ℝ) / S_nat)
    (t : BTree) (ql qh rl rh xl xh : ℕ) (q r x : ℝ)
    (hq : (ql : ℝ) ≤ D_nat * q ∧ D_nat * q ≤ qh)
    (hr : (rl : ℝ) ≤ D_nat * r ∧ D_nat * r ≤ rh)
    (hx : (xl : ℝ) ≤ D_nat * x ∧ D_nat * x ≤ xh)
    (hok : treeCheck A_iv B_iv h_iv s_iv thr right t ql qh rl rh xl xh = true) :
    lhs < (R (1 - 2 * q) + R (1 - 2 * r)) / 2 +
      2 * R (gapBase q r x + Real.sqrt (q * r)) +
      2 * R (gapBase q r x - Real.sqrt (q * r)) + s * (x - 1 / 2) := by
  induction t generalizing ql qh rl rh xl xh with
  | leaf =>
    simp only [treeCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok.1 with ⟨_, hqh, _, hrh, _, hdom⟩
    exact leaf_sound hR_nn hR_eq hA hB hh hs hlhs hq hr hx hqh hrh hdom hok.2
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

end Sphere.Work.M438
