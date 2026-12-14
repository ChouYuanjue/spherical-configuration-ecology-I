import SphereWork.M631.Core

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

def bl_val : ℤ := 10972215550105
def bh_val : ℤ := 16712576742195
def ivOne : IV := ivC S_val
def ivTwo : IV := ivC (2 * S_val)

lemma inIV_one : InIV ivOne 1 := inIV_S
lemma inIV_two : InIV ivTwo 2 := by unfold ivTwo; exact inIV_c _ 2 (by push_cast; ring)

def isP (oi : Fin 2) (i : Fin 5) : Bool :=
  if oi = 0 then (3 ≤ i.val) else (i = 1 || i = 4)

def orderPIdx (oi : Fin 2) (i : Fin 5) : Option (Fin 2) :=
  if oi = 0 then
    match i with | 3 => some 0 | 4 => some 1 | _ => none
  else
    match i with | 1 => some 0 | 4 => some 1 | _ => none

def orderW (oi : Fin 2) (i : Fin 5) : ℕ :=
  if isP oi i then 2 else 1

noncomputable def orderB (oi : Fin 2) (b0 b1 : ℝ) (i : Fin 5) : ℝ :=
  match orderPIdx oi i with
  | none => 0
  | some 0 => b0
  | some 1 => b1

noncomputable def orbitEnergy (oi : Fin 2) (b0 b1 : ℝ) (φ : Fin 5 → ℝ) : ℝ :=
  softSeven (1 - 2 * b0 ^ 2) + softSeven (1 - 2 * b1 ^ 2) +
  ∑ e : Fin 10,
    let i := edgeI1 e; let j := edgeI2 e
    let b := orderB oi b0 b1
    let r k := Real.sqrt (1 - (b k) ^ 2)
    let w := orderW oi
    epairR (r i * r j) (b i * b j) (Real.cos (Real.pi * (φ j - φ i))) (w i * w j)

def ValidMirrorConfig (oi : Fin 2) (b0 b1 : ℝ) (φ : Fin 5 → ℝ) : Prop :=
  (bl_val : ℝ) ≤ (S_val : ℝ) * b0 ∧ b0 ≤ b1 ∧ (S_val : ℝ) * b1 ≤ (bh_val : ℝ) ∧
  φ 0 = 0 ∧ Monotone φ ∧ φ 4 ≤ 2 ∧
  ∀ e : Fin 10,
    let i := edgeI1 e; let j := edgeI2 e
    let b := orderB oi b0 b1
    let r k := Real.sqrt (1 - (b k) ^ 2)
    b i * b j + r i * r j * Real.cos (Real.pi * (φ j - φ i)) ≤ sevenCut

def InBox (b0l b0h b1l b1h : ℤ) (b0 b1 : ℝ) : Prop :=
  InIV ⟨b0l, b0h⟩ b0 ∧ InIV ⟨b1l, b1h⟩ b1 ∧ b0 ≤ b1

def boxValid (b0l b0h b1l b1h : ℤ) : Bool :=
  (bl_val ≤ b0l) && (b0l ≤ b0h) && (b0h ≤ b1h) &&
  (bl_val ≤ b1l) && (b1l ≤ b1h) && (b1h ≤ bh_val)

def clampBox (b0l b0h b1l b1h : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (b0l, min b0h b1h, max b1l b0l, b1h)

lemma mem_clampBox {b0l b0h b1l b1h : ℤ} {b0 b1 : ℝ}
    (h0 : InIV ⟨b0l, b0h⟩ b0) (h1 : InIV ⟨b1l, b1h⟩ b1) (hle : b0 ≤ b1) :
    InBox b0l (min b0h b1h) (max b1l b0l) b1h b0 b1 := by
  have hS := S_posR
  have hsle : (S_val : ℝ) * b0 ≤ (S_val : ℝ) * b1 := mul_le_mul_of_nonneg_left hle hS.le
  refine ⟨⟨h0.1, ?_⟩, ⟨?_, h1.2⟩, hle⟩
  · push_cast; exact le_min h0.2 (le_trans hsle h1.2)
  · push_cast; exact max_le h1.1 (le_trans h0.1 hsle)

def edgeOf (i j : Fin 5) : Option (Fin 10) :=
  match i, j with
  | 0, 1 => some 0 | 0, 2 => some 1 | 0, 3 => some 2 | 0, 4 => some 3
  | 1, 2 => some 4 | 1, 3 => some 5 | 1, 4 => some 6
  | 2, 3 => some 7 | 2, 4 => some 8 | 3, 4 => some 9
  | _, _ => none

lemma edgeOf_spec (i j : Fin 5) (hij : i < j) :
    ∃ e : Fin 10, edgeOf i j = some e ∧ edgeI1 e = i ∧ edgeI2 e = j := by
  fin_cases i <;> fin_cases j <;> simp_all [edgeOf, edgeI1, edgeI2]

lemma edgeOf_some {i j : Fin 5} {e : Fin 10} (h : edgeOf i j = some e) :
    edgeI1 e = i ∧ edgeI2 e = j := by
  fin_cases i <;> fin_cases j <;> simp [edgeOf] at h <;> subst h <;> simp [edgeI1, edgeI2]

def dirX (k : Fin 20) : Fin 5 :=
  ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4] k

def dirY (k : Fin 20) : Fin 5 :=
  ![1, 2, 3, 4, 0, 2, 3, 4, 0, 1, 3, 4, 0, 1, 2, 4, 0, 1, 2, 3] k

def dirOf (x y : Fin 5) : Option (Fin 20) :=
  match x, y with
  | 0, 1 => some 0  | 0, 2 => some 1  | 0, 3 => some 2  | 0, 4 => some 3
  | 1, 0 => some 4  | 1, 2 => some 5  | 1, 3 => some 6  | 1, 4 => some 7
  | 2, 0 => some 8  | 2, 1 => some 9  | 2, 3 => some 10 | 2, 4 => some 11
  | 3, 0 => some 12 | 3, 1 => some 13 | 3, 2 => some 14 | 3, 4 => some 15
  | 4, 0 => some 16 | 4, 1 => some 17 | 4, 2 => some 18 | 4, 3 => some 19
  | _, _ => none

lemma dirOf_spec (x y : Fin 5) (hxy : x ≠ y) :
    ∃ k : Fin 20, dirOf x y = some k ∧ dirX k = x ∧ dirY k = y := by
  fin_cases x <;> fin_cases y
  all_goals first
    | exact absurd rfl hxy
    | exact ⟨_, rfl, rfl, rfl⟩

-- Auxiliary bounds from boxValid / bl_val / bh_val
lemma bl_sq_gt_Q : sevenCut < ((bl_val : ℝ) / S_val) * ((bl_val : ℝ) / S_val) := by
  unfold sevenCut bl_val S_val; norm_num

lemma bl_posR : (0 : ℝ) < (bl_val : ℝ) / S_val := by
  unfold bl_val S_val; norm_num

lemma bh_lt_oneR : (bh_val : ℝ) / S_val < 1 := by
  unfold bh_val S_val; norm_num

lemma sqrt_one_sub_sq_pos {x : ℝ} (hx : |x| < 1) : 0 < Real.sqrt (1 - x ^ 2) := by
  apply Real.sqrt_pos.mpr
  have hx2 : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  linarith

lemma capPP_mono {bl0 bl1 b0 b1 : ℝ}
    (hbl0 : 0 ≤ bl0) (hbl1 : 0 ≤ bl1)
    (hb0 : bl0 ≤ b0) (hb1 : bl1 ≤ b1)
    (hb0' : b0 < 1) (hb1' : b1 < 1)
    (hq : sevenCut ≤ bl0 * bl1) :
    (sevenCut - b0 * b1) / (Real.sqrt (1 - b0 ^ 2) * Real.sqrt (1 - b1 ^ 2)) ≤
    (sevenCut - bl0 * bl1) / (Real.sqrt (1 - bl0 ^ 2) * Real.sqrt (1 - bl1 ^ 2)) := by
  have hb0_nn : 0 ≤ b0 := le_trans hbl0 hb0
  have hb1_nn : 0 ≤ b1 := le_trans hbl1 hb1
  have hr_b0 : 0 < Real.sqrt (1 - b0 ^ 2) := sqrt_one_sub_sq_pos (abs_lt.mpr ⟨by linarith, hb0'⟩)
  have hr_b1 : 0 < Real.sqrt (1 - b1 ^ 2) := sqrt_one_sub_sq_pos (abs_lt.mpr ⟨by linarith, hb1'⟩)
  have hbl0' : bl0 < 1 := lt_of_le_of_lt hb0 hb0'
  have hbl1' : bl1 < 1 := lt_of_le_of_lt hb1 hb1'
  have hr_bl0 : 0 < Real.sqrt (1 - bl0 ^ 2) := sqrt_one_sub_sq_pos (abs_lt.mpr ⟨by linarith, hbl0'⟩)
  have hr_bl1 : 0 < Real.sqrt (1 - bl1 ^ 2) := sqrt_one_sub_sq_pos (abs_lt.mpr ⟨by linarith, hbl1'⟩)
  have hr0_le : Real.sqrt (1 - b0 ^ 2) ≤ Real.sqrt (1 - bl0 ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hr1_le : Real.sqrt (1 - b1 ^ 2) ≤ Real.sqrt (1 - bl1 ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hprod_le : Real.sqrt (1 - b0 ^ 2) * Real.sqrt (1 - b1 ^ 2) ≤
      Real.sqrt (1 - bl0 ^ 2) * Real.sqrt (1 - bl1 ^ 2) :=
    mul_le_mul hr0_le hr1_le hr_b1.le hr_bl0.le
  have hnum_le : bl0 * bl1 - sevenCut ≤ b0 * b1 - sevenCut := by
    nlinarith [mul_le_mul hb0 hb1 hbl1 hb0_nn]
  have hnum_nn : 0 ≤ bl0 * bl1 - sevenCut := sub_nonneg.mpr hq
  have hd_pos : 0 < Real.sqrt (1 - b0 ^ 2) * Real.sqrt (1 - b1 ^ 2) := mul_pos hr_b0 hr_b1
  have hdiv : (bl0 * bl1 - sevenCut) / (Real.sqrt (1 - bl0 ^ 2) * Real.sqrt (1 - bl1 ^ 2)) ≤
      (b0 * b1 - sevenCut) / (Real.sqrt (1 - b0 ^ 2) * Real.sqrt (1 - b1 ^ 2)) :=
    div_le_div₀ (le_trans hnum_nn hnum_le) hnum_le hd_pos hprod_le
  linarith [show (sevenCut - b0 * b1) / (Real.sqrt (1 - b0 ^ 2) * Real.sqrt (1 - b1 ^ 2)) =
      -((b0 * b1 - sevenCut) / (Real.sqrt (1 - b0 ^ 2) * Real.sqrt (1 - b1 ^ 2))) by ring,
    show (sevenCut - bl0 * bl1) / (Real.sqrt (1 - bl0 ^ 2) * Real.sqrt (1 - bl1 ^ 2)) =
      -((bl0 * bl1 - sevenCut) / (Real.sqrt (1 - bl0 ^ 2) * Real.sqrt (1 - bl1 ^ 2))) by ring]

lemma capPF_mono {b bh : ℝ} (hb0 : 0 ≤ b) (hbh : b ≤ bh) (hbh1 : bh < 1) :
    sevenCut / Real.sqrt (1 - b ^ 2) ≤ sevenCut / Real.sqrt (1 - bh ^ 2) := by
  have hr_bh : 0 < Real.sqrt (1 - bh ^ 2) := sqrt_one_sub_sq_pos (abs_lt.mpr ⟨by linarith, hbh1⟩)
  have hr_le : Real.sqrt (1 - bh ^ 2) ≤ Real.sqrt (1 - b ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hq : 0 ≤ sevenCut := by unfold sevenCut; norm_num
  exact div_le_div_of_nonneg_left hq hr_bh hr_le

-- Interval pair helper for P / F slots
def slotIV (oi : Fin 2) (b0IV b1IV : IV) (i : Fin 5) : IV :=
  match orderPIdx oi i with
  | none => ivC 0
  | some 0 => b0IV
  | some 1 => b1IV

lemma inIV_slot (oi : Fin 2) {b0IV b1IV : IV} {b0 b1 : ℝ}
    (h0 : InIV b0IV b0) (h1 : InIV b1IV b1) (i : Fin 5) :
    InIV (slotIV oi b0IV b1IV i) (orderB oi b0 b1 i) := by
  unfold slotIV orderB
  rcases hidx : orderPIdx oi i with _ | p
  · exact inIV_c 0 0 (mul_zero _)
  · fin_cases p
    · exact h0
    · exact h1

lemma orderPIdx_isP (oi : Fin 2) (i : Fin 5) :
    (orderPIdx oi i).isSome = isP oi i := by
  fin_cases oi <;> fin_cases i <;> rfl

lemma orderPIdx_ne {oi : Fin 2} {i j : Fin 5} (hij : i ≠ j) {p : Fin 2}
    (hi : orderPIdx oi i = some p) (hj : orderPIdx oi j = some p) : False := by
  revert oi i j p hij hi hj; decide

lemma inIV_rSlot (oi : Fin 2) {b0IV b1IV : IV} {b0 b1 : ℝ}
    (h0 : InIV b0IV b0) (h1 : InIV b1IV b1)
    (hb0 : |b0| ≤ 1) (hb1 : |b1| ≤ 1) (i : Fin 5) :
    InIV (ivSqrt (ivSub ivOne (ivSq (slotIV oi b0IV b1IV i))))
      (Real.sqrt (1 - (orderB oi b0 b1 i) ^ 2)) := by
  have hb := inIV_slot oi h0 h1 i
  have hbsq : 0 ≤ 1 - (orderB oi b0 b1 i) ^ 2 := by
    unfold orderB
    rcases orderPIdx oi i with _ | p
    · norm_num
    · fin_cases p
      · rw [← sq_abs b0] at *; nlinarith [abs_nonneg b0]
      · rw [← sq_abs b1] at *; nlinarith [abs_nonneg b1]
  have hsub := inIV_sub inIV_one (inIV_sq hb)
  rw [← sq] at hsub
  exact inIV_sqrt hsub hbsq

def capEdge (oi : Fin 2) (b0l b0h b1l b1h : ℤ) (e : Fin 10) : IV × Bool :=
  let i := edgeI1 e; let j := edgeI2 e
  match orderPIdx oi i, orderPIdx oi j with
  | some p1, some p2 =>
    let bi := if p1 = 0 then ⟨b0l, b0l⟩ else ⟨b1l, b1l⟩
    let bj := if p2 = 0 then ⟨b0l, b0l⟩ else ⟨b1l, b1l⟩
    let ri := ivSqrt (ivSub ivOne (ivSq bi))
    let rj := ivSqrt (ivSub ivOne (ivSq bj))
    let den := ivMul ri rj
    (ivDivPos (ivSub Q_IV (ivMul bi bj)) den, 0 < den.l)
  | some p1, none =>
    let bi := if p1 = 0 then ⟨b0h, b0h⟩ else ⟨b1h, b1h⟩
    let ri := ivSqrt (ivSub ivOne (ivSq bi))
    (ivDivPos Q_IV ri, 0 < ri.l)
  | none, some p2 =>
    let bj := if p2 = 0 then ⟨b0h, b0h⟩ else ⟨b1h, b1h⟩
    let rj := ivSqrt (ivSub ivOne (ivSq bj))
    (ivDivPos Q_IV rj, 0 < rj.l)
  | none, none => (Q_IV, true)

lemma orderB_bounds_of_valid {b0l b0h b1l b1h : ℤ} {b0 b1 : ℝ}
    (hbv : boxValid b0l b0h b1l b1h = true) (hin : InBox b0l b0h b1l b1h b0 b1) :
    (bl_val : ℝ) / S_val ≤ b0 ∧ b0 < 1 ∧ (bl_val : ℝ) / S_val ≤ b1 ∧ b1 < 1 := by
  unfold boxValid at hbv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbv
  rcases hbv with ⟨⟨⟨⟨⟨hbl0, h0lh⟩, _⟩, hbl1⟩, h1lh⟩, hbh1⟩
  have hS := S_posR
  have hb0_lo : (bl_val : ℝ) ≤ (S_val : ℝ) * b0 := le_trans (by exact_mod_cast hbl0) hin.1.1
  have hb1_lo : (bl_val : ℝ) ≤ (S_val : ℝ) * b1 := le_trans (by exact_mod_cast hbl1) hin.2.1.1
  have hb1_hi : (S_val : ℝ) * b1 ≤ (bh_val : ℝ) := le_trans hin.2.1.2 (by exact_mod_cast hbh1)
  have hb0_hi : (S_val : ℝ) * b0 ≤ (bh_val : ℝ) := le_trans (mul_le_mul_of_nonneg_left hin.2.2 hS.le) hb1_hi
  refine ⟨(div_le_iff₀ hS).mpr (by linarith), ?_, (div_le_iff₀ hS).mpr (by linarith), ?_⟩
  · have : b0 ≤ (bh_val : ℝ) / S_val := (le_div_iff₀ hS).mpr (by linarith)
    linarith [bh_lt_oneR]
  · have : b1 ≤ (bh_val : ℝ) / S_val := (le_div_iff₀ hS).mpr (by linarith)
    linarith [bh_lt_oneR]

lemma capEdge_sound {oi : Fin 2} {b0l b0h b1l b1h : ℤ} {b0 b1 : ℝ} {φ : Fin 5 → ℝ} {e : Fin 10}
    (hbv : boxValid b0l b0h b1l b1h = true) (hok : (capEdge oi b0l b0h b1l b1h e).2 = true)
    (hin : InBox b0l b0h b1l b1h b0 b1) (hvc : ValidMirrorConfig oi b0 b1 φ) :
    (S_val : ℝ) * Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) ≤
      ((capEdge oi b0l b0h b1l b1h e).1.h : ℝ) := by
  have hS := S_posR
  have hbds := orderB_bounds_of_valid hbv hin
  have hbv' := hbv
  unfold boxValid at hbv'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbv'
  rcases hbv' with ⟨⟨⟨⟨⟨hbl0Z, h0lhZ⟩, _⟩, hbl1Z⟩, h1lhZ⟩, hbh1Z⟩
  have hcap := hvc.2.2.2.2.2.2 e
  dsimp only at hcap
  have hcos_b0 : 0 < Real.sqrt (1 - b0 ^ 2) := sqrt_one_sub_sq_pos (abs_lt.mpr ⟨by linarith [bl_posR, hbds.1], hbds.2.1⟩)
  have hcos_b1 : 0 < Real.sqrt (1 - b1 ^ 2) := sqrt_one_sub_sq_pos (abs_lt.mpr ⟨by linarith [bl_posR, hbds.2.2.1], hbds.2.2.2⟩)
  have hcos_bl0 : (bl_val : ℝ) / S_val ≤ (b0l : ℝ) / S_val := div_le_div_of_nonneg_right (by exact_mod_cast hbl0Z) hS.le
  have hcos_bl1 : (bl_val : ℝ) / S_val ≤ (b1l : ℝ) / S_val := div_le_div_of_nonneg_right (by exact_mod_cast hbl1Z) hS.le
  have h0l_le : (b0l : ℝ) / S_val ≤ b0 := (div_le_iff₀ hS).mpr (by linarith [hin.1.1])
  have h1l_le : (b1l : ℝ) / S_val ≤ b1 := (div_le_iff₀ hS).mpr (by linarith [hin.2.1.1])
  have hb0_uh : b0 ≤ (b0h : ℝ) / S_val := (le_div_iff₀ hS).mpr (by linarith [hin.1.2])
  have hb1_uh : b1 ≤ (b1h : ℝ) / S_val := (le_div_iff₀ hS).mpr (by linarith [hin.2.1.2])
  have hb0h_lt : (b0h : ℝ) / S_val < 1 := by
    have : (b0h : ℝ) ≤ (bh_val : ℝ) := by
      have : b0h ≤ b1h := by unfold boxValid at hbv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbv; exact hbv.1.1.1.2
      exact_mod_cast le_trans this hbh1Z
    linarith [div_le_div_of_nonneg_right this hS.le, bh_lt_oneR]
  have hb1h_lt : (b1h : ℝ) / S_val < 1 := by
    have : (b1h : ℝ) ≤ (bh_val : ℝ) := by exact_mod_cast hbh1Z
    linarith [div_le_div_of_nonneg_right this hS.le, bh_lt_oneR]
  unfold capEdge at hok ⊢
  dsimp only at hok ⊢
  rcases hpi : orderPIdx oi (edgeI1 e) with _ | p1 <;> rcases hpj : orderPIdx oi (edgeI2 e) with _ | p2
  · simp only [hpi, hpj] at hok ⊢
    have hb_eq0 : orderB oi b0 b1 (edgeI1 e) = 0 := by unfold orderB; rw [hpi]
    have hb_eq1 : orderB oi b0 b1 (edgeI2 e) = 0 := by unfold orderB; rw [hpj]
    rw [hb_eq0, hb_eq1] at hcap
    have hcos_le : Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) ≤ sevenCut := by
      simpa using hcap
    exact le_trans (mul_le_mul_of_nonneg_left hcos_le hS.le) inIV_Q.2
  · simp only [hpi, hpj] at hok ⊢
    have hb_eq0 : orderB oi b0 b1 (edgeI1 e) = 0 := by unfold orderB; rw [hpi]
    fin_cases p2
    · dsimp only at hok ⊢
      have hb_eq1 : orderB oi b0 b1 (edgeI2 e) = b0 := by unfold orderB; rw [hpj]
      rw [hb_eq0, hb_eq1] at hcap
      have hcos_le : Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) ≤ sevenCut / Real.sqrt (1 - b0 ^ 2) := by
        rw [le_div_iff₀ hcos_b0]; simpa [mul_comm] using hcap
      have hmono := capPF_mono (le_trans bl_posR.le hbds.1) hb0_uh hb0h_lt
      have hiv_b : InIV ⟨b0h, b0h⟩ ((b0h : ℝ) / S_val) := inIV_c _ _ (by field_simp [hS.ne'])
      have hiv_r : InIV (ivSqrt (ivSub ivOne (ivSq ⟨b0h, b0h⟩))) (Real.sqrt (1 - ((b0h : ℝ) / S_val) ^ 2)) :=
        inIV_sqrt (by simpa [sq] using inIV_sub inIV_one (inIV_sq hiv_b)) (by nlinarith [bl_posR, h0l_le, hb0_uh, hb0h_lt])
      have hdiv := inIV_divPos inIV_Q hiv_r (by simpa using hok)
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans hcos_le hmono) hS.le) hdiv.2
    · dsimp only at hok ⊢
      have hb_eq1 : orderB oi b0 b1 (edgeI2 e) = b1 := by unfold orderB; rw [hpj]
      rw [hb_eq0, hb_eq1] at hcap
      have hcos_le : Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) ≤ sevenCut / Real.sqrt (1 - b1 ^ 2) := by
        rw [le_div_iff₀ hcos_b1]; simpa [mul_comm] using hcap
      have hmono := capPF_mono (le_trans bl_posR.le hbds.2.2.1) hb1_uh hb1h_lt
      have hiv_b : InIV ⟨b1h, b1h⟩ ((b1h : ℝ) / S_val) := inIV_c _ _ (by field_simp [hS.ne'])
      have hiv_r : InIV (ivSqrt (ivSub ivOne (ivSq ⟨b1h, b1h⟩))) (Real.sqrt (1 - ((b1h : ℝ) / S_val) ^ 2)) :=
        inIV_sqrt (by simpa [sq] using inIV_sub inIV_one (inIV_sq hiv_b)) (by nlinarith [bl_posR, h1l_le, hb1_uh, hb1h_lt])
      have hdiv := inIV_divPos inIV_Q hiv_r (by simpa using hok)
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans hcos_le hmono) hS.le) hdiv.2
  · simp only [hpi, hpj] at hok ⊢
    have hb_eq1 : orderB oi b0 b1 (edgeI2 e) = 0 := by unfold orderB; rw [hpj]
    fin_cases p1
    · dsimp only at hok ⊢
      have hb_eq0 : orderB oi b0 b1 (edgeI1 e) = b0 := by unfold orderB; rw [hpi]
      rw [hb_eq0, hb_eq1] at hcap
      have hcos_le : Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) ≤ sevenCut / Real.sqrt (1 - b0 ^ 2) := by
        rw [le_div_iff₀ hcos_b0]; simpa [mul_comm] using hcap
      have hmono := capPF_mono (le_trans bl_posR.le hbds.1) hb0_uh hb0h_lt
      have hiv_b : InIV ⟨b0h, b0h⟩ ((b0h : ℝ) / S_val) := inIV_c _ _ (by field_simp [hS.ne'])
      have hiv_r : InIV (ivSqrt (ivSub ivOne (ivSq ⟨b0h, b0h⟩))) (Real.sqrt (1 - ((b0h : ℝ) / S_val) ^ 2)) :=
        inIV_sqrt (by simpa [sq] using inIV_sub inIV_one (inIV_sq hiv_b)) (by nlinarith [bl_posR, h0l_le, hb0_uh, hb0h_lt])
      have hdiv := inIV_divPos inIV_Q hiv_r (by simpa using hok)
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans hcos_le hmono) hS.le) hdiv.2
    · dsimp only at hok ⊢
      have hb_eq0 : orderB oi b0 b1 (edgeI1 e) = b1 := by unfold orderB; rw [hpi]
      rw [hb_eq0, hb_eq1] at hcap
      have hcos_le : Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) ≤ sevenCut / Real.sqrt (1 - b1 ^ 2) := by
        rw [le_div_iff₀ hcos_b1]; simpa [mul_comm] using hcap
      have hmono := capPF_mono (le_trans bl_posR.le hbds.2.2.1) hb1_uh hb1h_lt
      have hiv_b : InIV ⟨b1h, b1h⟩ ((b1h : ℝ) / S_val) := inIV_c _ _ (by field_simp [hS.ne'])
      have hiv_r : InIV (ivSqrt (ivSub ivOne (ivSq ⟨b1h, b1h⟩))) (Real.sqrt (1 - ((b1h : ℝ) / S_val) ^ 2)) :=
        inIV_sqrt (by simpa [sq] using inIV_sub inIV_one (inIV_sq hiv_b)) (by nlinarith [bl_posR, h1l_le, hb1_uh, hb1h_lt])
      have hdiv := inIV_divPos inIV_Q hiv_r (by simpa using hok)
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans hcos_le hmono) hS.le) hdiv.2
  · simp only [hpi, hpj] at hok ⊢
    have hpne : p1 ≠ p2 := fun heq => by
      apply orderPIdx_ne (i := edgeI1 e) (j := edgeI2 e)
      · exact (by fin_cases e <;> decide : edgeI1 e ≠ edgeI2 e)
      · exact hpi
      · cases heq; exact hpj
    have hq_bl : sevenCut ≤ ((bl_val : ℝ) / S_val) * ((bl_val : ℝ) / S_val) := le_of_lt bl_sq_gt_Q
    fin_cases p1 <;> fin_cases p2
    · exact absurd rfl hpne
    · dsimp only at hok ⊢
      have hb_eq0 : orderB oi b0 b1 (edgeI1 e) = b0 := by unfold orderB; rw [hpi]
      have hb_eq1 : orderB oi b0 b1 (edgeI2 e) = b1 := by unfold orderB; rw [hpj]
      rw [hb_eq0, hb_eq1] at hcap
      have hcos_le : Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) ≤ (sevenCut - b0 * b1) / (Real.sqrt (1 - b0 ^ 2) * Real.sqrt (1 - b1 ^ 2)) := by
        rw [le_div_iff₀ (mul_pos hcos_b0 hcos_b1)]; linarith
      have hbl_prod : sevenCut ≤ ((b0l : ℝ) / S_val) * ((b1l : ℝ) / S_val) :=
        le_trans hq_bl (mul_le_mul hcos_bl0 hcos_bl1 bl_posR.le (le_trans bl_posR.le hcos_bl0))
      have hmono := capPP_mono (le_trans bl_posR.le hcos_bl0) (le_trans bl_posR.le hcos_bl1)
        h0l_le h1l_le hbds.2.1 hbds.2.2.2 hbl_prod
      have hi_iv : InIV ⟨b0l, b0l⟩ ((b0l : ℝ) / S_val) := inIV_c _ _ (by field_simp [hS.ne'])
      have hj_iv : InIV ⟨b1l, b1l⟩ ((b1l : ℝ) / S_val) := inIV_c _ _ (by field_simp [hS.ne'])
      have hri_iv : InIV (ivSqrt (ivSub ivOne (ivSq ⟨b0l, b0l⟩))) (Real.sqrt (1 - ((b0l : ℝ) / S_val) ^ 2)) :=
        inIV_sqrt (by simpa [sq] using inIV_sub inIV_one (inIV_sq hi_iv)) (by nlinarith [bl_posR, hcos_bl0, h0l_le, hbds.2.1])
      have hrj_iv : InIV (ivSqrt (ivSub ivOne (ivSq ⟨b1l, b1l⟩))) (Real.sqrt (1 - ((b1l : ℝ) / S_val) ^ 2)) :=
        inIV_sqrt (by simpa [sq] using inIV_sub inIV_one (inIV_sq hj_iv)) (by nlinarith [bl_posR, hcos_bl1, h1l_le, hbds.2.2.2])
      have hdiv := inIV_divPos (inIV_sub inIV_Q (inIV_mul hi_iv hj_iv)) (inIV_mul hri_iv hrj_iv) (by simpa using hok)
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans hcos_le hmono) hS.le) hdiv.2
    · dsimp only at hok ⊢
      have hb_eq0 : orderB oi b0 b1 (edgeI1 e) = b1 := by unfold orderB; rw [hpi]
      have hb_eq1 : orderB oi b0 b1 (edgeI2 e) = b0 := by unfold orderB; rw [hpj]
      rw [hb_eq0, hb_eq1] at hcap
      have hcos_le : Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) ≤ (sevenCut - b1 * b0) / (Real.sqrt (1 - b1 ^ 2) * Real.sqrt (1 - b0 ^ 2)) := by
        rw [le_div_iff₀ (mul_pos hcos_b1 hcos_b0)]; linarith
      have hbl_prod : sevenCut ≤ ((b1l : ℝ) / S_val) * ((b0l : ℝ) / S_val) :=
        le_trans hq_bl (mul_le_mul hcos_bl1 hcos_bl0 bl_posR.le (le_trans bl_posR.le hcos_bl1))
      have hmono := capPP_mono (le_trans bl_posR.le hcos_bl1) (le_trans bl_posR.le hcos_bl0)
        h1l_le h0l_le hbds.2.2.2 hbds.2.1 hbl_prod
      have hi_iv : InIV ⟨b1l, b1l⟩ ((b1l : ℝ) / S_val) := inIV_c _ _ (by field_simp [hS.ne'])
      have hj_iv : InIV ⟨b0l, b0l⟩ ((b0l : ℝ) / S_val) := inIV_c _ _ (by field_simp [hS.ne'])
      have hri_iv : InIV (ivSqrt (ivSub ivOne (ivSq ⟨b1l, b1l⟩))) (Real.sqrt (1 - ((b1l : ℝ) / S_val) ^ 2)) :=
        inIV_sqrt (by simpa [sq] using inIV_sub inIV_one (inIV_sq hi_iv)) (by nlinarith [bl_posR, hcos_bl1, h1l_le, hbds.2.2.2])
      have hrj_iv : InIV (ivSqrt (ivSub ivOne (ivSq ⟨b0l, b0l⟩))) (Real.sqrt (1 - ((b0l : ℝ) / S_val) ^ 2)) :=
        inIV_sqrt (by simpa [sq] using inIV_sub inIV_one (inIV_sq hj_iv)) (by nlinarith [bl_posR, hcos_bl0, h0l_le, hbds.2.1])
      have hdiv := inIV_divPos (inIV_sub inIV_Q (inIV_mul hi_iv hj_iv)) (inIV_mul hri_iv hrj_iv) (by simpa using hok)
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans hcos_le hmono) hS.le) hdiv.2
    · exact absurd rfl hpne

-- Cap1 & CapCyc Leaf Checkers
def checkCap1 (oi : Fin 2) (b0l b0h b1l b1h : ℤ) (ci cj : Fin 5) : Bool :=
  boxValid b0l b0h b1l b1h &&
  match edgeOf ci cj with
  | none => false
  | some e =>
    let r := capEdge oi b0l b0h b1l b1h e
    r.2 && (r.1.h < -S_val)

lemma checkCap1_sound {oi : Fin 2} {b0l b0h b1l b1h : ℤ} {ci cj : Fin 5}
    {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hchk : checkCap1 oi b0l b0h b1l b1h ci cj = true)
    (hin : InBox b0l b0h b1l b1h b0 b1) (hvc : ValidMirrorConfig oi b0 b1 φ) : False := by
  unfold checkCap1 at hchk
  cases he : edgeOf ci cj with
  | none => rw [he] at hchk; simp at hchk
  | some e =>
    rw [he] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hbv, ⟨hok, hlt⟩⟩
    have hcos := capEdge_sound hbv hok hin hvc
    have hltR : ((capEdge oi b0l b0h b1l b1h e).1.h : ℝ) < (-S_val : ℝ) := by exact_mod_cast hlt
    have hneg1 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e)))) S_posR.le
    linarith

def checkEdgeA (oi : Fin 2) (b0l b0h b1l b1h : ℤ) (e : Fin 10) (ae : ℤ) : Bool :=
  (0 ≤ ae) && (ae ≤ S_val) &&
  let r := capEdge oi b0l b0h b1l b1h e
  r.2 && (r.1.h < (cp_pt ae).l)

lemma cos_lt_cos_diff_bounds {α δ : ℝ}
    (ha0 : 0 ≤ α) (ha1 : α ≤ 1) (hd0 : 0 ≤ δ) (hd2 : δ ≤ 2)
    (hcos : Real.cos (Real.pi * δ) < Real.cos (Real.pi * α)) :
    α ≤ δ ∧ δ ≤ 2 - α := by
  have hpi := Real.pi_pos
  have haI : Real.pi * α ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg hpi.le ha0, by nlinarith⟩
  rcases le_or_gt δ 1 with hd1 | hd1
  · have hdI : Real.pi * δ ∈ Set.Icc 0 Real.pi := ⟨mul_nonneg hpi.le hd0, by nlinarith⟩
    have hlt : Real.pi * α < Real.pi * δ := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq] at hcos; exact lt_irrefl _ hcos
      · exact absurd (Real.strictAntiOn_cos hdI haI hlt') (not_lt.mpr hcos.le)
    have hlt' : α < δ := lt_of_mul_lt_mul_left hlt hpi.le
    exact ⟨hlt'.le, by linarith⟩
  · have hd2I : Real.pi * (2 - δ) ∈ Set.Icc 0 Real.pi :=
      ⟨mul_nonneg hpi.le (by linarith), by nlinarith⟩
    have hcos_eq : Real.cos (Real.pi * (2 - δ)) = Real.cos (Real.pi * δ) := by
      rw [show Real.pi * (2 - δ) = 2 * Real.pi - Real.pi * δ by ring, Real.cos_two_pi_sub]
    rw [← hcos_eq] at hcos
    have hlt : Real.pi * α < Real.pi * (2 - δ) := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq] at hcos; exact lt_irrefl _ hcos
      · exact absurd (Real.strictAntiOn_cos hd2I haI hlt') (not_lt.mpr hcos.le)
    have hlt' : α < 2 - δ := lt_of_mul_lt_mul_left hlt hpi.le
    exact ⟨by linarith, by linarith⟩

lemma checkEdgeA_sound {oi : Fin 2} {b0l b0h b1l b1h : ℤ} {e : Fin 10} {ae : ℤ}
    {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hbv : boxValid b0l b0h b1l b1h = true)
    (hchk : checkEdgeA oi b0l b0h b1l b1h e ae = true)
    (hin : InBox b0l b0h b1l b1h b0 b1) (hvc : ValidMirrorConfig oi b0 b1 φ) :
    (S_val : ℝ) * (φ (edgeI2 e) - φ (edgeI1 e)) ≤ ((2 * S_val - ae : ℤ) : ℝ) ∧
    (S_val : ℝ) * (φ (edgeI1 e) - φ (edgeI2 e)) ≤ ((-ae : ℤ) : ℝ) := by
  have hS := S_posR
  unfold checkEdgeA at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨ha0, haS⟩, ⟨hok, hlt⟩⟩
  have hcos := capEdge_sound hbv hok hin hvc
  have hcp := inIV_cp_pt ae
  have hltR : ((capEdge oi b0l b0h b1l b1h e).1.h : ℝ) < ((cp_pt ae).l : ℝ) := by exact_mod_cast hlt
  have hcos_lt : Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) <
      Real.cos (Real.pi * ((ae : ℝ) / S_val)) := by
    have : (S_val : ℝ) * Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) <
        (S_val : ℝ) * Real.cos (Real.pi * ((ae : ℝ) / S_val)) := by linarith [hcp.1]
    exact lt_of_mul_lt_mul_left this hS.le
  have hij : edgeI1 e < edgeI2 e := by fin_cases e <;> decide
  have hd0 : 0 ≤ φ (edgeI2 e) - φ (edgeI1 e) := sub_nonneg.mpr (hvc.2.2.2.2.1 hij.le)
  have hd2 : φ (edgeI2 e) - φ (edgeI1 e) ≤ 2 := by
    have h0 : 0 ≤ φ (edgeI1 e) := hvc.2.2.2.1 ▸ hvc.2.2.2.2.1 (Fin.zero_le _)
    have h4 : φ (edgeI2 e) ≤ 2 := le_trans (hvc.2.2.2.2.1 (Fin.le_last _)) hvc.2.2.2.2.2.1
    linarith
  have ha0R : 0 ≤ (ae : ℝ) / S_val := div_nonneg (by exact_mod_cast ha0) hS.le
  have ha1R : (ae : ℝ) / S_val ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast haS)
  have hbd := cos_lt_cos_diff_bounds ha0R ha1R hd0 hd2 hcos_lt
  have haeq : (S_val : ℝ) * ((ae : ℝ) / S_val) = (ae : ℝ) := by field_simp [hS.ne']
  constructor
  · have := mul_le_mul_of_nonneg_left hbd.2 hS.le
    push_cast; linarith
  · have := mul_le_mul_of_nonneg_left hbd.1 hS.le
    push_cast; linarith

def edgeD0 (aVec : Fin 10 → ℤ) (u v : Fin 5) : ℤ :=
  match edgeOf u v with
  | some e => 2 * S_val - aVec e
  | none => match edgeOf v u with
    | some e => -aVec e
    | none => 0

lemma edgeD0_of_edges {aVec : Fin 10 → ℤ} {φ : Fin 5 → ℝ}
    (hedge : ∀ e : Fin 10,
      (S_val : ℝ) * (φ (edgeI2 e) - φ (edgeI1 e)) ≤ ((2 * S_val - aVec e : ℤ) : ℝ) ∧
      (S_val : ℝ) * (φ (edgeI1 e) - φ (edgeI2 e)) ≤ ((-aVec e : ℤ) : ℝ))
    (u v : Fin 5) : (S_val : ℝ) * (φ v - φ u) ≤ (edgeD0 aVec u v : ℝ) := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rcases edgeOf_spec u v huv with ⟨e, he, rfl, rfl⟩
    unfold edgeD0; rw [he]
    exact (hedge e).1
  · simp [edgeD0, edgeOf]
  · rcases edgeOf_spec v u hvu with ⟨e, he, rfl, rfl⟩
    have hnone : edgeOf (edgeI2 e) (edgeI1 e) = none := by
      fin_cases e <;> decide
    unfold edgeD0; rw [hnone, he]
    exact (hedge e).2

lemma edgeD0_sound {oi : Fin 2} {b0l b0h b1l b1h : ℤ} {aVec : Fin 10 → ℤ}
    {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hbv : boxValid b0l b0h b1l b1h = true)
    (hall : (List.finRange 10).all (fun e => checkEdgeA oi b0l b0h b1l b1h e (aVec e)) = true)
    (hin : InBox b0l b0h b1l b1h b0 b1) (hvc : ValidMirrorConfig oi b0 b1 φ)
    (u v : Fin 5) : (S_val : ℝ) * (φ v - φ u) ≤ (edgeD0 aVec u v : ℝ) :=
  edgeD0_of_edges (fun e => checkEdgeA_sound hbv ((List.all_eq_true.mp hall) e (List.mem_finRange e)) hin hvc) u v

def walkSumD0 (aVec : Fin 10 → ℤ) : List (Fin 5) → ℤ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => edgeD0 aVec u v + walkSumD0 aVec (v :: rest)

lemma walkSumD0_of_edges {aVec : Fin 10 → ℤ} {φ : Fin 5 → ℝ}
    (hedge : ∀ e : Fin 10,
      (S_val : ℝ) * (φ (edgeI2 e) - φ (edgeI1 e)) ≤ ((2 * S_val - aVec e : ℤ) : ℝ) ∧
      (S_val : ℝ) * (φ (edgeI1 e) - φ (edgeI2 e)) ≤ ((-aVec e : ℤ) : ℝ)) :
    ∀ (u : Fin 5) (xs : List (Fin 5)),
      (S_val : ℝ) * (φ ((u :: xs).getLast (List.cons_ne_nil u xs)) - φ u) ≤ (walkSumD0 aVec (u :: xs) : ℝ) := by
  intro u xs
  induction xs generalizing u with
  | nil => simp [walkSumD0]
  | cons v rest ih =>
    have hed := edgeD0_of_edges hedge u v
    have htail := ih v
    have hgl : (u :: v :: rest).getLast (List.cons_ne_nil u (v :: rest)) =
        (v :: rest).getLast (List.cons_ne_nil v rest) := by rfl
    rw [hgl]
    unfold walkSumD0; push_cast; linarith

lemma walkSumD0_sound {oi : Fin 2} {b0l b0h b1l b1h : ℤ} {aVec : Fin 10 → ℤ}
    {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hbv : boxValid b0l b0h b1l b1h = true)
    (hall : (List.finRange 10).all (fun e => checkEdgeA oi b0l b0h b1l b1h e (aVec e)) = true)
    (hin : InBox b0l b0h b1l b1h b0 b1) (hvc : ValidMirrorConfig oi b0 b1 φ) :
    ∀ (u : Fin 5) (xs : List (Fin 5)),
      (S_val : ℝ) * (φ ((u :: xs).getLast (List.cons_ne_nil u xs)) - φ u) ≤ (walkSumD0 aVec (u :: xs) : ℝ) :=
  walkSumD0_of_edges (fun e => checkEdgeA_sound hbv ((List.all_eq_true.mp hall) e (List.mem_finRange e)) hin hvc)

def checkCapCyc (oi : Fin 2) (b0l b0h b1l b1h : ℤ) (cyc : List (Fin 5)) (aVec : Fin 10 → ℤ) : Bool :=
  boxValid b0l b0h b1l b1h &&
  (List.finRange 10).all (fun e => checkEdgeA oi b0l b0h b1l b1h e (aVec e)) &&
  match cyc with
  | u :: v :: rest => ((u :: v :: rest).getLast (List.cons_ne_nil u (v :: rest)) == u) && (walkSumD0 aVec cyc < 0)
  | _ => false

lemma checkCapCyc_sound {oi : Fin 2} {b0l b0h b1l b1h : ℤ} {cyc : List (Fin 5)} {aVec : Fin 10 → ℤ}
    {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hchk : checkCapCyc oi b0l b0h b1l b1h cyc aVec = true)
    (hin : InBox b0l b0h b1l b1h b0 b1) (hvc : ValidMirrorConfig oi b0 b1 φ) : False := by
  unfold checkCapCyc at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hbv, hall⟩, hrest⟩
  cases cyc with
  | nil => simp at hrest
  | cons u xs =>
    cases xs with
    | nil => simp at hrest
    | cons v rest =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrest
      rcases hrest with ⟨hlast, hneg⟩
      have hws := walkSumD0_sound hbv hall hin hvc u (v :: rest)
      rw [hlast, sub_self, mul_zero] at hws
      have hnegR : (walkSumD0 aVec (u :: v :: rest) : ℝ) < 0 := by exact_mod_cast hneg
      linarith

-- Analytic Calculus Building Blocks for Tangential Leaves (k = 4)
lemma two_var_mvt {F g0 g1 : ℝ → ℝ → ℝ} {l0 h0 l1 h1 b0 b1 bc0 bc1 : ℝ}
    {G0 G1 : IV}
    (hb0 : b0 ∈ Set.Icc l0 h0) (hbc0 : bc0 ∈ Set.Icc l0 h0)
    (hb1 : b1 ∈ Set.Icc l1 h1) (hbc1 : bc1 ∈ Set.Icc l1 h1)
    (hd0 : ∀ y ∈ Set.Icc l1 h1, ∀ t ∈ Set.Icc l0 h0, HasDerivAt (fun x => F x y) (g0 t y) t)
    (hd1 : ∀ x ∈ Set.Icc l0 h0, ∀ t ∈ Set.Icc l1 h1, HasDerivAt (fun y => F x y) (g1 x t) t)
    (hIV0 : ∀ x ∈ Set.Icc l0 h0, ∀ y ∈ Set.Icc l1 h1, InIV G0 (g0 x y))
    (hIV1 : ∀ x ∈ Set.Icc l0 h0, ∀ y ∈ Set.Icc l1 h1, InIV G1 (g1 x y)) :
    ∃ d0 d1 : ℝ, F b0 b1 - F bc0 bc1 = d0 * (b0 - bc0) + d1 * (b1 - bc1) ∧
      InIV G0 d0 ∧ InIV G1 d1 := by
  have hx : ∃ d0 : ℝ, F b0 b1 - F bc0 b1 = d0 * (b0 - bc0) ∧ InIV G0 d0 := by
    rcases lt_trichotomy bc0 b0 with hlt | heq | hgt
    · have hsub : Set.Icc bc0 b0 ⊆ Set.Icc l0 h0 := fun t ht => ⟨le_trans hbc0.1 ht.1, le_trans ht.2 hb0.2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => F x b1) (fun x => g0 x b1) hlt
        (fun t ht => (hd0 b1 hb1 t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => hd0 b1 hb1 t (hsub (Set.Ioo_subset_Icc_self ht)))
      refine ⟨g0 ξ b1, ?_, hIV0 ξ (hsub (Set.Ioo_subset_Icc_self hξ)) b1 hb1⟩
      have hne : b0 - bc0 ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [hslope]; field_simp [hne]
    · subst heq; refine ⟨g0 bc0 b1, by ring, hIV0 bc0 hbc0 b1 hb1⟩
    · have hsub : Set.Icc b0 bc0 ⊆ Set.Icc l0 h0 := fun t ht => ⟨le_trans hb0.1 ht.1, le_trans ht.2 hbc0.2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => F x b1) (fun x => g0 x b1) hgt
        (fun t ht => (hd0 b1 hb1 t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => hd0 b1 hb1 t (hsub (Set.Ioo_subset_Icc_self ht)))
      refine ⟨g0 ξ b1, ?_, hIV0 ξ (hsub (Set.Ioo_subset_Icc_self hξ)) b1 hb1⟩
      have hne : bc0 - b0 ≠ 0 := sub_ne_zero.mpr hgt.ne'
      rw [hslope]; field_simp [hne]; ring
  have hy : ∃ d1 : ℝ, F bc0 b1 - F bc0 bc1 = d1 * (b1 - bc1) ∧ InIV G1 d1 := by
    rcases lt_trichotomy bc1 b1 with hlt | heq | hgt
    · have hsub : Set.Icc bc1 b1 ⊆ Set.Icc l1 h1 := fun t ht => ⟨le_trans hbc1.1 ht.1, le_trans ht.2 hb1.2⟩
      obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun y => F bc0 y) (fun y => g1 bc0 y) hlt
        (fun t ht => (hd1 bc0 hbc0 t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => hd1 bc0 hbc0 t (hsub (Set.Ioo_subset_Icc_self ht)))
      refine ⟨g1 bc0 η, ?_, hIV1 bc0 hbc0 η (hsub (Set.Ioo_subset_Icc_self hη))⟩
      have hne : b1 - bc1 ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [hslope]; field_simp [hne]
    · subst heq; refine ⟨g1 bc0 bc1, by ring, hIV1 bc0 hbc0 bc1 hbc1⟩
    · have hsub : Set.Icc b1 bc1 ⊆ Set.Icc l1 h1 := fun t ht => ⟨le_trans hb1.1 ht.1, le_trans ht.2 hbc1.2⟩
      obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun y => F bc0 y) (fun y => g1 bc0 y) hgt
        (fun t ht => (hd1 bc0 hbc0 t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => hd1 bc0 hbc0 t (hsub (Set.Ioo_subset_Icc_self ht)))
      refine ⟨g1 bc0 η, ?_, hIV1 bc0 hbc0 η (hsub (Set.Ioo_subset_Icc_self hη))⟩
      have hne : bc1 - b1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
      rw [hslope]; field_simp [hne]; ring
  rcases hx with ⟨d0, hx_eq, hIV0'⟩
  rcases hy with ⟨d1, hy_eq, hIV1'⟩
  exact ⟨d0, d1, by linarith, hIV0', hIV1'⟩

lemma taylor2_ge_of_deriv2_nonneg {f f' f'' : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' s) s)
    (hf'' : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f'' s) :
    f 0 + f' 0 ≤ f 1 := by
  have hm1 : MonotoneOn f' (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun s hs => (hf' s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hf' s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hf' s (interior_subset hs)).deriv]
      exact hf'' s (interior_subset hs)
  have hm2 : MonotoneOn (fun s => f s - f 0 - f' 0 * s) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun s hs => ((hf s hs).continuousAt.sub continuousAt_const |>.sub (continuousAt_id.const_mul _)).continuousWithinAt
    · exact fun s hs => (((hf s (interior_subset hs)).differentiableAt.sub (differentiableAt_const _)).sub
        ((differentiableAt_id).const_mul _)).differentiableWithinAt
    · intro s hs
      have hd0 := ((hf s (interior_subset hs)).fun_sub (hasDerivAt_const s (f 0))).fun_sub ((hasDerivAt_id' s).const_mul (f' 0))
      have hd : HasDerivAt (fun t => f t - f 0 - f' 0 * t) (f' s - f' 0) s :=
        hd0.congr_deriv (by ring)
      rw [hd.deriv]
      exact sub_nonneg.mpr (hm1 ⟨le_rfl, zero_le_one⟩ (interior_subset hs) (interior_subset hs).1)
  have h1 := hm2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [mul_zero, sub_zero, mul_one] at h1
  linarith

lemma hasDerivAt_arccos_div_pi {u : ℝ → ℝ} {u' x : ℝ}
    (hu : HasDerivAt u u' x) (h1 : u x ≠ -1) (h2 : u x ≠ 1) :
    HasDerivAt (fun t => Real.arccos (u t) / Real.pi)
      (-u' / (Real.pi * Real.sqrt (1 - (u x) ^ 2))) x := by
  have ha : HasDerivAt (fun t => Real.arccos (u t) / Real.pi) (-(1 / Real.sqrt (1 - (u x) ^ 2)) * u' / Real.pi) x :=
    ((Real.hasDerivAt_arccos h1 h2).comp x hu).div_const Real.pi
  exact ha.congr_deriv (by ring)

lemma hasDerivAt_sqrt_one_sub_sq {x : ℝ} (hx : 1 - x ^ 2 ≠ 0) :
    HasDerivAt (fun t => Real.sqrt (1 - t ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - ((2 : ℕ) : ℝ) * x ^ 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
  have hs : HasDerivAt (fun t => Real.sqrt (1 - t ^ 2)) (1 / (2 * Real.sqrt (1 - x ^ 2)) * (0 - ((2 : ℕ) : ℝ) * x ^ 1)) x :=
    (Real.hasDerivAt_sqrt hx).comp x h1
  exact hs.congr_deriv (by field_simp; ring)

lemma hasDerivAt_softSeven (t : ℝ) : HasDerivAt softSeven (softSeven t / 2) t := by
  unfold softSeven
  have hd := ((Real.hasDerivAt_exp (t / 2)).comp t ((hasDerivAt_id' t).div_const 2)).const_mul 2
  simpa [Function.comp] using hd.congr_deriv (by ring)

lemma hasDerivAt_epair_cos {p c ψ : ℝ} (m : ℕ) :
    HasDerivAt (fun t => epairR p c (Real.cos (Real.pi * t)) m)
      (-Real.pi * p * Real.sin (Real.pi * ψ) * epairR p c (Real.cos (Real.pi * ψ)) m / 2) ψ := by
  unfold epairR
  have hcos : HasDerivAt (fun t => Real.cos (Real.pi * t)) (-Real.pi * Real.sin (Real.pi * ψ)) ψ := by
    have h0 : HasDerivAt (fun t => Real.cos (Real.pi * t)) (-Real.sin (Real.pi * ψ) * (Real.pi * 1)) ψ :=
      (Real.hasDerivAt_cos (Real.pi * ψ)).comp ψ ((hasDerivAt_id ψ).const_mul Real.pi)
    exact h0.congr_deriv (by ring)
  have hs1 : HasDerivAt (fun t => softSeven (p * Real.cos (Real.pi * t) + c))
      (softSeven (p * Real.cos (Real.pi * ψ) + c) / 2 * (p * (-Real.pi * Real.sin (Real.pi * ψ)))) ψ :=
    (hasDerivAt_softSeven _).comp ψ ((hcos.const_mul p).add_const c)
  have hs2 : HasDerivAt (fun t => softSeven (p * Real.cos (Real.pi * t) - c))
      (softSeven (p * Real.cos (Real.pi * ψ) - c) / 2 * (p * (-Real.pi * Real.sin (Real.pi * ψ)))) ψ :=
    (hasDerivAt_softSeven _).comp ψ ((hcos.const_mul p).sub_const c)
  have htot := ((hs1.fun_add hs2).const_mul ((m : ℝ) / 2))
  exact htot.congr_deriv (by ring)

lemma hasDerivAt_epair_cos_deriv {p c ψ : ℝ} (m : ℕ) :
    HasDerivAt (fun t => -Real.pi * p * Real.sin (Real.pi * t) * epairR p c (Real.cos (Real.pi * t)) m / 2)
      (epairR p c (Real.cos (Real.pi * ψ)) m * Real.pi ^ 2 *
        (p ^ 2 * (1 - Real.cos (Real.pi * ψ) ^ 2) / 4 - p * Real.cos (Real.pi * ψ) / 2)) ψ := by
  have hsin : HasDerivAt (fun t => Real.sin (Real.pi * t)) (Real.pi * Real.cos (Real.pi * ψ)) ψ := by
    have h0 : HasDerivAt (fun t => Real.sin (Real.pi * t)) (Real.cos (Real.pi * ψ) * (Real.pi * 1)) ψ :=
      (Real.hasDerivAt_sin (Real.pi * ψ)).comp ψ ((hasDerivAt_id ψ).const_mul Real.pi)
    exact h0.congr_deriv (by ring)
  have hep := hasDerivAt_epair_cos (p := p) (c := c) m (ψ := ψ)
  have hprod := ((hsin.const_mul (-Real.pi * p)).fun_mul hep).div_const 2
  refine hprod.congr_deriv ?_
  rw [show (1 - Real.cos (Real.pi * ψ) ^ 2) = Real.sin (Real.pi * ψ) ^ 2 from (Real.sin_sq (Real.pi * ψ)).symm]
  ring

-- Fast constant-denominator division & fast trig/exp evaluators
def ivDivConstFast (a : IV) (k : ℤ) : IV := ⟨fdivLo a.l k, fdivHi a.h k⟩

lemma inIV_divConstFast {a : IV} {x : ℝ} {k : ℤ} (hk : 0 < k) (hx : InIV a x) :
    InIV (ivDivConstFast a k) (x / (k : ℝ)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := fdivLo_le hk (a := a.l)
  have h2 := le_fdivHi hk (a := a.h)
  refine ⟨?_, ?_⟩ <;> unfold ivDivConstFast
  · have : (fdivLo a.l k : ℝ) * k ≤ (S_val : ℝ) * x := le_trans h1 hx.1
    have hle : (fdivLo a.l k : ℝ) ≤ (S_val : ℝ) * x / k := (le_div_iff₀ hkR).mpr this
    linarith [show (S_val : ℝ) * x / k = (S_val : ℝ) * (x / k) by ring]
  · have : (S_val : ℝ) * x ≤ (fdivHi a.h k : ℝ) * k := le_trans hx.2 h2
    have hle : (S_val : ℝ) * x / k ≤ (fdivHi a.h k : ℝ) := (div_le_iff₀ hkR).mpr this
    linarith [show (S_val : ℝ) * x / k = (S_val : ℝ) * (x / k) by ring]

def fhHornerF (x : IV) : ℕ → ℕ → IV
  | 0, _ => ivC S_val
  | n + 1, k => ivAdd (ivC S_val) (ivDivConstFast (ivMul x (fhHornerF x n (k + 1))) (2 * (k : ℤ)))

lemma inIV_fhHornerF {x : IV} {t : ℝ} (hx : InIV x t) (n k : ℕ) (hk : 0 < k) :
    InIV (fhHornerF x n k) (fhHornerR t n k) := by
  induction n generalizing k with
  | zero => exact inIV_S
  | succ n ih =>
    unfold fhHornerF fhHornerR
    apply inIV_add inIV_S
    have hnext := ih (k + 1) (Nat.succ_pos k)
    have hkZ : (0 : ℤ) < 2 * (k : ℤ) := by nlinarith
    simpa [Int.cast_natCast, Int.cast_mul] using inIV_divConstFast hkZ (inIV_mul hx hnext)

def fhF (t : IV) : IV :=
  let t' := ivClamp t (-S_val) S_val
  if t'.l > t'.h then ⟨0, 0⟩
  else
    let p := fhHornerF t' 11 1
    ⟨2 * p.l - 40, 2 * p.h + 40⟩

lemma inIV_fhF {t : IV} {x : ℝ} (ht : InIV t x) (hx : |x| ≤ 1) : InIV (fhF t) (softSeven x) := by
  have hax := abs_le.1 hx
  have hlo : (-S_val : ℝ) ≤ (S_val : ℝ) * x := by
    calc (-S_val : ℝ) = (S_val : ℝ) * (-1) := by ring
      _ ≤ (S_val : ℝ) * x := mul_le_mul_of_nonneg_left hax.1 S_posR.le
  have hhi : (S_val : ℝ) * x ≤ (S_val : ℝ) := by
    calc (S_val : ℝ) * x ≤ (S_val : ℝ) * 1 := mul_le_mul_of_nonneg_left hax.2 S_posR.le
      _ = (S_val : ℝ) := mul_one _
  have hc := inIV_clamp ht (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  have hle : (ivClamp t (-S_val) S_val).l ≤ (ivClamp t (-S_val) S_val).h := by
    exact_mod_cast le_trans hc.1 hc.2
  have hp := inIV_fhHornerF hc 11 1 (by decide)
  rw [fhHornerR_11] at hp
  have hb := abs_sub_le_iff.1 (p11_bound hx)
  have hS := S_posR
  have h2p := inIV_add hp hp
  unfold fhF; dsimp only; rw [ite_eq_right_iff.mpr fun h => absurd hle (not_le.mpr h)]
  have hsm : (S_val : ℝ) * (40 / (S_val : ℝ)) = 40 := by field_simp [hS.ne']
  have hm1 : 2 * ((S_val : ℝ) * expHalfSum 12 x) - 40 ≤ (S_val : ℝ) * softSeven x := by
    have hm := mul_le_mul_of_nonneg_left (by linarith [hb.2]) hS.le
    nlinarith [hm, hsm]
  have hm2 : (S_val : ℝ) * softSeven x ≤ 2 * ((S_val : ℝ) * expHalfSum 12 x) + 40 := by
    have hm := mul_le_mul_of_nonneg_left (by linarith [hb.1]) hS.le
    nlinarith [hm, hsm]
  refine ⟨?_, ?_⟩ <;> dsimp only [InIV, ivAdd] at h2p ⊢ <;> push_cast at h2p ⊢ <;> linarith [h2p.1, h2p.2, hm1, hm2]

def cosHornerF (x2 : IV) : ℕ → ℕ → IV
  | 0, _ => ivC S_val
  | n + 1, k => ivSub (ivC S_val) (ivDivConstFast (ivMul x2 (cosHornerF x2 n (k + 1))) ((2 * (k : ℤ)) * (2 * (k : ℤ) - 1)))

lemma inIV_cosHornerF {x2 : IV} {y2 : ℝ} (hx : InIV x2 y2) (n k : ℕ) (hk : 0 < k) :
    InIV (cosHornerF x2 n k) (cosHornerR y2 n k) := by
  induction n generalizing k with
  | zero => exact inIV_S
  | succ n ih =>
    unfold cosHornerF cosHornerR
    apply inIV_sub inIV_S
    have hkZ : (0 : ℤ) < (2 * (k : ℤ)) * (2 * (k : ℤ) - 1) := by nlinarith
    exact inIV_divConstFast hkZ (inIV_mul hx (ih (k + 1) (Nat.succ_pos k)))

def cp_ptF (x : ℤ) : IV :=
  let twoS := 2 * S_val
  let halfS := S_val / 2
  let r0 := x % twoS
  let r1 := if S_val < r0 then twoS - r0 else r0
  let neg := halfS < r1
  let r := if neg then S_val - r1 else r1
  let y := ivSq (ivMul PI_IV (ivC r))
  let p := cosHornerF y 10 1
  let v := ivClamp ⟨p.l - 2, p.h + 2⟩ (-S_val) S_val
  if neg then ivNeg v else v

lemma inIV_cp_ptF (x : ℤ) : InIV (cp_ptF x) (Real.cos (Real.pi * ((x : ℝ) / S_val))) := by
  have hS := S_posR
  let twoS := 2 * S_val
  let halfS := S_val / 2
  let r0 := x % twoS
  let r1 := if S_val < r0 then twoS - r0 else r0
  let neg := halfS < r1
  let r := if neg then S_val - r1 else r1
  have hr0_nn : 0 ≤ r0 := Int.emod_nonneg x (by unfold twoS S_val; decide)
  have hr0_lt : r0 < twoS := Int.emod_lt_of_pos x (by unfold twoS S_val; decide)
  have hq : x = twoS * (x / twoS) + r0 := (Int.mul_ediv_add_emod x twoS).symm
  have hcos_mod : Real.cos (Real.pi * ((x : ℝ) / S_val)) = Real.cos (Real.pi * ((r0 : ℝ) / S_val)) := by
    have heq : Real.pi * ((x : ℝ) / S_val) = Real.pi * ((r0 : ℝ) / S_val) + ((x / twoS : ℤ) : ℝ) * (2 * Real.pi) := by
      have hqR : (x : ℝ) = 2 * (S_val : ℝ) * (x / twoS : ℤ) + r0 := by exact_mod_cast hq
      rw [hqR]; field_simp [hS.ne']; ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  have hcos_r1 : Real.cos (Real.pi * ((r0 : ℝ) / S_val)) = Real.cos (Real.pi * ((r1 : ℝ) / S_val)) := by
    dsimp only [r1]; split_ifs
    · have heq : Real.pi * ((r0 : ℝ) / S_val) = 2 * Real.pi - Real.pi * (((twoS - r0 : ℤ) : ℝ) / S_val) := by
        unfold twoS; push_cast; field_simp [hS.ne']; ring
      rw [heq, Real.cos_two_pi_sub]
    · rfl
  have hr1_nn : 0 ≤ r1 := by dsimp only [r1]; split_ifs <;> omega
  have hr1_le : r1 ≤ S_val := by dsimp only [r1]; unfold twoS at hr0_lt; split_ifs <;> omega
  have hcos_r : Real.cos (Real.pi * ((r1 : ℝ) / S_val)) =
      if neg then -Real.cos (Real.pi * ((r : ℝ) / S_val)) else Real.cos (Real.pi * ((r : ℝ) / S_val)) := by
    dsimp only [r, neg]; split_ifs
    · have heq : Real.pi * ((r1 : ℝ) / S_val) = Real.pi - Real.pi * (((S_val - r1 : ℤ) : ℝ) / S_val) := by
        push_cast; field_simp [hS.ne']; ring
      rw [heq, Real.cos_pi_sub]
    · rfl
  have hr_nn : 0 ≤ r := by dsimp only [r, neg]; split_ifs <;> omega
  have hr_le : r ≤ halfS := by dsimp only [r, neg]; unfold halfS S_val at *; split_ifs <;> omega
  let yy : ℝ := Real.pi * ((r : ℝ) / S_val)
  have hyy0 : 0 ≤ yy := mul_nonneg Real.pi_pos.le (div_nonneg (by exact_mod_cast hr_nn) hS.le)
  have hyy2 : yy ≤ 2 := by
    have hrS : (r : ℝ) / S_val ≤ 1 / 2 := by
      dsimp only [halfS] at hr_le; unfold S_val at hr_le ⊢
      have : (r : ℝ) ≤ 8796093022208 := by exact_mod_cast hr_le
      norm_num; linarith
    have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_d20]
    calc yy = Real.pi * ((r : ℝ) / S_val) := rfl
      _ ≤ 4 * (1 / 2) := mul_le_mul hpi hrS (div_nonneg (by exact_mod_cast hr_nn) hS.le) (by norm_num)
      _ = 2 := by norm_num
  have hir : InIV (ivC r) ((r : ℝ) / S_val) := inIV_c r ((r : ℝ) / S_val) (by field_simp [hS.ne'])
  have hiy2 : InIV (ivSq (ivMul PI_IV (ivC r))) (yy * yy) := inIV_sq (inIV_mul inIV_PI hir)
  have hp := inIV_cosHornerF hiy2 10 1 (by decide)
  rw [cosHornerR_10 yy] at hp
  have hbd := abs_sub_le_iff.1 (cos_evenCos11_bound hyy0 hyy2)
  have h1S : (S_val : ℝ) * (1 / (S_val : ℝ)) = 1 := by field_simp [hS.ne']
  set ch := cosHornerF (ivSq (ivMul PI_IV (ivC r))) 10 1
  have hv_unc : InIV ⟨ch.l - 2, ch.h + 2⟩ (Real.cos yy) := by
    refine ⟨?_, ?_⟩ <;> dsimp only
    · have hm : (S_val : ℝ) * (evenCos 11 yy - 1 / (S_val : ℝ)) ≤ (S_val : ℝ) * Real.cos yy :=
        mul_le_mul_of_nonneg_left (by linarith [hbd.2]) hS.le
      push_cast; linarith [hp.1, hm, h1S]
    · have hm : (S_val : ℝ) * Real.cos yy ≤ (S_val : ℝ) * (evenCos 11 yy + 1 / (S_val : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hbd.1]) hS.le
      push_cast; linarith [hp.2, hm, h1S]
  have hv_cl : InIV (ivClamp ⟨ch.l - 2, ch.h + 2⟩ (-S_val) S_val) (Real.cos yy) := by
    apply inIV_clamp hv_unc
    · have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos yy) hS.le; push_cast; linarith
    · have := mul_le_mul_of_nonneg_left (Real.cos_le_one yy) hS.le; linarith
  have hcp : cp_ptF x = if neg then ivNeg (ivClamp ⟨ch.l - 2, ch.h + 2⟩ (-S_val) S_val)
      else ivClamp ⟨ch.l - 2, ch.h + 2⟩ (-S_val) S_val := rfl
  rw [hcp, hcos_mod, hcos_r1, hcos_r]
  by_cases hneg : neg
  · simp only [hneg, ↓reduceIte]; exact inIV_neg hv_cl
  · simp only [hneg, ↓reduceIte]; exact hv_cl

private def cospiStepF (a acc : IV) (k : ℤ) : IV :=
  let pt := k * S_val
  if a.l ≤ pt ∧ pt ≤ a.h then
    if k % 2 = 0 then ⟨acc.l, max acc.h S_val⟩
    else ⟨min acc.l (-S_val), acc.h⟩
  else acc

def cospiF (a : IV) : IV :=
  if a.h - a.l ≥ 2 * S_val ∨ a.l < -4 * S_val ∨ 4 * S_val < a.h then ⟨-S_val, S_val⟩
  else
    let cl := cp_ptF a.l
    if a.l == a.h then cl
    else
      let ch := cp_ptF a.h
      let init : IV := ⟨min cl.l ch.l, max cl.h ch.h⟩
      [-4, -3, -2, -1, 0, 1, 2, 3, 4].foldl (cospiStepF a) init

def epairF (p c cs : IV) (mult : ℤ) : IV :=
  let s := ivMul p cs
  let sum := ivAdd (fhF (ivAdd s c)) (fhF (ivSub s c))
  ivMul (ivC (mult * (S_val / 2))) sum

-- Affine intervals and checkTang
structure AffIV where
  v : IV
  g0 : IV
  g1 : IV
  deriving DecidableEq, Repr

def affZero : AffIV := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
def affAdd (a b : AffIV) : AffIV := ⟨ivAdd a.v b.v, ivAdd a.g0 b.g0, ivAdd a.g1 b.g1⟩
def affSc (w : ℤ) (a : AffIV) : AffIV :=
  let c := ivC w
  ⟨ivMul c a.v, ivMul c a.g0, ivMul c a.g1⟩
def evalAff (a : AffIV) (dx0 dx1 : IV) : IV :=
  ivAdd a.v (ivAdd (ivMul a.g0 dx0) (ivMul a.g1 dx1))

def rSlot (oi : Fin 2) (r0 r1 : IV) (i : Fin 5) : IV :=
  match orderPIdx oi i with
  | none => ivOne
  | some 0 => r0
  | some 1 => r1

def capEdgeFast (oi : Fin 2) (b0l b1l : ℤ) (rl0 rl1 rh0 rh1 : IV) (e : Fin 10) : IV × Bool :=
  let i := edgeI1 e; let j := edgeI2 e
  match orderPIdx oi i, orderPIdx oi j with
  | some p1, some p2 =>
    let bi : IV := if p1 = 0 then ⟨b0l, b0l⟩ else ⟨b1l, b1l⟩
    let bj : IV := if p2 = 0 then ⟨b0l, b0l⟩ else ⟨b1l, b1l⟩
    let ri := if p1 = 0 then rl0 else rl1
    let rj := if p2 = 0 then rl0 else rl1
    let den := ivMul ri rj
    (ivDivPos (ivSub Q_IV (ivMul bi bj)) den, 0 < den.l)
  | some p1, none =>
    let ri := if p1 = 0 then rh0 else rh1
    (ivDivPos Q_IV ri, 0 < ri.l)
  | none, some p2 =>
    let rj := if p2 = 0 then rh0 else rh1
    (ivDivPos Q_IV rj, 0 < rj.l)
  | none, none => (Q_IV, true)

def checkEdgeAFast (oi : Fin 2) (b0l b1l : ℤ) (rl0 rl1 rh0 rh1 : IV) (e : Fin 10) (ae : ℤ) : Bool :=
  (0 ≤ ae) && (ae ≤ S_val) &&
  let r := capEdgeFast oi b0l b1l rl0 rl1 rh0 rh1 e
  r.2 && (r.1.h < (cp_ptF ae).l)

def rawEdgeFast (oi : Fin 2) (b0IV b1IV r0 r1 bc0IV bc1IV rc0 rc1 : IV)
    (r0_3 r1_3 : IV) (al_e ah_e : ℤ) (e : Fin 10) : AffIV × AffIV × Bool :=
  let i := edgeI1 e; let j := edgeI2 e
  let bi := slotIV oi b0IV b1IV i; let bj := slotIV oi b0IV b1IV j
  let bci := slotIV oi bc0IV bc1IV i; let bcj := slotIV oi bc0IV bc1IV j
  let ri := rSlot oi r0 r1 i; let rj := rSlot oi r0 r1 j
  let rci := rSlot oi rc0 rc1 i; let rcj := rSlot oi rc0 rc1 j
  let cbDen := ivMul ri rj; let ccDen := ivMul rci rcj
  let cb := ivDivPos (ivSub Q_IV (ivMul bi bj)) cbDen
  let cc := ivDivPos (ivSub Q_IV (ivMul bci bcj)) ccDen
  let rawDen := ivMul PI_IV (ivSqrt (ivSub ivOne (ivSq cb)))
  let (cp0, ok0) : IV × Bool :=
    if orderPIdx oi i = some 0 then
      let den := ivMul r0_3 rj
      (ivDivPos (ivSub (ivMul Q_IV bi) bj) den, 0 < den.l)
    else if orderPIdx oi j = some 0 then
      let den := ivMul r0_3 ri
      (ivDivPos (ivSub (ivMul Q_IV bj) bi) den, 0 < den.l)
    else (⟨0, 0⟩, true)
  let (cp1, ok1) : IV × Bool :=
    if orderPIdx oi i = some 1 then
      let den := ivMul r1_3 rj
      (ivDivPos (ivSub (ivMul Q_IV bi) bj) den, 0 < den.l)
    else if orderPIdx oi j = some 1 then
      let den := ivMul r1_3 ri
      (ivDivPos (ivSub (ivMul Q_IV bj) bi) den, 0 < den.l)
    else (⟨0, 0⟩, true)
  let g0 := if cp0.l == 0 && cp0.h == 0 then ⟨0, 0⟩ else ivDivPos cp0 rawDen
  let g1 := if cp1.l == 0 && cp1.h == 0 then ⟨0, 0⟩ else ivDivPos cp1 rawDen
  let alh : IV := ⟨al_e, ah_e⟩
  let ok := ok0 && ok1 &&
    (0 < cbDen.l) && (0 < ccDen.l) &&
    (-S_val < cb.l) && (cb.h < S_val) && (-S_val < cc.l) && (cc.h < S_val) &&
    (0 ≤ al_e) && (al_e ≤ ah_e) && (ah_e ≤ S_val) &&
    (cc.h < (cp_ptF al_e).l) && ((cp_ptF ah_e).h < cc.l) &&
    (0 < rawDen.l)
  (⟨ivSub ivTwo alh, g0, g1⟩, ⟨ivNeg alh, g0, g1⟩, ok)

def dirEdgeIdx (Dmat : Fin 20 → ℤ) (e : Fin 10) : ℤ × ℤ :=
  let i := edgeI1 e; let j := edgeI2 e
  let d_ij := match dirOf i j with | some k => Dmat k | none => 0
  let d_ji := match dirOf j i with | some k => Dmat k | none => 0
  (-d_ji, d_ij)

def beStep (oi : Fin 2) (b0IV b1IV r0 r1 : IV) (Dmat : Fin 20 → ℤ) (acc : IV × IV) (e : Fin 10) : IV × IV :=
  let i := edgeI1 e; let j := edgeI2 e
  let dj := dirEdgeIdx Dmat e
  let cs := cospiF ⟨dj.1, dj.2⟩
  let bi := slotIV oi b0IV b1IV i; let bj := slotIV oi b0IV b1IV j
  let ri := rSlot oi r0 r1 i; let rj := rSlot oi r0 r1 j
  let p := ivMul ri rj; let c := ivMul bi bj; let s := ivMul p cs
  let fp := ivDivConstFast (fhF (ivAdd s c)) 2
  let fm := ivDivConstFast (fhF (ivSub s c)) 2
  let wmult : ℤ := (orderW oi i * orderW oi j : ℕ)
  let mult := ivC (wmult * (S_val / 2))
  let di := ivMul mult (ivAdd (ivMul (ivAdd fp fm) (ivMul (ivNeg (ivDivPos (ivMul bi rj) ri)) cs))
    (ivMul (ivSub fp fm) bj))
  let djterm := ivMul mult (ivAdd (ivMul (ivAdd fp fm) (ivMul (ivNeg (ivDivPos (ivMul bj ri) rj)) cs))
    (ivMul (ivSub fp fm) bi))
  let acc0 := match orderPIdx oi i, orderPIdx oi j with
    | some 0, _ => ivAdd acc.1 di
    | _, some 0 => ivAdd acc.1 djterm
    | _, _ => acc.1
  let acc1 := match orderPIdx oi i, orderPIdx oi j with
    | some 1, _ => ivAdd acc.2 di
    | _, some 1 => ivAdd acc.2 djterm
    | _, _ => acc.2
  (acc0, acc1)

def beAffFast (oi : Fin 2) (b0IV b1IV r0 r1 bc0IV bc1IV : IV) (Dmat : Fin 20 → ℤ) : AffIV :=
  let v0 := ivAdd (fhF (ivSub ivOne (ivMul ivTwo (ivSq bc0IV))))
    (fhF (ivSub ivOne (ivMul ivTwo (ivSq bc1IV))))
  let g0init := ivNeg (ivMul (ivMul ivTwo b0IV) (fhF (ivSub ivOne (ivMul ivTwo (ivSq b0IV)))))
  let g1init := ivNeg (ivMul (ivMul ivTwo b1IV) (fhF (ivSub ivOne (ivMul ivTwo (ivSq b1IV)))))
  let gs := (List.finRange 10).foldl (beStep oi b0IV b1IV r0 r1 Dmat) (g0init, g1init)
  ⟨v0, gs.1, gs.2⟩

def hlStep (oi : Fin 2) (bc0IV bc1IV rc0 rc1 : IV) (ref : Fin 5 → ℤ) (g0 Hlo : Fin 10 → ℤ)
    (Dmat : Fin 20 → ℤ) (pi2 : IV) (st : Bool × IV) (e : Fin 10) : Bool × IV :=
  let i := edgeI1 e; let j := edgeI2 e
  let dj := dirEdgeIdx Dmat e
  let z := ref j - ref i; let zIV := ivC z
  let d_iv : IV := ⟨min dj.1 z, max dj.2 z⟩
  let rci := rSlot oi rc0 rc1 i; let rcj := rSlot oi rc0 rc1 j
  let bci := slotIV oi bc0IV bc1IV i; let bcj := slotIV oi bc0IV bc1IV j
  let p := ivMul rci rcj; let c := ivMul bci bcj
  let wmult : ℤ := (orderW oi i * orderW oi j : ℕ)
  let cs := cospiF d_iv
  let t1 := ivSub ivOne (ivSq cs)
  let t2 := ivSub (ivDivConstFast (ivMul (ivSq p) t1) 4) (ivDivConstFast (ivMul p cs) 2)
  let h := ivMul (epairF p c cs wmult) (ivMul pi2 t2)
  let vv := epairF p c (cp_ptF z) wmult
  let grad := ivDivConstFast (ivMul (ivNeg PI_IV) (ivMul p (ivMul (cp_ptF (S_val / 2 - z)) vv))) 2
  let g0iv := ivC (g0 e)
  let dz := ivSub ⟨dj.1, dj.2⟩ zIV
  let term := ivAdd (ivSub vv (ivMul g0iv zIV)) (ivMul (ivSub grad g0iv) dz)
  (st.1 && (dj.1 ≤ dj.2) && (Hlo e ≤ h.l), ivAdd st.2 term)

def transStep (getRaw : Fin 10 → AffIV × AffIV × Bool) (lam : Fin 20 → ℤ)
    (acc : AffIV) (k : Fin 20) : AffIV :=
  if lam k == 0 then acc
  else
    let x := dirX k; let y := dirY k
    let rawA : AffIV := match edgeOf x y with
      | some e => (getRaw e).1
      | none => match edgeOf y x with
        | some e => (getRaw e).2.1
        | none => affZero
    affAdd acc (affSc (-lam k) rawA)

def checkTang (oi : Fin 2) (b0l b0h b1l b1h : ℤ)
    (aVec al ah : Fin 10 → ℤ) (ref : Fin 5 → ℤ) (g0 Hlo : Fin 10 → ℤ)
    (cp : Fin 4 → ℤ) (cU : Fin 6 → ℤ)
    (Dmat : Fin 20 → ℤ) (walks : Fin 20 → List (Fin 5)) (lam : Fin 20 → ℤ) : Bool :=
  boxValid b0l b0h b1l b1h &&
  let b0IV : IV := ⟨b0l, b0h⟩
  let b1IV : IV := ⟨b1l, b1h⟩
  let r0 := ivSqrt (ivSub ivOne (ivSq b0IV))
  let r1 := ivSqrt (ivSub ivOne (ivSq b1IV))
  let rl0 := ivSqrt (ivSub ivOne (ivSq ⟨b0l, b0l⟩))
  let rl1 := ivSqrt (ivSub ivOne (ivSq ⟨b1l, b1l⟩))
  let rh0 := ivSqrt (ivSub ivOne (ivSq ⟨b0h, b0h⟩))
  let rh1 := ivSqrt (ivSub ivOne (ivSq ⟨b1h, b1h⟩))
  (0 < r0.l) && (0 < r1.l) && (0 < rl0.l) && (0 < rl1.l) && (0 < rh0.l) && (0 < rh1.l) &&
  (List.finRange 10).all (fun e => checkEdgeAFast oi b0l b1l rl0 rl1 rh0 rh1 e (aVec e)) &&
  (List.finRange 20).all (fun k =>
    match walks k with
    | u :: v :: rest =>
      (u == dirX k) && ((u :: v :: rest).getLast (List.cons_ne_nil u (v :: rest)) == dirY k) &&
      (walkSumD0 aVec (u :: v :: rest) ≤ Dmat k)
    | _ => false) &&
  (ref 0 == 0) &&
  let bc0 := (b0l + b0h) / 2
  let bc1 := (b1l + b1h) / 2
  (b0l ≤ bc0) && (bc0 ≤ b0h) && (b1l ≤ bc1) && (bc1 ≤ b1h) &&
  let bc0IV := ivC bc0
  let bc1IV := ivC bc1
  let rc0 := ivSqrt (ivSub ivOne (ivSq bc0IV))
  let rc1 := ivSqrt (ivSub ivOne (ivSq bc1IV))
  (0 < rc0.l) && (0 < rc1.l) &&
  let dx0 : IV := ⟨b0l - bc0, b0h - bc0⟩
  let dx1 : IV := ⟨b1l - bc1, b1h - bc1⟩
  let r0_3 := ivMul r0 (ivSq r0)
  let r1_3 := ivMul r1 (ivSq r1)
  let mkR (e : Fin 10) := rawEdgeFast oi b0IV b1IV r0 r1 bc0IV bc1IV rc0 rc1 r0_3 r1_3 (al e) (ah e) e
  let raw0 := mkR 0; let raw1 := mkR 1; let raw2 := mkR 2; let raw3 := mkR 3; let raw4 := mkR 4
  let raw5 := mkR 5; let raw6 := mkR 6; let raw7 := mkR 7; let raw8 := mkR 8; let raw9 := mkR 9
  let getRaw (e : Fin 10) : AffIV × AffIV × Bool :=
    match e with
    | 0 => raw0 | 1 => raw1 | 2 => raw2 | 3 => raw3 | 4 => raw4
    | 5 => raw5 | 6 => raw6 | 7 => raw7 | 8 => raw8 | 9 => raw9
  let rawOk := raw0.2.2 && raw1.2.2 && raw2.2.2 && raw3.2.2 && raw4.2.2 &&
    raw5.2.2 && raw6.2.2 && raw7.2.2 && raw8.2.2 && raw9.2.2
  let be := beAffFast oi b0IV b1IV r0 r1 bc0IV bc1IV Dmat
  let pi2 := ivSq PI_IV
  let hlRes := (List.finRange 10).foldl (hlStep oi bc0IV bc1IV rc0 rc1 ref g0 Hlo Dmat pi2) (true, ⟨0, 0⟩)
  let hOk := checkPD4 Hlo cp cU && hlRes.1
  let linV := hlRes.2
  let co (v : Fin 5) : ℤ := (List.finRange 10).foldl (fun s e =>
    s + (if edgeI2 e = v then g0 e else 0) - (if edgeI1 e = v then g0 e else 0)) 0
  let flow (v : Fin 5) : ℤ := (List.finRange 20).foldl (fun s k =>
    s + (if dirX k = v then lam k else 0) - (if dirY k = v then lam k else 0)) 0
  let flowOk := (List.finRange 20).all (fun k => 0 ≤ lam k) &&
    (List.finRange 5).all (fun v => flow v == co v)
  let transAff : AffIV := (List.finRange 20).foldl (transStep getRaw lam) affZero
  let Ctot := affAdd be (affAdd ⟨linV, ⟨0, 0⟩, ⟨0, 0⟩⟩ transAff)
  let eval := evalAff Ctot dx0 dx1
  rawOk && hOk && flowOk && (T_IV.h < eval.l)

-- Fast cospiF and epairF soundness
private lemma cospiStepF_l_le (a acc : IV) (k : ℤ) : (cospiStepF a acc k).l ≤ acc.l := by
  unfold cospiStepF; dsimp only; split_ifs <;> simp

private lemma cospiStepF_h_ge (a acc : IV) (k : ℤ) : acc.h ≤ (cospiStepF a acc k).h := by
  unfold cospiStepF; dsimp only; split_ifs <;> simp

private lemma foldl_cospiStepF_l_le (a init : IV) (ks : List ℤ) :
    (ks.foldl (cospiStepF a) init).l ≤ init.l := by
  induction ks generalizing init with
  | nil => exact le_rfl
  | cons k ks ih => exact le_trans (ih _) (cospiStepF_l_le a init k)

private lemma foldl_cospiStepF_h_ge (a init : IV) (ks : List ℤ) :
    init.h ≤ (ks.foldl (cospiStepF a) init).h := by
  induction ks generalizing init with
  | nil => exact le_rfl
  | cons k ks ih => exact le_trans (cospiStepF_h_ge a init k) (ih _)

private lemma foldl_cospiStepF_mem (a init : IV) (ks : List ℤ) {k : ℤ}
    (hk : k ∈ ks) (hl : a.l ≤ k * S_val) (hh : k * S_val ≤ a.h) :
    (k % 2 = 0 → S_val ≤ (ks.foldl (cospiStepF a) init).h) ∧
    (k % 2 ≠ 0 → (ks.foldl (cospiStepF a) init).l ≤ -S_val) := by
  induction ks generalizing init with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hk'
    · have hst : cospiStepF a init k =
          if k % 2 = 0 then ⟨init.l, max init.h S_val⟩ else ⟨min init.l (-S_val), init.h⟩ := by
        unfold cospiStepF; dsimp only; simp only [hl, hh, and_self, ↓reduceIte]
      constructor
      · intro he
        have hstep : S_val ≤ (cospiStepF a init k).h := by rw [hst]; simp [he]
        exact le_trans hstep (foldl_cospiStepF_h_ge a _ xs)
      · intro ho
        have hstep : (cospiStepF a init k).l ≤ -S_val := by rw [hst]; simp [ho]
        exact le_trans (foldl_cospiStepF_l_le a _ xs) hstep
    · exact ih _ hk'

private lemma cos_pi_int_addF (n : ℤ) (δ : ℝ) :
    Real.cos (Real.pi * ((n : ℝ) + δ)) = if n % 2 = 0 then Real.cos (Real.pi * δ) else -Real.cos (Real.pi * δ) := by
  have heq : Real.pi * ((n : ℝ) + δ) = Real.pi * δ + (n : ℝ) * Real.pi := by ring
  rw [heq]
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : (2 * m) % 2 = 0 := by omega
    simp only [hm, ↓reduceIte]
    have hp : ((2 * m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [hp, Real.cos_add_int_mul_two_pi]
  · have hm : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte]
    have hp : ((2 * m + 1 : ℤ) : ℝ) * Real.pi = Real.pi + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [hp, ← add_assoc, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]

private lemma cos_anti_unitF {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi) :
    Real.cos y ≤ Real.cos x :=
  Real.strictAntiOn_cos.antitoneOn ⟨hx, le_trans hxy hy⟩ ⟨le_trans hx hxy, hy⟩ hxy

private lemma cos_pi_betweenF {n : ℤ} {u v t : ℝ}
    (hu : (n : ℝ) ≤ u) (hut : u ≤ t) (htv : t ≤ v) (hv : v ≤ (n : ℝ) + 1) :
    min (Real.cos (Real.pi * u)) (Real.cos (Real.pi * v)) ≤ Real.cos (Real.pi * t) ∧
    Real.cos (Real.pi * t) ≤ max (Real.cos (Real.pi * u)) (Real.cos (Real.pi * v)) := by
  have hpi := Real.pi_pos
  have h0u : 0 ≤ Real.pi * (u - n) := mul_nonneg hpi.le (by linarith)
  have hut' : Real.pi * (u - n) ≤ Real.pi * (t - n) := mul_le_mul_of_nonneg_left (by linarith) hpi.le
  have htv' : Real.pi * (t - n) ≤ Real.pi * (v - n) := mul_le_mul_of_nonneg_left (by linarith) hpi.le
  have hdv1 : v - (n : ℝ) ≤ 1 := by linarith
  have hvpi : Real.pi * (v - n) ≤ Real.pi := mul_le_of_le_one_right hpi.le hdv1
  have a1 : Real.cos (Real.pi * (v - n)) ≤ Real.cos (Real.pi * (t - n)) :=
    cos_anti_unitF (le_trans h0u hut') htv' hvpi
  have a2 : Real.cos (Real.pi * (t - n)) ≤ Real.cos (Real.pi * (u - n)) :=
    cos_anti_unitF h0u hut' (le_trans htv' hvpi)
  have cu := cos_pi_int_addF n (u - n)
  rw [add_sub_cancel] at cu
  have ct := cos_pi_int_addF n (t - n)
  rw [add_sub_cancel] at ct
  have cv := cos_pi_int_addF n (v - n)
  rw [add_sub_cancel] at cv
  rw [cu, ct, cv]; split_ifs
  · exact ⟨le_trans (min_le_right _ _) a1, le_trans a2 (le_max_left _ _)⟩
  · exact ⟨le_trans (min_le_left _ _) (neg_le_neg a2), le_trans (neg_le_neg a1) (le_max_right _ _)⟩

private lemma int_mem_m4_p4F (k : ℤ) (hk1 : -4 ≤ k) (hk2 : k ≤ 4) :
    k ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ) := by
  have : k = -4 ∨ k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma cospiF_core_aux (a cl ch res : IV) (θ : ℝ) (h : InIV a θ)
    (hlo4 : -4 * S_val ≤ a.l) (hhi4 : a.h ≤ 4 * S_val)
    (hcl : InIV cl (Real.cos (Real.pi * ((a.l : ℝ) / S_val))))
    (hch : InIV ch (Real.cos (Real.pi * ((a.h : ℝ) / S_val))))
    (hrll : res.l ≤ cl.l) (hrlh : res.l ≤ ch.l)
    (hrhl : cl.h ≤ res.h) (hrhh : ch.h ≤ res.h)
    (hmem : ∀ k : ℤ, -4 ≤ k → k ≤ 4 → a.l ≤ k * S_val → k * S_val ≤ a.h →
        (k % 2 = 0 → S_val ≤ res.h) ∧ (k % 2 ≠ 0 → res.l ≤ -S_val)) :
    InIV res (Real.cos (Real.pi * θ)) := by
  have hS := S_posR
  have ha_l_le : (a.l : ℝ) / S_val ≤ θ := (div_le_iff₀ hS).mpr (by rw [mul_comm]; exact h.1)
  have ha_h_ge : θ ≤ (a.h : ℝ) / S_val := (le_div_iff₀ hS).mpr (by rw [mul_comm]; exact h.2)
  set n : ℤ := ⌊θ⌋
  have hn_le : (n : ℝ) ≤ θ := Int.floor_le θ
  have hn_lt : θ < (n : ℝ) + 1 := Int.lt_floor_add_one θ
  have hn_ge4 : -4 ≤ n := by
    have hloR : (-4 : ℝ) * S_val ≤ a.l := by exact_mod_cast hlo4
    have : (-4 : ℝ) ≤ (a.l : ℝ) / S_val := (le_div_iff₀ hS).mpr hloR
    exact Int.le_floor.mpr (le_trans this ha_l_le)
  have hn_le4 : n ≤ 4 := by
    have hhiR : (a.h : ℝ) ≤ 4 * S_val := by exact_mod_cast hhi4
    have hlt5 : θ < (4 : ℤ) + 1 := lt_of_le_of_lt (le_trans ha_h_ge ((div_le_iff₀ hS).mpr hhiR)) (by norm_num)
    exact Int.le_of_lt_add_one (Int.floor_lt.mpr (by exact_mod_cast hlt5))
  set u := max ((a.l : ℝ) / S_val) n
  set v := min ((a.h : ℝ) / S_val) (n + 1)
  have hbet := cos_pi_betweenF (u := u) (v := v) (le_max_right _ _) (max_le ha_l_le hn_le) (le_min ha_h_ge hn_lt.le) (min_le_right _ _)
  have hpt_in : ∀ w : ℝ, (w = (a.l : ℝ) / S_val ∨ w = (a.h : ℝ) / S_val ∨
      (∃ k : ℤ, -4 ≤ k ∧ k ≤ 4 ∧ a.l ≤ k * S_val ∧ k * S_val ≤ a.h ∧ w = (k : ℝ))) →
      (res.l : ℝ) ≤ (S_val : ℝ) * Real.cos (Real.pi * w) ∧ (S_val : ℝ) * Real.cos (Real.pi * w) ≤ (res.h : ℝ) := by
    intro w hw
    rcases hw with rfl | rfl | ⟨k, hk1, hk2b, hkl, hkh, rfl⟩
    · exact ⟨le_trans (by exact_mod_cast hrll) hcl.1, le_trans hcl.2 (by exact_mod_cast hrhl)⟩
    · exact ⟨le_trans (by exact_mod_cast hrlh) hch.1, le_trans hch.2 (by exact_mod_cast hrhh)⟩
    · have hcosk : Real.cos (Real.pi * (k : ℝ)) = if k % 2 = 0 then 1 else -1 := by
        simpa using cos_pi_int_addF k 0
      have hm := hmem k hk1 hk2b hkl hkh
      rw [hcosk]; split_ifs with hk2
      · have hloS : (res.l : ℝ) ≤ S_val := by
          have hc1 : (cl.l : ℝ) ≤ S_val := by
            have := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi * ((a.l : ℝ) / S_val))) hS.le
            linarith [hcl.1]
          exact le_trans (by exact_mod_cast hrll) hc1
        have hhiS : (S_val : ℝ) ≤ res.h := by exact_mod_cast hm.1 hk2
        exact ⟨by linarith, by linarith⟩
      · have hhiS : (-S_val : ℝ) ≤ res.h := by
          have hc2 : (-S_val : ℝ) ≤ cl.h := by
            have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.pi * ((a.l : ℝ) / S_val))) hS.le
            linarith [hcl.2]
          exact le_trans hc2 (by exact_mod_cast hrhl)
        have hloS : (res.l : ℝ) ≤ (-S_val : ℝ) := by exact_mod_cast hm.2 hk2
        exact ⟨by linarith, by linarith⟩
  have hu_in : (res.l : ℝ) ≤ (S_val : ℝ) * Real.cos (Real.pi * u) ∧ (S_val : ℝ) * Real.cos (Real.pi * u) ≤ (res.h : ℝ) := by
    rcases le_total ((a.l : ℝ) / S_val) n with hle | hge
    · have hu_eq : u = n := max_eq_right hle
      rw [hu_eq]
      have hkl : a.l ≤ n * S_val := by exact_mod_cast (div_le_iff₀ hS).mp hle
      have hkh : n * S_val ≤ a.h := by
        have : (n : ℝ) ≤ (a.h : ℝ) / S_val := le_trans hn_le ha_h_ge
        exact_mod_cast (le_div_iff₀ hS).mp this
      exact hpt_in n (Or.inr (Or.inr ⟨n, hn_ge4, hn_le4, hkl, hkh, rfl⟩))
    · have hu_eq : u = (a.l : ℝ) / S_val := max_eq_left hge
      rw [hu_eq]
      exact hpt_in ((a.l : ℝ) / S_val) (Or.inl rfl)
  have hv_in : (res.l : ℝ) ≤ (S_val : ℝ) * Real.cos (Real.pi * v) ∧ (S_val : ℝ) * Real.cos (Real.pi * v) ≤ (res.h : ℝ) := by
    rcases le_total ((n : ℝ) + 1) ((a.h : ℝ) / S_val) with hle | hge
    · have hv_eq : v = (n : ℝ) + 1 := min_eq_right hle
      rw [hv_eq]
      have hn3 : n + 1 ≤ 4 := by
        have hhiR : (a.h : ℝ) ≤ 4 * S_val := by exact_mod_cast hhi4
        have : (n : ℝ) + 1 ≤ 4 := le_trans hle ((div_le_iff₀ hS).mpr hhiR)
        exact_mod_cast (show ((n + 1 : ℤ) : ℝ) ≤ ((4 : ℤ) : ℝ) by push_cast; exact this)
      have hkl : a.l ≤ (n + 1) * S_val := by
        have : (a.l : ℝ) / S_val ≤ (n : ℝ) + 1 := le_trans ha_l_le hn_lt.le
        exact_mod_cast (div_le_iff₀ hS).mp this
      have hkh : (n + 1) * S_val ≤ a.h := by exact_mod_cast (le_div_iff₀ hS).mp hle
      have hn1_ge : -4 ≤ n + 1 := by omega
      rw [show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; rfl]
      exact hpt_in ((n + 1 : ℤ) : ℝ) (Or.inr (Or.inr ⟨n + 1, hn1_ge, hn3, hkl, hkh, rfl⟩))
    · have hv_eq : v = (a.h : ℝ) / S_val := min_eq_left hge
      rw [hv_eq]
      exact hpt_in ((a.h : ℝ) / S_val) (Or.inr (Or.inl rfl))
  refine ⟨?_, ?_⟩
  · rcases min_le_iff.mp hbet.1 with hm1 | hm1
    · exact le_trans hu_in.1 (mul_le_mul_of_nonneg_left hm1 hS.le)
    · exact le_trans hv_in.1 (mul_le_mul_of_nonneg_left hm1 hS.le)
  · rcases le_max_iff.mp hbet.2 with hm2 | hm2
    · exact le_trans (mul_le_mul_of_nonneg_left hm2 hS.le) hu_in.2
    · exact le_trans (mul_le_mul_of_nonneg_left hm2 hS.le) hv_in.2

lemma inIV_cospiF {a : IV} {θ : ℝ} (h : InIV a θ) : InIV (cospiF a) (Real.cos (Real.pi * θ)) := by
  have hS := S_posR
  unfold cospiF
  split_ifs with hfb hs
  · exact ⟨by have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.pi * θ)) hS.le; push_cast; linarith,
           by have := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi * θ)) hS.le; push_cast; linarith⟩
  · have heqZ : a.l = a.h := beq_iff_eq.mp hs
    have hθ : θ = (a.l : ℝ) / S_val := by
      have hSθ : (S_val : ℝ) * θ = (a.l : ℝ) := by linarith [h.1, h.2, show (a.l : ℝ) = (a.h : ℝ) by exact_mod_cast heqZ]
      field_simp [hS.ne']; linarith
    rw [hθ]; exact inIV_cp_ptF a.l
  · push Not at hfb
    rcases hfb with ⟨_, hlo4, hhi4⟩
    set cl := cp_ptF a.l
    set ch := cp_ptF a.h
    set init : IV := ⟨min cl.l ch.l, max cl.h ch.h⟩
    set ks : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
    exact cospiF_core_aux a cl ch (ks.foldl (cospiStepF a) init) θ h hlo4 hhi4
      (inIV_cp_ptF a.l) (inIV_cp_ptF a.h)
      ((foldl_cospiStepF_l_le a init ks).trans (min_le_left _ _))
      ((foldl_cospiStepF_l_le a init ks).trans (min_le_right _ _))
      ((le_max_left _ _).trans (foldl_cospiStepF_h_ge a init ks))
      ((le_max_right _ _).trans (foldl_cospiStepF_h_ge a init ks))
      (fun k hk1 hk2 hkl hkh => foldl_cospiStepF_mem a init ks (int_mem_m4_p4F k hk1 hk2) hkl hkh)

lemma inIV_sinpiPt (z : ℤ) : InIV (cp_ptF (S_val / 2 - z)) (Real.sin (Real.pi * ((z : ℝ) / S_val))) := by
  have hS := S_posR
  have hc := inIV_cp_ptF (S_val / 2 - z)
  have heq : Real.pi * (((S_val / 2 - z : ℤ) : ℝ) / S_val) = Real.pi / 2 - Real.pi * ((z : ℝ) / S_val) := by
    have hs2 : ((S_val / 2 : ℤ) : ℝ) = (S_val : ℝ) / 2 := by unfold S_val; norm_num
    push_cast; rw [hs2]; field_simp [hS.ne']
  rw [heq, Real.cos_pi_div_two_sub] at hc
  exact hc

private lemma abs_pcs_le_oneF {b1 b2 r1 r2 cs : ℝ}
    (hb1 : b1 ^ 2 + r1 ^ 2 = 1) (hb2 : b2 ^ 2 + r2 ^ 2 = 1) (hcs : |cs| ≤ 1) :
    |r1 * r2 * cs + b1 * b2| ≤ 1 ∧ |r1 * r2 * cs - b1 * b2| ≤ 1 := by
  have hcs2 : cs ^ 2 ≤ 1 := by rw [← sq_abs cs]; nlinarith [abs_nonneg cs]
  have h1 : (r1 * r2 * cs + b1 * b2) ^ 2 ≤ 1 := by
    have id : (r1 ^ 2 + b1 ^ 2) * (r2 ^ 2 + b2 ^ 2) - (r1 * r2 * cs + b1 * b2) ^ 2 =
        (r1 * b2 - b1 * r2 * cs) ^ 2 + (r1 ^ 2 + b1 ^ 2) * r2 ^ 2 * (1 - cs ^ 2) := by ring
    rw [show r1 ^ 2 + b1 ^ 2 = 1 by linarith, show r2 ^ 2 + b2 ^ 2 = 1 by linarith] at id
    nlinarith [sq_nonneg (r1 * b2 - b1 * r2 * cs), sq_nonneg r2]
  have h2 : (r1 * r2 * cs - b1 * b2) ^ 2 ≤ 1 := by
    have id : (r1 ^ 2 + b1 ^ 2) * (r2 ^ 2 + b2 ^ 2) - (r1 * r2 * cs - b1 * b2) ^ 2 =
        (r1 * b2 + b1 * r2 * cs) ^ 2 + (r1 ^ 2 + b1 ^ 2) * r2 ^ 2 * (1 - cs ^ 2) := by ring
    rw [show r1 ^ 2 + b1 ^ 2 = 1 by linarith, show r2 ^ 2 + b2 ^ 2 = 1 by linarith] at id
    nlinarith [sq_nonneg (r1 * b2 + b1 * r2 * cs), sq_nonneg r2]
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

lemma inIV_epairF {pIV cIV csIV : IV} {b1 b2 r1 r2 cs : ℝ} {m : ℕ}
    (hb1 : b1 ^ 2 + r1 ^ 2 = 1) (hb2 : b2 ^ 2 + r2 ^ 2 = 1) (hcs : |cs| ≤ 1)
    (hp : InIV pIV (r1 * r2)) (hc : InIV cIV (b1 * b2)) (hcsIV : InIV csIV cs) :
    InIV (epairF pIV cIV csIV (m : ℤ)) (epairR (r1 * r2) (b1 * b2) cs m) := by
  have habs := abs_pcs_le_oneF hb1 hb2 hcs
  have hs := inIV_mul hp hcsIV
  have hf1 := inIV_fhF (inIV_add hs hc) habs.1
  have hf2 := inIV_fhF (inIV_sub hs hc) habs.2
  have hsum := inIV_add hf1 hf2
  have hm : InIV (ivC ((m : ℤ) * (S_val / 2))) ((m : ℝ) / 2) := by
    apply inIV_c; unfold S_val; push_cast; ring
  exact inIV_mul hm hsum

-- Fast box congruence + InAff + split soundness
lemma inIV_rSlot_fast (oi : Fin 2) {r0 r1 : IV} {b0 b1 : ℝ}
    (hr0 : InIV r0 (Real.sqrt (1 - b0 ^ 2))) (hr1 : InIV r1 (Real.sqrt (1 - b1 ^ 2))) (i : Fin 5) :
    InIV (rSlot oi r0 r1 i) (Real.sqrt (1 - (orderB oi b0 b1 i) ^ 2)) := by
  unfold rSlot orderB
  rcases orderPIdx oi i with _ | p
  · simpa using inIV_one
  · fin_cases p
    · exact hr0
    · exact hr1

def InAff (A : AffIV) (v g0 g1 : ℝ) : Prop :=
  InIV A.v v ∧ InIV A.g0 g0 ∧ InIV A.g1 g1

lemma inAff_zero : InAff affZero 0 0 0 := by
  simp [InAff, affZero, InIV]

lemma inAff_add {A B : AffIV} {v1 g01 g11 v2 g02 g12 : ℝ}
    (hA : InAff A v1 g01 g11) (hB : InAff B v2 g02 g12) :
    InAff (affAdd A B) (v1 + v2) (g01 + g02) (g11 + g12) :=
  ⟨inIV_add hA.1 hB.1, inIV_add hA.2.1 hB.2.1, inIV_add hA.2.2 hB.2.2⟩

lemma inAff_sc (w : ℤ) {A : AffIV} {v g0 g1 : ℝ} (hA : InAff A v g0 g1) :
    InAff (affSc w A) (((w : ℝ) / S_val) * v) (((w : ℝ) / S_val) * g0) (((w : ℝ) / S_val) * g1) := by
  have hw : InIV (ivC w) ((w : ℝ) / S_val) := inIV_c w ((w : ℝ) / S_val) (by field_simp [S_posR.ne'])
  exact ⟨inIV_mul hw hA.1, inIV_mul hw hA.2.1, inIV_mul hw hA.2.2⟩

lemma evalAff_le {A : AffIV} {v g0 g1 : ℝ} {dx0 dx1 : IV} {d0 d1 : ℝ}
    (hA : InAff A v g0 g1) (hd0 : InIV dx0 d0) (hd1 : InIV dx1 d1) :
    ((evalAff A dx0 dx1).l : ℝ) ≤ (S_val : ℝ) * (v + g0 * d0 + g1 * d1) := by
  have hev := inIV_add hA.1 (inIV_add (inIV_mul hA.2.1 hd0) (inIV_mul hA.2.2 hd1))
  dsimp only [evalAff]
  rw [add_assoc v]
  exact hev.1

lemma split_box_mem {ax : Fin 2} {b0l b0h b1l b1h mid : ℤ}
    {c0_0l c0_0h c0_1l c0_1h c1_0l c1_0h c1_1l c1_1h : ℤ}
    (h0 : clampBox (if ax = 0 then b0l else b0l) (if ax = 0 then mid else b0h)
      (if ax = 0 then b1l else b1l) (if ax = 0 then b1h else mid) = (c0_0l, c0_0h, c0_1l, c0_1h))
    (h1 : clampBox (if ax = 0 then mid else b0l) (if ax = 0 then b0h else b0h)
      (if ax = 0 then b1l else mid) (if ax = 0 then b1h else b1h) = (c1_0l, c1_0h, c1_1l, c1_1h))
    {b0 b1 : ℝ} (hin : InBox b0l b0h b1l b1h b0 b1) :
    InBox c0_0l c0_0h c0_1l c0_1h b0 b1 ∨ InBox c1_0l c1_0h c1_1l c1_1h b0 b1 := by
  fin_cases ax
  · simp only [clampBox, Prod.mk.injEq] at h0 h1
    rcases h0 with ⟨h0a, h0b, h0c, h0d⟩
    rcases h1 with ⟨h1a, h1b, h1c, h1d⟩
    rcases le_total ((S_val : ℝ) * b0) (mid : ℝ) with hle | hge
    · left
      have hb0' : InIV ⟨b0l, mid⟩ b0 := ⟨hin.1.1, hle⟩
      have hm := mem_clampBox hb0' hin.2.1 hin.2.2
      rw [← h0a, ← h0b, ← h0c, ← h0d]; exact hm
    · right
      have hb0' : InIV ⟨mid, b0h⟩ b0 := ⟨hge, hin.1.2⟩
      have hm := mem_clampBox hb0' hin.2.1 hin.2.2
      rw [← h1a, ← h1b, ← h1c, ← h1d]; exact hm
  · simp only [clampBox, Prod.mk.injEq] at h0 h1
    rcases h0 with ⟨h0a, h0b, h0c, h0d⟩
    rcases h1 with ⟨h1a, h1b, h1c, h1d⟩
    rcases le_total ((S_val : ℝ) * b1) (mid : ℝ) with hle | hge
    · left
      have hb1' : InIV ⟨b1l, mid⟩ b1 := ⟨hin.2.1.1, hle⟩
      have hm := mem_clampBox hin.1 hb1' hin.2.2
      rw [← h0a, ← h0b, ← h0c, ← h0d]; exact hm
    · right
      have hb1' : InIV ⟨mid, b1h⟩ b1 := ⟨hge, hin.2.1.2⟩
      have hm := mem_clampBox hin.1 hb1' hin.2.2
      rw [← h1a, ← h1b, ← h1c, ← h1d]; exact hm

lemma capEdgeFast_eq (oi : Fin 2) (b0l b0h b1l b1h : ℤ) (e : Fin 10) :
    capEdgeFast oi b0l b1l
      (ivSqrt (ivSub ivOne (ivSq ⟨b0l, b0l⟩)))
      (ivSqrt (ivSub ivOne (ivSq ⟨b1l, b1l⟩)))
      (ivSqrt (ivSub ivOne (ivSq ⟨b0h, b0h⟩)))
      (ivSqrt (ivSub ivOne (ivSq ⟨b1h, b1h⟩))) e =
    capEdge oi b0l b0h b1l b1h e := by
  unfold capEdgeFast capEdge
  dsimp only
  cases orderPIdx oi (edgeI1 e) with
  | none =>
    cases orderPIdx oi (edgeI2 e) with
    | none => rfl
    | some p2 => fin_cases p2 <;> simp
  | some p1 =>
    cases orderPIdx oi (edgeI2 e) with
    | none => fin_cases p1 <;> simp
    | some p2 => fin_cases p1 <;> fin_cases p2 <;> simp

lemma checkEdgeAFast_sound {oi : Fin 2} {b0l b0h b1l b1h : ℤ} {rl0 rl1 rh0 rh1 : IV}
    {e : Fin 10} {ae : ℤ} {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hbv : boxValid b0l b0h b1l b1h = true)
    (hrl0 : rl0 = ivSqrt (ivSub ivOne (ivSq ⟨b0l, b0l⟩)))
    (hrl1 : rl1 = ivSqrt (ivSub ivOne (ivSq ⟨b1l, b1l⟩)))
    (hrh0 : rh0 = ivSqrt (ivSub ivOne (ivSq ⟨b0h, b0h⟩)))
    (hrh1 : rh1 = ivSqrt (ivSub ivOne (ivSq ⟨b1h, b1h⟩)))
    (hchk : checkEdgeAFast oi b0l b1l rl0 rl1 rh0 rh1 e ae = true)
    (hin : InBox b0l b0h b1l b1h b0 b1) (hvc : ValidMirrorConfig oi b0 b1 φ) :
    (S_val : ℝ) * (φ (edgeI2 e) - φ (edgeI1 e)) ≤ ((2 * S_val - ae : ℤ) : ℝ) ∧
    (S_val : ℝ) * (φ (edgeI1 e) - φ (edgeI2 e)) ≤ ((-ae : ℤ) : ℝ) := by
  subst hrl0 hrl1 hrh0 hrh1
  have hS := S_posR
  unfold checkEdgeAFast at hchk
  rw [capEdgeFast_eq oi b0l b0h b1l b1h e] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨ha0, haS⟩, ⟨hok, hlt⟩⟩
  have hcos := capEdge_sound hbv hok hin hvc
  have hcp := inIV_cp_ptF ae
  have hltR : ((capEdge oi b0l b0h b1l b1h e).1.h : ℝ) < ((cp_ptF ae).l : ℝ) := by exact_mod_cast hlt
  have hcos_lt : Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) <
      Real.cos (Real.pi * ((ae : ℝ) / S_val)) := by
    have : (S_val : ℝ) * Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) <
        (S_val : ℝ) * Real.cos (Real.pi * ((ae : ℝ) / S_val)) := by linarith [hcp.1]
    exact lt_of_mul_lt_mul_left this hS.le
  have hij : edgeI1 e < edgeI2 e := by fin_cases e <;> decide
  have hd0 : 0 ≤ φ (edgeI2 e) - φ (edgeI1 e) := sub_nonneg.mpr (hvc.2.2.2.2.1 hij.le)
  have hd2 : φ (edgeI2 e) - φ (edgeI1 e) ≤ 2 := by
    have h0 : 0 ≤ φ (edgeI1 e) := hvc.2.2.2.1 ▸ hvc.2.2.2.2.1 (Fin.zero_le _)
    have h4 : φ (edgeI2 e) ≤ 2 := le_trans (hvc.2.2.2.2.1 (Fin.le_last _)) hvc.2.2.2.2.2.1
    linarith
  have ha0R : 0 ≤ (ae : ℝ) / S_val := div_nonneg (by exact_mod_cast ha0) hS.le
  have ha1R : (ae : ℝ) / S_val ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast haS)
  have hbd := cos_lt_cos_diff_bounds ha0R ha1R hd0 hd2 hcos_lt
  have haeq : (S_val : ℝ) * ((ae : ℝ) / S_val) = (ae : ℝ) := by field_simp [hS.ne']
  constructor
  · have := mul_le_mul_of_nonneg_left hbd.2 hS.le; push_cast; linarith
  · have := mul_le_mul_of_nonneg_left hbd.1 hS.le; push_cast; linarith

lemma cos_le_cos_diff_bounds {α δ : ℝ}
    (ha0 : 0 ≤ α) (ha1 : α ≤ 1) (hd0 : 0 ≤ δ) (hd2 : δ ≤ 2)
    (hcos : Real.cos (Real.pi * δ) ≤ Real.cos (Real.pi * α)) :
    α ≤ δ ∧ δ ≤ 2 - α := by
  have hpi := Real.pi_pos
  have haI : Real.pi * α ∈ Set.Icc 0 Real.pi := ⟨mul_nonneg hpi.le ha0, by nlinarith⟩
  rcases le_or_gt δ 1 with hd1 | hd1
  · have hdI : Real.pi * δ ∈ Set.Icc 0 Real.pi := ⟨mul_nonneg hpi.le hd0, by nlinarith⟩
    have hle : Real.pi * α ≤ Real.pi * δ := by
      by_contra hlt
      push Not at hlt
      exact absurd (Real.strictAntiOn_cos hdI haI hlt) (not_lt.mpr hcos)
    have hle' : α ≤ δ := (mul_le_mul_iff_of_pos_left hpi).mp hle
    exact ⟨hle', by linarith⟩
  · have hd2I : Real.pi * (2 - δ) ∈ Set.Icc 0 Real.pi :=
      ⟨mul_nonneg hpi.le (by linarith), by nlinarith⟩
    have hcos_eq : Real.cos (Real.pi * (2 - δ)) = Real.cos (Real.pi * δ) := by
      rw [show Real.pi * (2 - δ) = 2 * Real.pi - Real.pi * δ by ring, Real.cos_two_pi_sub]
    rw [← hcos_eq] at hcos
    have hle : Real.pi * α ≤ Real.pi * (2 - δ) := by
      by_contra hlt
      push Not at hlt
      exact absurd (Real.strictAntiOn_cos hd2I haI hlt) (not_lt.mpr hcos)
    have hle' : α ≤ 2 - δ := (mul_le_mul_iff_of_pos_left hpi).mp hle
    exact ⟨by linarith, by linarith⟩

noncomputable def rSlotR (oi : Fin 2) (b0 b1 : ℝ) (i : Fin 5) : ℝ :=
  Real.sqrt (1 - (orderB oi b0 b1 i) ^ 2)

noncomputable def capCosR (oi : Fin 2) (b0 b1 : ℝ) (e : Fin 10) : ℝ :=
  (sevenCut - orderB oi b0 b1 (edgeI1 e) * orderB oi b0 b1 (edgeI2 e)) /
    (rSlotR oi b0 b1 (edgeI1 e) * rSlotR oi b0 b1 (edgeI2 e))

noncomputable def rawAngR (oi : Fin 2) (b0 b1 : ℝ) (e : Fin 10) : ℝ :=
  Real.arccos (capCosR oi b0 b1 e) / Real.pi

private lemma box_mem_unit {bl bh : ℤ} {x : ℝ} (hbl : bl_val ≤ bl) (hbh : bh ≤ bh_val)
    (hx : InIV ⟨bl, bh⟩ x) : 0 < x ∧ x < 1 := by
  have hS := S_posR
  have hlo : (bl_val : ℝ) ≤ (S_val : ℝ) * x := le_trans (by exact_mod_cast hbl) hx.1
  have hhi : (S_val : ℝ) * x ≤ (bh_val : ℝ) := le_trans hx.2 (by exact_mod_cast hbh)
  have h1 : (bl_val : ℝ) / S_val ≤ x := (div_le_iff₀ hS).mpr (by linarith)
  have h2 : x ≤ (bh_val : ℝ) / S_val := (le_div_iff₀ hS).mpr (by linarith)
  exact ⟨lt_of_lt_of_le bl_posR h1, lt_of_le_of_lt h2 bh_lt_oneR⟩

private lemma one_sub_sq_pos_of_unit {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < 1 - x ^ 2 := by
  nlinarith

section
attribute [local irreducible] ivSqrt ivSq ivMul ivAdd ivSub ivNeg ivDivPos ivDivConstFast
  PI_IV Q_IV T_IV cp_ptF cospiF fhF epairF

private lemma inIV_iff_Icc {u : ℝ} {l h : ℤ} :
    InIV ⟨l, h⟩ u ↔ u ∈ Set.Icc ((l : ℝ) / S_val) ((h : ℝ) / S_val) := by
  have hS := S_posR
  simp only [InIV, Set.mem_Icc, div_le_iff₀ hS, le_div_iff₀ hS, mul_comm u (S_val : ℝ)]

private lemma rSlotR_eq_sqrt (oi : Fin 2) (b0 b1 : ℝ) (i : Fin 5) :
    rSlotR oi b0 b1 i = Real.sqrt (1 - orderB oi b0 b1 i ^ 2) := rfl

private lemma orderB_unit_lt_one (oi : Fin 2) {b0 b1 : ℝ}
    (hb0 : 0 < b0 ∧ b0 < 1) (hb1 : 0 < b1 ∧ b1 < 1) (i : Fin 5) :
    |orderB oi b0 b1 i| < 1 ∧ 0 < rSlotR oi b0 b1 i ∧
      orderB oi b0 b1 i ^ 2 + rSlotR oi b0 b1 i ^ 2 = 1 := by
  rcases h : orderPIdx oi i with _ | p
  · simp only [orderB, rSlotR, h]; norm_num
  · fin_cases p <;> simp only [orderB, rSlotR, h]
    · have habs : |b0| < 1 := abs_lt.mpr ⟨by linarith, hb0.2⟩
      exact ⟨habs, sqrt_one_sub_sq_pos habs, by rw [Real.sq_sqrt (by nlinarith [hb0.1, hb0.2])]; ring⟩
    · have habs : |b1| < 1 := abs_lt.mpr ⟨by linarith, hb1.2⟩
      exact ⟨habs, sqrt_one_sub_sq_pos habs, by rw [Real.sq_sqrt (by nlinarith [hb1.1, hb1.2])]; ring⟩

private lemma hasDerivAt_capCos_var (b r : ℝ) {x : ℝ} (hx : 0 < 1 - x ^ 2) (hr : r ≠ 0) :
    HasDerivAt (fun t => (sevenCut - t * b) / (Real.sqrt (1 - t ^ 2) * r))
      ((sevenCut * x - b) / ((Real.sqrt (1 - x ^ 2)) ^ 3 * r)) x := by
  have hspos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hx
  have h1 : HasDerivAt (fun t => sevenCut - t * b) (-b) x := by
    have := (hasDerivAt_const x sevenCut).sub ((hasDerivAt_id' x).mul_const b)
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => Real.sqrt (1 - t ^ 2) * r) ((-x / Real.sqrt (1 - x ^ 2)) * r) x :=
    (hasDerivAt_sqrt_one_sub_sq hx.ne').mul_const r
  have hden : Real.sqrt (1 - x ^ 2) * r ≠ 0 := mul_ne_zero hspos.ne' hr
  have hd := h1.div h2 hden
  refine hd.congr_deriv ?_
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hx.le
  have h3 : Real.sqrt (1 - x ^ 2) ^ 3 = Real.sqrt (1 - x ^ 2) * (1 - x ^ 2) := by
    rw [pow_succ, hsq]; ring
  rw [h3]
  field_simp [hspos.ne', hr]
  rw [hsq]; ring

private lemma hasDerivAt_capCos_var_sym (b r : ℝ) {x : ℝ} (hx : 0 < 1 - x ^ 2) (hr : r ≠ 0) :
    HasDerivAt (fun t => (sevenCut - b * t) / (r * Real.sqrt (1 - t ^ 2)))
      ((sevenCut * x - b) / ((Real.sqrt (1 - x ^ 2)) ^ 3 * r)) x := by
  have h := hasDerivAt_capCos_var b r hx hr
  have heq : (fun t => (sevenCut - b * t) / (r * Real.sqrt (1 - t ^ 2))) =
      (fun t => (sevenCut - t * b) / (Real.sqrt (1 - t ^ 2) * r)) := by
    ext t; ring
  rw [heq]; exact h

private lemma hasDerivAt_two_sub_arccos_var (f : ℝ → ℝ) {f' x : ℝ}
    (hf : HasDerivAt f f' x) (h1 : f x ≠ -1) (h2 : f x ≠ 1) :
    HasDerivAt (fun t => 2 - Real.arccos (f t) / Real.pi)
      (f' / (Real.pi * Real.sqrt (1 - (f x) ^ 2))) x := by
  have ha := hasDerivAt_arccos_div_pi hf h1 h2
  have hd := (hasDerivAt_const x (2 : ℝ)).sub ha
  exact hd.congr_deriv (by ring)

private lemma edgeI1_ne_edgeI2 (e : Fin 10) : edgeI1 e ≠ edgeI2 e := by
  fin_cases e <;> decide

private lemma rSlotR_eq_ite_b0 (oi : Fin 2) (b0 b1 : ℝ) (i : Fin 5) :
    (orderPIdx oi i = some 0 → orderB oi b0 b1 i = b0 ∧ rSlotR oi b0 b1 i = Real.sqrt (1 - b0 ^ 2)) ∧
    (orderPIdx oi i = some 1 → orderB oi b0 b1 i = b1 ∧ rSlotR oi b0 b1 i = Real.sqrt (1 - b1 ^ 2)) := by
  constructor <;> intro h <;> simp [rSlotR, orderB, h]

private lemma rSlotR_const_b0 (oi : Fin 2) (x1 x2 y : ℝ) (i : Fin 5) (hne : orderPIdx oi i ≠ some 0) :
    orderB oi x1 y i = orderB oi x2 y i ∧ rSlotR oi x1 y i = rSlotR oi x2 y i := by
  rcases h : orderPIdx oi i with _ | p
  · simp [rSlotR, orderB, h]
  · fin_cases p
    · exact absurd h hne
    · simp [rSlotR, orderB, h]

private lemma rSlotR_const_b1 (oi : Fin 2) (x y1 y2 : ℝ) (i : Fin 5) (hne : orderPIdx oi i ≠ some 1) :
    orderB oi x y1 i = orderB oi x y2 i ∧ rSlotR oi x y1 i = rSlotR oi x y2 i := by
  rcases h : orderPIdx oi i with _ | p
  · simp [rSlotR, orderB, h]
  · fin_cases p
    · simp [rSlotR, orderB, h]
    · exact absurd h hne

private noncomputable def rawGrad0R (oi : Fin 2) (x y : ℝ) (e : Fin 10) : ℝ :=
  let i := edgeI1 e; let j := edgeI2 e
  let den0 := Real.pi * Real.sqrt (1 - capCosR oi x y e ^ 2)
  if orderPIdx oi i = some 0 then
    ((sevenCut * x - orderB oi x y j) / ((Real.sqrt (1 - x ^ 2)) ^ 3 * rSlotR oi x y j)) / den0
  else if orderPIdx oi j = some 0 then
    ((sevenCut * x - orderB oi x y i) / ((Real.sqrt (1 - x ^ 2)) ^ 3 * rSlotR oi x y i)) / den0
  else 0

private noncomputable def rawGrad1R (oi : Fin 2) (x y : ℝ) (e : Fin 10) : ℝ :=
  let i := edgeI1 e; let j := edgeI2 e
  let den0 := Real.pi * Real.sqrt (1 - capCosR oi x y e ^ 2)
  if orderPIdx oi i = some 1 then
    ((sevenCut * y - orderB oi x y j) / ((Real.sqrt (1 - y ^ 2)) ^ 3 * rSlotR oi x y j)) / den0
  else if orderPIdx oi j = some 1 then
    ((sevenCut * y - orderB oi x y i) / ((Real.sqrt (1 - y ^ 2)) ^ 3 * rSlotR oi x y i)) / den0
  else 0

private lemma hasDerivAt_rawAngR_b0 (oi : Fin 2) {x y : ℝ} (e : Fin 10)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1)
    (hcap1 : capCosR oi x y e ≠ -1) (hcap2 : capCosR oi x y e ≠ 1) :
    HasDerivAt (fun t => 2 - rawAngR oi t y e) (rawGrad0R oi x y e) x := by
  unfold rawAngR rawGrad0R
  set i := edgeI1 e; set j := edgeI2 e
  have hij : i ≠ j := edgeI1_ne_edgeI2 e
  have hxsq : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_unit hx.1 hx.2
  dsimp only
  split_ifs with hi hj
  · have hjne : orderPIdx oi j ≠ some 0 := orderPIdx_ne hij hi
    have hrj : rSlotR oi x y j ≠ 0 := (orderB_unit_lt_one oi hx hy j).2.1.ne'
    have hf : (fun t => capCosR oi t y e) =
        (fun t => (sevenCut - t * orderB oi x y j) / (Real.sqrt (1 - t ^ 2) * rSlotR oi x y j)) := by
      ext t
      have hti := (rSlotR_eq_ite_b0 oi t y (edgeI1 e)).1 hi
      have htj := rSlotR_const_b0 oi t x y (edgeI2 e) hjne
      dsimp only [capCosR]; rw [hti.1, hti.2, htj.1, htj.2]
    have hd := hasDerivAt_capCos_var (orderB oi x y j) (rSlotR oi x y j) hxsq hrj
    rw [← hf] at hd
    exact hasDerivAt_two_sub_arccos_var (fun t => capCosR oi t y e) hd hcap1 hcap2
  · have hri : rSlotR oi x y i ≠ 0 := (orderB_unit_lt_one oi hx hy i).2.1.ne'
    have hf : (fun t => capCosR oi t y e) =
        (fun t => (sevenCut - orderB oi x y i * t) / (rSlotR oi x y i * Real.sqrt (1 - t ^ 2))) := by
      ext t
      have hti := rSlotR_const_b0 oi t x y (edgeI1 e) hi
      have htj := (rSlotR_eq_ite_b0 oi t y (edgeI2 e)).1 hj
      dsimp only [capCosR]; rw [hti.1, hti.2, htj.1, htj.2]
    have hd := hasDerivAt_capCos_var_sym (orderB oi x y i) (rSlotR oi x y i) hxsq hri
    rw [← hf] at hd
    exact hasDerivAt_two_sub_arccos_var (fun t => capCosR oi t y e) hd hcap1 hcap2
  · have hc : (fun t => 2 - Real.arccos (capCosR oi t y e) / Real.pi) =
        fun _ => 2 - Real.arccos (capCosR oi x y e) / Real.pi := by
      ext t
      have hti := rSlotR_const_b0 oi t x y (edgeI1 e) hi
      have htj := rSlotR_const_b0 oi t x y (edgeI2 e) hj
      dsimp only [capCosR]; rw [hti.1, hti.2, htj.1, htj.2]
    rw [hc]; exact hasDerivAt_const x _

private lemma hasDerivAt_rawAngR_b1 (oi : Fin 2) {x y : ℝ} (e : Fin 10)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1)
    (hcap1 : capCosR oi x y e ≠ -1) (hcap2 : capCosR oi x y e ≠ 1) :
    HasDerivAt (fun t => 2 - rawAngR oi x t e) (rawGrad1R oi x y e) y := by
  unfold rawAngR rawGrad1R
  set i := edgeI1 e; set j := edgeI2 e
  have hij : i ≠ j := edgeI1_ne_edgeI2 e
  have hysq : 0 < 1 - y ^ 2 := one_sub_sq_pos_of_unit hy.1 hy.2
  dsimp only
  split_ifs with hi hj
  · have hjne : orderPIdx oi j ≠ some 1 := orderPIdx_ne hij hi
    have hrj : rSlotR oi x y j ≠ 0 := (orderB_unit_lt_one oi hx hy j).2.1.ne'
    have hf : (fun t => capCosR oi x t e) =
        (fun t => (sevenCut - t * orderB oi x y j) / (Real.sqrt (1 - t ^ 2) * rSlotR oi x y j)) := by
      ext t
      have hti := (rSlotR_eq_ite_b0 oi x t (edgeI1 e)).2 hi
      have htj := rSlotR_const_b1 oi x t y (edgeI2 e) hjne
      dsimp only [capCosR]; rw [hti.1, hti.2, htj.1, htj.2]
    have hd := hasDerivAt_capCos_var (orderB oi x y j) (rSlotR oi x y j) hysq hrj
    rw [← hf] at hd
    exact hasDerivAt_two_sub_arccos_var (fun t => capCosR oi x t e) hd hcap1 hcap2
  · have hri : rSlotR oi x y i ≠ 0 := (orderB_unit_lt_one oi hx hy i).2.1.ne'
    have hf : (fun t => capCosR oi x t e) =
        (fun t => (sevenCut - orderB oi x y i * t) / (rSlotR oi x y i * Real.sqrt (1 - t ^ 2))) := by
      ext t
      have hti := rSlotR_const_b1 oi x t y (edgeI1 e) hi
      have htj := (rSlotR_eq_ite_b0 oi x t (edgeI2 e)).2 hj
      dsimp only [capCosR]; rw [hti.1, hti.2, htj.1, htj.2]
    have hd := hasDerivAt_capCos_var_sym (orderB oi x y i) (rSlotR oi x y i) hysq hri
    rw [← hf] at hd
    exact hasDerivAt_two_sub_arccos_var (fun t => capCosR oi x t e) hd hcap1 hcap2
  · have hc : (fun t => 2 - Real.arccos (capCosR oi x t e) / Real.pi) =
        fun _ => 2 - Real.arccos (capCosR oi x y e) / Real.pi := by
      ext t
      have hti := rSlotR_const_b1 oi x t y (edgeI1 e) hi
      have htj := rSlotR_const_b1 oi x t y (edgeI2 e) hj
      dsimp only [capCosR]; rw [hti.1, hti.2, htj.1, htj.2]
    rw [hc]; exact hasDerivAt_const y _

private lemma inIV_rawG_of_cp {cp rawDen : IV} {v d0 : ℝ}
    (hS : (0 : ℝ) < S_val) (hcp : InIV cp v) (hd0 : InIV rawDen d0) (hpos : 0 < rawDen.l) :
    InIV (if cp.l == 0 && cp.h == 0 then ⟨0, 0⟩ else ivDivPos cp rawDen) (v / d0) := by
  by_cases heqz : (cp.l == 0 && cp.h == 0) = true
  · simp only [heqz]
    have h12 : cp.l = 0 ∧ cp.h = 0 := by simpa only [Bool.and_eq_true, beq_iff_eq] using heqz
    have hv : v = 0 := by
      have h1 : (0 : ℝ) ≤ (S_val : ℝ) * v := by simpa [h12.1] using hcp.1
      have h2 : (S_val : ℝ) * v ≤ 0 := by simpa [h12.2] using hcp.2
      exact (mul_eq_zero.mp (by linarith)).resolve_left hS.ne'
    rw [hv, zero_div]; exact ⟨by simp, by simp⟩
  · simp only [heqz, Bool.false_eq_true, ↓reduceIte]
    exact inIV_divPos hcp hd0 hpos

private lemma rawEdgeFast_sound {oi : Fin 2} {b0l b0h b1l b1h bc0 bc1 : ℤ}
    {r0 r1 rc0 rc1 r0_3 r1_3 : IV} {al_e ah_e : ℤ} {e : Fin 10}
    {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hbv : boxValid b0l b0h b1l b1h = true)
    (hr0 : r0 = ivSqrt (ivSub ivOne (ivSq ⟨b0l, b0h⟩)))
    (hr1 : r1 = ivSqrt (ivSub ivOne (ivSq ⟨b1l, b1h⟩)))
    (hrc0 : rc0 = ivSqrt (ivSub ivOne (ivSq (ivC bc0))))
    (hrc1 : rc1 = ivSqrt (ivSub ivOne (ivSq (ivC bc1))))
    (hr0_3 : r0_3 = ivMul r0 (ivSq r0))
    (hr1_3 : r1_3 = ivMul r1 (ivSq r1))
    (hbc0_mem : b0l ≤ bc0 ∧ bc0 ≤ b0h)
    (hbc1_mem : b1l ≤ bc1 ∧ bc1 ≤ b1h)
    (hraw : (rawEdgeFast oi ⟨b0l, b0h⟩ ⟨b1l, b1h⟩ r0 r1 (ivC bc0) (ivC bc1) rc0 rc1 r0_3 r1_3 al_e ah_e e).2.2 = true)
    (hin : InBox b0l b0h b1l b1h b0 b1)
    (hvc : ValidMirrorConfig oi b0 b1 φ) :
    ∃ (vUp vDn d0 d1 : ℝ),
      InAff (rawEdgeFast oi ⟨b0l, b0h⟩ ⟨b1l, b1h⟩ r0 r1 (ivC bc0) (ivC bc1) rc0 rc1 r0_3 r1_3 al_e ah_e e).1 vUp d0 d1 ∧
      InAff (rawEdgeFast oi ⟨b0l, b0h⟩ ⟨b1l, b1h⟩ r0 r1 (ivC bc0) (ivC bc1) rc0 rc1 r0_3 r1_3 al_e ah_e e).2.1 vDn d0 d1 ∧
      (φ (edgeI2 e) - φ (edgeI1 e) ≤ vUp + d0 * (b0 - (bc0 : ℝ) / S_val) + d1 * (b1 - (bc1 : ℝ) / S_val)) ∧
      (φ (edgeI1 e) - φ (edgeI2 e) ≤ vDn + d0 * (b0 - (bc0 : ℝ) / S_val) + d1 * (b1 - (bc1 : ℝ) / S_val)) := by
  have hS := S_posR
  have hbv' := hbv; unfold boxValid at hbv'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbv'
  rcases hbv' with ⟨⟨⟨⟨⟨hbl0, _⟩, h01hh⟩, hbl1⟩, _⟩, hbh1⟩
  have hbh0 : b0h ≤ bh_val := le_trans h01hh hbh1
  set i := edgeI1 e; set j := edgeI2 e
  set b0IV : IV := ⟨b0l, b0h⟩; set b1IV : IV := ⟨b1l, b1h⟩
  set bc0IV : IV := ivC bc0; set bc1IV : IV := ivC bc1
  have hraw' := hraw
  unfold rawEdgeFast at hraw'
  dsimp only at hraw'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hraw'
  rcases hraw' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok0, hok1⟩, hcbDen⟩, hccDen⟩, hcbl⟩, hcbh⟩, hccl⟩, hcch⟩, hal0⟩, halh⟩, hahS⟩, hcc_lt⟩, hcc_gt⟩, hrawDen⟩
  set bc0R : ℝ := (bc0 : ℝ) / S_val
  set bc1R : ℝ := (bc1 : ℝ) / S_val
  have hbc0_iv : InIV b0IV bc0R := by
    refine ⟨?_, ?_⟩ <;> dsimp only [b0IV, bc0R]
    · have : (S_val : ℝ) * ((bc0 : ℝ) / S_val) = (bc0 : ℝ) := by field_simp [hS.ne']
      rw [this]; exact_mod_cast hbc0_mem.1
    · have : (S_val : ℝ) * ((bc0 : ℝ) / S_val) = (bc0 : ℝ) := by field_simp [hS.ne']
      rw [this]; exact_mod_cast hbc0_mem.2
  have hbc1_iv : InIV b1IV bc1R := by
    refine ⟨?_, ?_⟩ <;> dsimp only [b1IV, bc1R]
    · have : (S_val : ℝ) * ((bc1 : ℝ) / S_val) = (bc1 : ℝ) := by field_simp [hS.ne']
      rw [this]; exact_mod_cast hbc1_mem.1
    · have : (S_val : ℝ) * ((bc1 : ℝ) / S_val) = (bc1 : ℝ) := by field_simp [hS.ne']
      rw [this]; exact_mod_cast hbc1_mem.2
  have hbc0_pt : InIV bc0IV bc0R := inIV_c bc0 bc0R (by dsimp only [bc0R]; field_simp [hS.ne'])
  have hbc1_pt : InIV bc1IV bc1R := inIV_c bc1 bc1R (by dsimp only [bc1R]; field_simp [hS.ne'])
  have hcap_in : ∀ x ∈ Set.Icc ((b0l : ℝ) / S_val) (b0h / S_val),
      ∀ y ∈ Set.Icc ((b1l : ℝ) / S_val) (b1h / S_val),
      InIV (ivDivPos (ivSub Q_IV (ivMul (slotIV oi b0IV b1IV i) (slotIV oi b0IV b1IV j)))
          (ivMul (rSlot oi r0 r1 i) (rSlot oi r0 r1 j))) (capCosR oi x y e) ∧
      -1 < capCosR oi x y e ∧ capCosR oi x y e < 1 := by
    intro x hx y hy
    have hxIV : InIV b0IV x := ⟨by rw [mul_comm]; exact (div_le_iff₀ hS).mp hx.1, by rw [mul_comm]; exact (le_div_iff₀ hS).mp hx.2⟩
    have hyIV : InIV b1IV y := ⟨by rw [mul_comm]; exact (div_le_iff₀ hS).mp hy.1, by rw [mul_comm]; exact (le_div_iff₀ hS).mp hy.2⟩
    have hxU := box_mem_unit hbl0 hbh0 hxIV
    have hyU := box_mem_unit hbl1 hbh1 hyIV
    have hbi := inIV_slot oi hxIV hyIV i
    have hbj := inIV_slot oi hxIV hyIV j
    have hr0_in : InIV r0 √(1 - x ^ 2) := by
      have h := inIV_sqrt (inIV_sub inIV_one (inIV_sq hxIV)) (by simpa only [sq] using (one_sub_sq_pos_of_unit hxU.1 hxU.2).le)
      rw [hr0]; simpa only [sq] using h
    have hr1_in : InIV r1 √(1 - y ^ 2) := by
      have h := inIV_sqrt (inIV_sub inIV_one (inIV_sq hyIV)) (by simpa only [sq] using (one_sub_sq_pos_of_unit hyU.1 hyU.2).le)
      rw [hr1]; simpa only [sq] using h
    have hri := inIV_rSlot_fast oi hr0_in hr1_in i
    have hrj := inIV_rSlot_fast oi hr0_in hr1_in j
    have hcb := inIV_divPos (inIV_sub inIV_Q (inIV_mul hbi hbj)) (inIV_mul hri hrj) hcbDen
    refine ⟨hcb, ?_, ?_⟩
    · have : (-S_val : ℝ) < (S_val : ℝ) * capCosR oi x y e := lt_of_lt_of_le (by exact_mod_cast hcbl) hcb.1
      nlinarith [hS]
    · have : (S_val : ℝ) * capCosR oi x y e < (S_val : ℝ) := lt_of_le_of_lt hcb.2 (by exact_mod_cast hcbh)
      nlinarith [hS]
  have hIcc_box : ∀ {u : ℝ} {l h : ℤ}, InIV ⟨l, h⟩ u ↔ u ∈ Set.Icc ((l : ℝ) / S_val) (h / S_val) := fun {_ _ _} =>
    ⟨fun hu => ⟨(div_le_iff₀ hS).mpr (by rw [mul_comm]; exact hu.1), (le_div_iff₀ hS).mpr (by rw [mul_comm]; exact hu.2)⟩,
     fun hu => ⟨by rw [mul_comm]; exact (div_le_iff₀ hS).mp hu.1, by rw [mul_comm]; exact (le_div_iff₀ hS).mp hu.2⟩⟩
  set cb := ivDivPos (ivSub Q_IV (ivMul (slotIV oi b0IV b1IV i) (slotIV oi b0IV b1IV j)))
    (ivMul (rSlot oi r0 r1 i) (rSlot oi r0 r1 j))
  set rawDen := ivMul PI_IV (ivSqrt (ivSub ivOne (ivSq cb)))
  have hrawDen_in : ∀ x ∈ Set.Icc ((b0l : ℝ) / S_val) (b0h / S_val),
      ∀ y ∈ Set.Icc ((b1l : ℝ) / S_val) (b1h / S_val),
      InIV rawDen (Real.pi * Real.sqrt (1 - capCosR oi x y e ^ 2)) := by
    intro x hx y hy
    rcases hcap_in x hx y hy with ⟨hcb, hc1, hc2⟩
    have hnn : 0 ≤ 1 - capCosR oi x y e ^ 2 := by nlinarith
    have hsq := inIV_sqrt (inIV_sub inIV_one (by convert inIV_sq hcb using 1; ring)) hnn
    exact inIV_mul inIV_PI hsq
  have hg0_in : ∀ x ∈ Set.Icc ((b0l : ℝ) / S_val) (b0h / S_val),
      ∀ y ∈ Set.Icc ((b1l : ℝ) / S_val) (b1h / S_val),
      InIV ((rawEdgeFast oi b0IV b1IV r0 r1 bc0IV bc1IV rc0 rc1 r0_3 r1_3 al_e ah_e e).1.g0) (rawGrad0R oi x y e) := by
    intro x hx y hy
    have hxU := box_mem_unit hbl0 hbh0 (hIcc_box.mpr hx)
    have hyU := box_mem_unit hbl1 hbh1 (hIcc_box.mpr hy)
    have hxIV := hIcc_box.mpr hx; have hyIV := hIcc_box.mpr hy
    have hr0_in : InIV r0 (Real.sqrt (1 - x ^ 2)) := by
      have h := inIV_sqrt (inIV_sub inIV_one (inIV_sq hxIV)) (by simpa only [sq] using (one_sub_sq_pos_of_unit hxU.1 hxU.2).le)
      rw [hr0]; simpa only [sq] using h
    have hr1_in : InIV r1 (Real.sqrt (1 - y ^ 2)) := by
      have h := inIV_sqrt (inIV_sub inIV_one (inIV_sq hyIV)) (by simpa only [sq] using (one_sub_sq_pos_of_unit hyU.1 hyU.2).le)
      rw [hr1]; simpa only [sq] using h
    have hr0_3_in : InIV r0_3 ((Real.sqrt (1 - x ^ 2)) ^ 3) := by
      rw [hr0_3]; convert inIV_mul hr0_in (inIV_sq hr0_in) using 1; ring
    have hbi := inIV_slot oi hxIV hyIV i; have hbj := inIV_slot oi hxIV hyIV j
    have hri := inIV_rSlot_fast oi hr0_in hr1_in i; have hrj := inIV_rSlot_fast oi hr0_in hr1_in j
    have hden0 := hrawDen_in x hx y hy
    set bi := slotIV oi b0IV b1IV i; set bj := slotIV oi b0IV b1IV j
    set ri := rSlot oi r0 r1 i; set rj := rSlot oi r0 r1 j
    unfold rawEdgeFast rawGrad0R; dsimp only
    by_cases hpi : orderPIdx oi i = some 0
    · have hxb := (rSlotR_eq_ite_b0 oi x y i).1 hpi
      have hbi_x : InIV bi x := by rw [← hxb.1]; exact hbi
      have hden_pos : 0 < (ivMul r0_3 rj).l := by
        have h' := hok0; simp only [i, hpi, ↓reduceIte] at h'; exact of_decide_eq_true h'
      have hdiv := inIV_divPos (inIV_sub (inIV_mul inIV_Q hbi_x) hbj) (inIV_mul hr0_3_in hrj) hden_pos
      simp only [i, hpi, ↓reduceIte]
      exact inIV_rawG_of_cp hS hdiv hden0 hrawDen
    · by_cases hpj : orderPIdx oi j = some 0
      · have hxb := (rSlotR_eq_ite_b0 oi x y j).1 hpj
        have hbj_x : InIV bj x := by rw [← hxb.1]; exact hbj
        have hden_pos : 0 < (ivMul r0_3 ri).l := by
          have h' := hok0; simp only [i, j, hpi, hpj, ↓reduceIte] at h'; exact of_decide_eq_true h'
        have hdiv := inIV_divPos (inIV_sub (inIV_mul inIV_Q hbj_x) hbi) (inIV_mul hr0_3_in hri) hden_pos
        simp only [i, j, hpi, hpj, ↓reduceIte]
        exact inIV_rawG_of_cp hS hdiv hden0 hrawDen
      · simp only [i, j, hpi, hpj, ↓reduceIte, beq_self_eq_true, Bool.and_self]
        exact ⟨by simp, by simp⟩
  have hg1_in : ∀ x ∈ Set.Icc ((b0l : ℝ) / S_val) (b0h / S_val),
      ∀ y ∈ Set.Icc ((b1l : ℝ) / S_val) (b1h / S_val),
      InIV ((rawEdgeFast oi b0IV b1IV r0 r1 bc0IV bc1IV rc0 rc1 r0_3 r1_3 al_e ah_e e).1.g1) (rawGrad1R oi x y e) := by
    intro x hx y hy
    have hxU := box_mem_unit hbl0 hbh0 (hIcc_box.mpr hx)
    have hyU := box_mem_unit hbl1 hbh1 (hIcc_box.mpr hy)
    have hxIV := hIcc_box.mpr hx; have hyIV := hIcc_box.mpr hy
    have hr0_in : InIV r0 (Real.sqrt (1 - x ^ 2)) := by
      have h := inIV_sqrt (inIV_sub inIV_one (inIV_sq hxIV)) (by simpa only [sq] using (one_sub_sq_pos_of_unit hxU.1 hxU.2).le)
      rw [hr0]; simpa only [sq] using h
    have hr1_in : InIV r1 (Real.sqrt (1 - y ^ 2)) := by
      have h := inIV_sqrt (inIV_sub inIV_one (inIV_sq hyIV)) (by simpa only [sq] using (one_sub_sq_pos_of_unit hyU.1 hyU.2).le)
      rw [hr1]; simpa only [sq] using h
    have hr1_3_in : InIV r1_3 ((Real.sqrt (1 - y ^ 2)) ^ 3) := by
      rw [hr1_3]; convert inIV_mul hr1_in (inIV_sq hr1_in) using 1; ring
    have hbi := inIV_slot oi hxIV hyIV i; have hbj := inIV_slot oi hxIV hyIV j
    have hri := inIV_rSlot_fast oi hr0_in hr1_in i; have hrj := inIV_rSlot_fast oi hr0_in hr1_in j
    have hden0 := hrawDen_in x hx y hy
    set bi := slotIV oi b0IV b1IV i; set bj := slotIV oi b0IV b1IV j
    set ri := rSlot oi r0 r1 i; set rj := rSlot oi r0 r1 j
    unfold rawEdgeFast rawGrad1R; dsimp only
    by_cases hpi : orderPIdx oi i = some 1
    · have hxb := (rSlotR_eq_ite_b0 oi x y i).2 hpi
      have hbi_y : InIV bi y := by rw [← hxb.1]; exact hbi
      have hden_pos : 0 < (ivMul r1_3 rj).l := by
        have h' := hok1; simp only [i, hpi, ↓reduceIte] at h'; exact of_decide_eq_true h'
      have hdiv := inIV_divPos (inIV_sub (inIV_mul inIV_Q hbi_y) hbj) (inIV_mul hr1_3_in hrj) hden_pos
      simp only [i, hpi, ↓reduceIte]
      exact inIV_rawG_of_cp hS hdiv hden0 hrawDen
    · by_cases hpj : orderPIdx oi j = some 1
      · have hxb := (rSlotR_eq_ite_b0 oi x y j).2 hpj
        have hbj_y : InIV bj y := by rw [← hxb.1]; exact hbj
        have hden_pos : 0 < (ivMul r1_3 ri).l := by
          have h' := hok1; simp only [i, j, hpi, hpj, ↓reduceIte] at h'; exact of_decide_eq_true h'
        have hdiv := inIV_divPos (inIV_sub (inIV_mul inIV_Q hbj_y) hbi) (inIV_mul hr1_3_in hri) hden_pos
        simp only [i, j, hpi, hpj, ↓reduceIte]
        exact inIV_rawG_of_cp hS hdiv hden0 hrawDen
      · simp only [i, j, hpi, hpj, ↓reduceIte, beq_self_eq_true, Bool.and_self]
        exact ⟨by simp, by simp⟩
  have hb0_box := hIcc_box.mp hin.1; have hbc0_box := hIcc_box.mp hbc0_iv
  have hb1_box := hIcc_box.mp hin.2.1; have hbc1_box := hIcc_box.mp hbc1_iv
  obtain ⟨d0, d1, hmvt, hd0_in, hd1_in⟩ := two_var_mvt hb0_box hbc0_box hb1_box hbc1_box
    (fun y hy t ht => hasDerivAt_rawAngR_b0 oi e (box_mem_unit hbl0 hbh0 (hIcc_box.mpr ht))
      (box_mem_unit hbl1 hbh1 (hIcc_box.mpr hy)) (hcap_in t ht y hy).2.1.ne' (hcap_in t ht y hy).2.2.ne)
    (fun x hx t ht => hasDerivAt_rawAngR_b1 oi e (box_mem_unit hbl0 hbh0 (hIcc_box.mpr hx))
      (box_mem_unit hbl1 hbh1 (hIcc_box.mpr ht)) (hcap_in x hx t ht).2.1.ne' (hcap_in x hx t ht).2.2.ne)
    hg0_in hg1_in
  have hcc_in : InIV (ivDivPos (ivSub Q_IV (ivMul (slotIV oi bc0IV bc1IV i) (slotIV oi bc0IV bc1IV j)))
      (ivMul (rSlot oi rc0 rc1 i) (rSlot oi rc0 rc1 j))) (capCosR oi bc0R bc1R e) := by
    have hxU := box_mem_unit hbl0 hbh0 hbc0_iv
    have hyU := box_mem_unit hbl1 hbh1 hbc1_iv
    have hrc0_in : InIV rc0 (Real.sqrt (1 - bc0R ^ 2)) := by
      have h := inIV_sqrt (inIV_sub inIV_one (inIV_sq hbc0_pt)) (by simpa only [sq] using (one_sub_sq_pos_of_unit hxU.1 hxU.2).le)
      rw [hrc0]; simpa only [sq] using h
    have hrc1_in : InIV rc1 (Real.sqrt (1 - bc1R ^ 2)) := by
      have h := inIV_sqrt (inIV_sub inIV_one (inIV_sq hbc1_pt)) (by simpa only [sq] using (one_sub_sq_pos_of_unit hyU.1 hyU.2).le)
      rw [hrc1]; simpa only [sq] using h
    exact inIV_divPos (inIV_sub inIV_Q (inIV_mul (inIV_slot oi hbc0_pt hbc1_pt i) (inIV_slot oi hbc0_pt hbc1_pt j)))
      (inIV_mul (inIV_rSlot_fast oi hrc0_in hrc1_in i) (inIV_rSlot_fast oi hrc0_in hrc1_in j)) hccDen
  have hcc_bnd : -1 < capCosR oi bc0R bc1R e ∧ capCosR oi bc0R bc1R e < 1 :=
    ⟨by have : (-S_val : ℝ) < (S_val : ℝ) * capCosR oi bc0R bc1R e := lt_of_lt_of_le (by exact_mod_cast hccl) hcc_in.1; nlinarith [hS],
     by have : (S_val : ℝ) * capCosR oi bc0R bc1R e < (S_val : ℝ) := lt_of_le_of_lt hcc_in.2 (by exact_mod_cast hcch); nlinarith [hS]⟩
  have harc_c : Real.cos (Real.pi * rawAngR oi bc0R bc1R e) = capCosR oi bc0R bc1R e := by
    unfold rawAngR
    rw [mul_div_cancel₀ _ Real.pi_pos.ne']
    exact Real.cos_arccos hcc_bnd.1.le hcc_bnd.2.le
  have hrawC_01 : 0 ≤ rawAngR oi bc0R bc1R e ∧ rawAngR oi bc0R bc1R e ≤ 1 := by
    unfold rawAngR
    exact ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
           div_le_one_of_le₀ (Real.arccos_le_pi _) Real.pi_pos.le⟩
  have hcp_l := inIV_cp_ptF al_e; have hcp_h := inIV_cp_ptF ah_e
  have hpi := Real.pi_pos
  have hal_le : (al_e : ℝ) ≤ (S_val : ℝ) * rawAngR oi bc0R bc1R e := by
    have hcos_lt : Real.cos (Real.pi * rawAngR oi bc0R bc1R e) < Real.cos (Real.pi * ((al_e : ℝ) / S_val)) := by
      have : (S_val : ℝ) * Real.cos (Real.pi * rawAngR oi bc0R bc1R e) <
          (S_val : ℝ) * Real.cos (Real.pi * ((al_e : ℝ) / S_val)) := by
        rw [harc_c]; exact lt_of_le_of_lt hcc_in.2 (lt_of_lt_of_le (by exact_mod_cast hcc_lt) hcp_l.1)
      exact lt_of_mul_lt_mul_left this hS.le
    have hle := cos_le_cos_diff_bounds (div_nonneg (by exact_mod_cast hal0) hS.le)
      ((div_le_one hS).mpr (by exact_mod_cast le_trans halh hahS)) hrawC_01.1 (by linarith [hrawC_01.2]) hcos_lt.le
    have := mul_le_mul_of_nonneg_left hle.1 hS.le
    have hse : (S_val : ℝ) * ((al_e : ℝ) / S_val) = al_e := by field_simp [hS.ne']
    linarith
  have hah_ge : (S_val : ℝ) * rawAngR oi bc0R bc1R e ≤ ah_e := by
    have hcos_lt : Real.cos (Real.pi * ((ah_e : ℝ) / S_val)) < Real.cos (Real.pi * rawAngR oi bc0R bc1R e) := by
      have : (S_val : ℝ) * Real.cos (Real.pi * ((ah_e : ℝ) / S_val)) <
          (S_val : ℝ) * Real.cos (Real.pi * rawAngR oi bc0R bc1R e) := by
        rw [harc_c]; exact lt_of_le_of_lt hcp_h.2 (lt_of_lt_of_le (by exact_mod_cast hcc_gt) hcc_in.1)
      exact lt_of_mul_lt_mul_left this hS.le
    have hle := cos_le_cos_diff_bounds hrawC_01.1 hrawC_01.2
      (div_nonneg (by exact_mod_cast le_trans hal0 halh) hS.le)
      ((div_le_one hS).mpr (by exact_mod_cast hahS) |>.trans (by norm_num)) hcos_lt.le
    have := mul_le_mul_of_nonneg_left hle.1 hS.le
    have hse : (S_val : ℝ) * ((ah_e : ℝ) / S_val) = ah_e := by field_simp [hS.ne']
    linarith
  have halh_in : InIV ⟨al_e, ah_e⟩ (rawAngR oi bc0R bc1R e) := ⟨hal_le, hah_ge⟩
  have hup_aff : InAff (rawEdgeFast oi b0IV b1IV r0 r1 bc0IV bc1IV rc0 rc1 r0_3 r1_3 al_e ah_e e).1
      (2 - rawAngR oi bc0R bc1R e) d0 d1 :=
    ⟨inIV_sub inIV_two halh_in, hd0_in, hd1_in⟩
  have hdn_aff : InAff (rawEdgeFast oi b0IV b1IV r0 r1 bc0IV bc1IV rc0 rc1 r0_3 r1_3 al_e ah_e e).2.1
      (-rawAngR oi bc0R bc1R e) d0 d1 :=
    ⟨inIV_neg halh_in, hd0_in, hd1_in⟩
  have hb0_U := box_mem_unit hbl0 hbh0 hin.1; have hb1_U := box_mem_unit hbl1 hbh1 hin.2.1
  have hcap_b := hcap_in b0 hb0_box b1 hb1_box
  have hcos_phi : Real.cos (Real.pi * (φ j - φ i)) ≤ Real.cos (Real.pi * rawAngR oi b0 b1 e) := by
    have harc_b : Real.cos (Real.pi * rawAngR oi b0 b1 e) = capCosR oi b0 b1 e := by
      unfold rawAngR; rw [mul_div_cancel₀ _ Real.pi_pos.ne']
      exact Real.cos_arccos hcap_b.2.1.le hcap_b.2.2.le
    rw [harc_b]
    have hri_pos := (orderB_unit_lt_one oi hb0_U hb1_U i).2.1
    have hrj_pos := (orderB_unit_lt_one oi hb0_U hb1_U j).2.1
    have hcap_le := hvc.2.2.2.2.2.2 e
    dsimp only at hcap_le
    have hmul_comm : Real.cos (Real.pi * (φ j - φ i)) * (rSlotR oi b0 b1 i * rSlotR oi b0 b1 j) =
        Real.sqrt (1 - (orderB oi b0 b1 i) ^ 2) * Real.sqrt (1 - (orderB oi b0 b1 j) ^ 2) * Real.cos (Real.pi * (φ j - φ i)) := by
      dsimp only [rSlotR]; ring
    exact (le_div_iff₀ (mul_pos hri_pos hrj_pos)).mpr (by linarith [hcap_le, hmul_comm])
  have hij_lt : i < j := by fin_cases e <;> decide
  have hd0_nn : 0 ≤ φ j - φ i := sub_nonneg.mpr (hvc.2.2.2.2.1 hij_lt.le)
  have hd2_le : φ j - φ i ≤ 2 := by
    have h0 : 0 ≤ φ i := hvc.2.2.2.1 ▸ hvc.2.2.2.2.1 (Fin.zero_le _)
    have h4 : φ j ≤ 2 := le_trans (hvc.2.2.2.2.1 (Fin.le_last _)) hvc.2.2.2.2.2.1
    linarith
  have hraw_b01 : 0 ≤ rawAngR oi b0 b1 e ∧ rawAngR oi b0 b1 e ≤ 1 := by
    unfold rawAngR
    exact ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
           div_le_one_of_le₀ (Real.arccos_le_pi _) Real.pi_pos.le⟩
  have hphi_bds := cos_le_cos_diff_bounds hraw_b01.1 hraw_b01.2 hd0_nn hd2_le hcos_phi
  refine ⟨2 - rawAngR oi bc0R bc1R e, -rawAngR oi bc0R bc1R e, d0, d1, hup_aff, hdn_aff, ?_, ?_⟩
  · have : 2 - rawAngR oi b0 b1 e = (2 - rawAngR oi bc0R bc1R e) + d0 * (b0 - bc0R) + d1 * (b1 - bc1R) := by linarith
    linarith [hphi_bds.2]
  · have : -rawAngR oi b0 b1 e = (-rawAngR oi bc0R bc1R e) + d0 * (b0 - bc0R) + d1 * (b1 - bc1R) := by linarith
    linarith [hphi_bds.1]

private lemma hasDerivAt_softSeven_one_sub_two_sq (x : ℝ) :
    HasDerivAt (fun t => softSeven (1 - 2 * t ^ 2))
      (-(2 * x * softSeven (1 - 2 * x ^ 2))) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t ^ 2) (-4 * x) x := by
    have := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 2)
    exact this.congr_deriv (by ring)
  have h2 := (hasDerivAt_softSeven (1 - 2 * x ^ 2)).comp x h1
  exact h2.congr_deriv (by ring)

private lemma hasDerivAt_epair_var (b r cs : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < 1 - x ^ 2) :
    HasDerivAt (fun t => epairR (Real.sqrt (1 - t ^ 2) * r) (t * b) cs m)
      ((m : ℝ) * (S_val / 2) / S_val *
        ((softSeven (Real.sqrt (1 - x ^ 2) * r * cs + x * b) / 2 +
          softSeven (Real.sqrt (1 - x ^ 2) * r * cs - x * b) / 2) *
          (-(x * r / Real.sqrt (1 - x ^ 2)) * cs) +
        (softSeven (Real.sqrt (1 - x ^ 2) * r * cs + x * b) / 2 -
          softSeven (Real.sqrt (1 - x ^ 2) * r * cs - x * b) / 2) * b)) x := by
  unfold epairR
  have hr := (hasDerivAt_sqrt_one_sub_sq hx.ne').mul_const r
  have hb : HasDerivAt (fun t => t * b) b x := ((hasDerivAt_id' x).mul_const b).congr_deriv (one_mul b)
  have hps : HasDerivAt (fun t => Real.sqrt (1 - t ^ 2) * r * cs + t * b)
      ((-x / Real.sqrt (1 - x ^ 2) * r) * cs + b) x :=
    (hr.mul_const cs).add hb
  have hms : HasDerivAt (fun t => Real.sqrt (1 - t ^ 2) * r * cs - t * b)
      ((-x / Real.sqrt (1 - x ^ 2) * r) * cs - b) x :=
    (hr.mul_const cs).sub hb
  have hf1 := (hasDerivAt_softSeven _).comp x hps
  have hf2 := (hasDerivAt_softSeven _).comp x hms
  have htot := (hf1.add hf2).const_mul ((m : ℝ) / 2)
  refine htot.congr_deriv ?_
  have hS := S_posR
  field_simp [hS.ne']; ring

private lemma hasDerivAt_epair_var_sym (b r cs : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < 1 - x ^ 2) :
    HasDerivAt (fun t => epairR (r * Real.sqrt (1 - t ^ 2)) (b * t) cs m)
      ((m : ℝ) * (S_val / 2) / S_val *
        ((softSeven (r * Real.sqrt (1 - x ^ 2) * cs + b * x) / 2 +
          softSeven (r * Real.sqrt (1 - x ^ 2) * cs - b * x) / 2) *
          (-(x * r / Real.sqrt (1 - x ^ 2)) * cs) +
        (softSeven (r * Real.sqrt (1 - x ^ 2) * cs + b * x) / 2 -
          softSeven (r * Real.sqrt (1 - x ^ 2) * cs - b * x) / 2) * b)) x := by
  have h := hasDerivAt_epair_var b r cs m hx
  have heq : (fun t => epairR (r * Real.sqrt (1 - t ^ 2)) (b * t) cs m) =
      (fun t => epairR (Real.sqrt (1 - t ^ 2) * r) (t * b) cs m) := by
    ext t; simp only [epairR, mul_comm]
  rw [heq]
  convert h using 3 <;> ring_nf

private noncomputable def orbPairR (oi : Fin 2) (b0 b1 : ℝ) (φ : Fin 5 → ℝ) (e : Fin 10) : ℝ :=
  let i := edgeI1 e; let j := edgeI2 e
  epairR (rSlotR oi b0 b1 i * rSlotR oi b0 b1 j) (orderB oi b0 b1 i * orderB oi b0 b1 j)
    (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j)

private noncomputable def beStep0R (oi : Fin 2) (x y : ℝ) (φ : Fin 5 → ℝ) (e : Fin 10) : ℝ :=
  let i := edgeI1 e; let j := edgeI2 e
  let cs := Real.cos (Real.pi * (φ j - φ i))
  let p := rSlotR oi x y i * rSlotR oi x y j
  let c := orderB oi x y i * orderB oi x y j
  let s := p * cs
  let fp := softSeven (s + c) / 2
  let fm := softSeven (s - c) / 2
  let m : ℝ := (orderW oi i * orderW oi j : ℕ)
  if orderPIdx oi i = some 0 then
    m / 2 * ((fp + fm) * (-(x * rSlotR oi x y j / rSlotR oi x y i) * cs) + (fp - fm) * orderB oi x y j)
  else if orderPIdx oi j = some 0 then
    m / 2 * ((fp + fm) * (-(x * rSlotR oi x y i / rSlotR oi x y j) * cs) + (fp - fm) * orderB oi x y i)
  else 0

private noncomputable def beStep1R (oi : Fin 2) (x y : ℝ) (φ : Fin 5 → ℝ) (e : Fin 10) : ℝ :=
  let i := edgeI1 e; let j := edgeI2 e
  let cs := Real.cos (Real.pi * (φ j - φ i))
  let p := rSlotR oi x y i * rSlotR oi x y j
  let c := orderB oi x y i * orderB oi x y j
  let s := p * cs
  let fp := softSeven (s + c) / 2
  let fm := softSeven (s - c) / 2
  let m : ℝ := (orderW oi i * orderW oi j : ℕ)
  if orderPIdx oi i = some 1 then
    m / 2 * ((fp + fm) * (-(y * rSlotR oi x y j / rSlotR oi x y i) * cs) + (fp - fm) * orderB oi x y j)
  else if orderPIdx oi j = some 1 then
    m / 2 * ((fp + fm) * (-(y * rSlotR oi x y i / rSlotR oi x y j) * cs) + (fp - fm) * orderB oi x y i)
  else 0

private lemma hasDerivAt_orbPairR_b0 (oi : Fin 2) {x y : ℝ} (φ : Fin 5 → ℝ) (e : Fin 10)
    (hx : 0 < x ∧ x < 1) (_hy : 0 < y ∧ y < 1) :
    HasDerivAt (fun t => orbPairR oi t y φ e) (beStep0R oi x y φ e) x := by
  unfold orbPairR beStep0R
  set i := edgeI1 e; set j := edgeI2 e
  have hij : i ≠ j := edgeI1_ne_edgeI2 e
  have hxsq : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_unit hx.1 hx.2
  have hS := S_posR
  have hS2 : (((orderW oi i * orderW oi j : ℕ) : ℝ) * (S_val / 2) / S_val) =
      ((orderW oi i * orderW oi j : ℕ) : ℝ) / 2 := by field_simp [hS.ne']
  dsimp only
  split_ifs with hi hj
  · have hjne : orderPIdx oi j ≠ some 0 := orderPIdx_ne hij hi
    have hc : (fun t => epairR (rSlotR oi t y i * rSlotR oi t y j) (orderB oi t y i * orderB oi t y j)
          (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j)) =
          (fun t => epairR (Real.sqrt (1 - t ^ 2) * rSlotR oi x y j) (t * orderB oi x y j)
            (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j)) := by
      ext t
      have hti := (rSlotR_eq_ite_b0 oi t y (edgeI1 e)).1 hi
      have htj := rSlotR_const_b0 oi t x y (edgeI2 e) hjne
      rw [hti.1, hti.2, htj.1, htj.2]
    rw [hc]
    have hd := hasDerivAt_epair_var (orderB oi x y j) (rSlotR oi x y j) (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j) hxsq
    rw [hS2] at hd
    have hxi := (rSlotR_eq_ite_b0 oi x y (edgeI1 e)).1 hi
    refine hd.congr_deriv ?_
    rw [hxi.1, hxi.2]
  · have hc : (fun t => epairR (rSlotR oi t y i * rSlotR oi t y j) (orderB oi t y i * orderB oi t y j)
          (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j)) =
          (fun t => epairR (rSlotR oi x y i * Real.sqrt (1 - t ^ 2)) (orderB oi x y i * t)
            (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j)) := by
      ext t
      have hti := rSlotR_const_b0 oi t x y (edgeI1 e) hi
      have htj := (rSlotR_eq_ite_b0 oi t y (edgeI2 e)).1 hj
      rw [hti.1, hti.2, htj.1, htj.2]
    rw [hc]
    have hd := hasDerivAt_epair_var_sym (orderB oi x y i) (rSlotR oi x y i) (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j) hxsq
    rw [hS2] at hd
    have hxj := (rSlotR_eq_ite_b0 oi x y (edgeI2 e)).1 hj
    refine hd.congr_deriv ?_
    rw [hxj.1, hxj.2]
  · have hc : (fun t => epairR (rSlotR oi t y i * rSlotR oi t y j) (orderB oi t y i * orderB oi t y j)
          (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j)) =
        fun _ => epairR (rSlotR oi x y i * rSlotR oi x y j) (orderB oi x y i * orderB oi x y j)
          (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j) := by
      ext t
      have hti := rSlotR_const_b0 oi t x y (edgeI1 e) hi
      have htj := rSlotR_const_b0 oi t x y (edgeI2 e) hj
      rw [hti.1, hti.2, htj.1, htj.2]
    rw [hc]; exact hasDerivAt_const x _

private lemma hasDerivAt_orbPairR_b1 (oi : Fin 2) {x y : ℝ} (φ : Fin 5 → ℝ) (e : Fin 10)
    (_hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    HasDerivAt (fun t => orbPairR oi x t φ e) (beStep1R oi x y φ e) y := by
  unfold orbPairR beStep1R
  set i := edgeI1 e; set j := edgeI2 e
  have hij : i ≠ j := edgeI1_ne_edgeI2 e
  have hysq : 0 < 1 - y ^ 2 := one_sub_sq_pos_of_unit hy.1 hy.2
  have hS := S_posR
  have hS2 : (((orderW oi i * orderW oi j : ℕ) : ℝ) * (S_val / 2) / S_val) =
      ((orderW oi i * orderW oi j : ℕ) : ℝ) / 2 := by field_simp [hS.ne']
  dsimp only
  split_ifs with hi hj
  · have hjne : orderPIdx oi j ≠ some 1 := orderPIdx_ne hij hi
    have hc : (fun t => epairR (rSlotR oi x t i * rSlotR oi x t j) (orderB oi x t i * orderB oi x t j)
          (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j)) =
          (fun t => epairR (Real.sqrt (1 - t ^ 2) * rSlotR oi x y j) (t * orderB oi x y j)
            (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j)) := by
      ext t
      have hti := (rSlotR_eq_ite_b0 oi x t (edgeI1 e)).2 hi
      have htj := rSlotR_const_b1 oi x t y (edgeI2 e) hjne
      rw [hti.1, hti.2, htj.1, htj.2]
    rw [hc]
    have hd := hasDerivAt_epair_var (orderB oi x y j) (rSlotR oi x y j) (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j) hysq
    rw [hS2] at hd
    have hxi := (rSlotR_eq_ite_b0 oi x y (edgeI1 e)).2 hi
    refine hd.congr_deriv ?_
    rw [hxi.1, hxi.2]
  · have hc : (fun t => epairR (rSlotR oi x t i * rSlotR oi x t j) (orderB oi x t i * orderB oi x t j)
          (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j)) =
          (fun t => epairR (rSlotR oi x y i * Real.sqrt (1 - t ^ 2)) (orderB oi x y i * t)
            (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j)) := by
      ext t
      have hti := rSlotR_const_b1 oi x t y (edgeI1 e) hi
      have htj := (rSlotR_eq_ite_b0 oi x t (edgeI2 e)).2 hj
      rw [hti.1, hti.2, htj.1, htj.2]
    rw [hc]
    have hd := hasDerivAt_epair_var_sym (orderB oi x y i) (rSlotR oi x y i) (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j) hysq
    rw [hS2] at hd
    have hxj := (rSlotR_eq_ite_b0 oi x y (edgeI2 e)).2 hj
    refine hd.congr_deriv ?_
    rw [hxj.1, hxj.2]
  · have hc : (fun t => epairR (rSlotR oi x t i * rSlotR oi x t j) (orderB oi x t i * orderB oi x t j)
          (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j)) =
        fun _ => epairR (rSlotR oi x y i * rSlotR oi x y j) (orderB oi x y i * orderB oi x y j)
          (Real.cos (Real.pi * (φ j - φ i))) (orderW oi i * orderW oi j) := by
      ext t
      have hti := rSlotR_const_b1 oi x t y (edgeI1 e) hi
      have htj := rSlotR_const_b1 oi x t y (edgeI2 e) hj
      rw [hti.1, hti.2, htj.1, htj.2]
    rw [hc]; exact hasDerivAt_const y _

private lemma inIV_beStep (oi : Fin 2) {b0IV b1IV r0 r1 : IV} {Dmat : Fin 20 → ℤ}
    {x y : ℝ} {φ : Fin 5 → ℝ}
    (hx : InIV b0IV x) (hy : InIV b1IV y) (hxU : 0 < x ∧ x < 1) (hyU : 0 < y ∧ y < 1)
    (hr0 : InIV r0 (Real.sqrt (1 - x ^ 2))) (hr1 : InIV r1 (Real.sqrt (1 - y ^ 2)))
    (hr0_pos : 0 < r0.l) (hr1_pos : 0 < r1.l)
    (hD : ∀ e : Fin 10, InIV ⟨(dirEdgeIdx Dmat e).1, (dirEdgeIdx Dmat e).2⟩ (φ (edgeI2 e) - φ (edgeI1 e))) :
    ∀ (es : List (Fin 10)) (acc : IV × IV) (a0 a1 : ℝ),
      InIV acc.1 a0 → InIV acc.2 a1 →
      InIV (es.foldl (beStep oi b0IV b1IV r0 r1 Dmat) acc).1 (a0 + (es.map (beStep0R oi x y φ)).sum) ∧
      InIV (es.foldl (beStep oi b0IV b1IV r0 r1 Dmat) acc).2 (a1 + (es.map (beStep1R oi x y φ)).sum) := by
  intro es
  induction es with
  | nil => intro acc a0 a1 h0 h1; simp [h0, h1]
  | cons e rest ih =>
    intro acc a0 a1 h0 h1
    set i := edgeI1 e; set j := edgeI2 e
    have hbi := inIV_slot oi hx hy i; have hbj := inIV_slot oi hx hy j
    have hri := inIV_rSlot_fast oi hr0 hr1 i; have hrj := inIV_rSlot_fast oi hr0 hr1 j
    have hri_pos : 0 < (rSlot oi r0 r1 i).l := by
      dsimp only [rSlot]
      split
      · unfold ivOne ivC S_val; decide
      · exact hr0_pos
      · exact hr1_pos
    have hrj_pos : 0 < (rSlot oi r0 r1 j).l := by
      dsimp only [rSlot]
      split
      · unfold ivOne ivC S_val; decide
      · exact hr0_pos
      · exact hr1_pos
    have hcs := inIV_cospiF (hD e)
    have hu1 := orderB_unit_lt_one oi hxU hyU i
    have hu2 := orderB_unit_lt_one oi hxU hyU j
    have hriR : InIV (rSlot oi r0 r1 i) (rSlotR oi x y i) := by
      have hr : √(1 - orderB oi x y i ^ 2) = rSlotR oi x y i := by
        rw [show 1 - orderB oi x y i ^ 2 = rSlotR oi x y i ^ 2 by linarith [hu1.2.2], Real.sqrt_sq hu1.2.1.le]
      rw [← hr]; exact hri
    have hrjR : InIV (rSlot oi r0 r1 j) (rSlotR oi x y j) := by
      have hr : √(1 - orderB oi x y j ^ 2) = rSlotR oi x y j := by
        rw [show 1 - orderB oi x y j ^ 2 = rSlotR oi x y j ^ 2 by linarith [hu2.2.2], Real.sqrt_sq hu2.2.1.le]
      rw [← hr]; exact hrj
    have habs := abs_pcs_le_oneF (cs := Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e)))) hu1.2.2 hu2.2.2 (Real.abs_cos_le_one _)
    have hs := inIV_mul (inIV_mul hriR hrjR) hcs
    have hc := inIV_mul hbi hbj
    have hfp : InIV (ivDivConstFast (fhF (ivAdd (ivMul (ivMul (rSlot oi r0 r1 i) (rSlot oi r0 r1 j))
        (cospiF ⟨(dirEdgeIdx Dmat e).1, (dirEdgeIdx Dmat e).2⟩)) (ivMul (slotIV oi b0IV b1IV i) (slotIV oi b0IV b1IV j)))) 2)
        (softSeven (rSlotR oi x y i * rSlotR oi x y j * Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) + orderB oi x y i * orderB oi x y j) / 2) := by
      simpa only [Int.cast_ofNat] using inIV_divConstFast (by decide : (0 : ℤ) < 2) (inIV_fhF (inIV_add hs hc) habs.1)
    have hfm : InIV (ivDivConstFast (fhF (ivSub (ivMul (ivMul (rSlot oi r0 r1 i) (rSlot oi r0 r1 j))
        (cospiF ⟨(dirEdgeIdx Dmat e).1, (dirEdgeIdx Dmat e).2⟩)) (ivMul (slotIV oi b0IV b1IV i) (slotIV oi b0IV b1IV j)))) 2)
        (softSeven (rSlotR oi x y i * rSlotR oi x y j * Real.cos (Real.pi * (φ (edgeI2 e) - φ (edgeI1 e))) - orderB oi x y i * orderB oi x y j) / 2) := by
      simpa only [Int.cast_ofNat] using inIV_divConstFast (by decide : (0 : ℤ) < 2) (inIV_fhF (inIV_sub hs hc) habs.2)
    have hmult : InIV (ivC (((orderW oi i * orderW oi j : ℕ) : ℤ) * (S_val / 2)))
        ((((orderW oi i * orderW oi j : ℕ) : ℝ) / 2)) := by
      apply inIV_c; unfold S_val; push_cast; ring
    have hdi := inIV_mul hmult (inIV_add (inIV_mul (inIV_add hfp hfm)
      (inIV_mul (inIV_neg (inIV_divPos (inIV_mul hbi hrjR) hriR hri_pos)) hcs)) (inIV_mul (inIV_sub hfp hfm) hbj))
    have hdj := inIV_mul hmult (inIV_add (inIV_mul (inIV_add hfp hfm)
      (inIV_mul (inIV_neg (inIV_divPos (inIV_mul hbj hriR) hrjR hrj_pos)) hcs)) (inIV_mul (inIV_sub hfp hfm) hbi))
    have hij := edgeI1_ne_edgeI2 e
    have opt0_none : ((none : Option (Fin 2)) = some 0) = False := eq_false (by decide)
    have opt0_one : ((some (1 : Fin 2)) = some 0) = False := eq_false (by decide)
    have opt0_zero : ((some (0 : Fin 2)) = some 0) = True := eq_true rfl
    have opt1_none : ((none : Option (Fin 2)) = some 1) = False := eq_false (by decide)
    have opt1_zero : ((some (0 : Fin 2)) = some 1) = False := eq_false (by decide)
    have opt1_one : ((some (1 : Fin 2)) = some 1) = True := eq_true rfl
    have hstep0 : InIV ((beStep oi b0IV b1IV r0 r1 Dmat acc e).1) (a0 + beStep0R oi x y φ e) := by
      unfold beStep beStep0R; dsimp only
      rcases hpi : orderPIdx oi (edgeI1 e) with _ | pi <;> rcases hpj : orderPIdx oi (edgeI2 e) with _ | pj
      · dsimp only; simp only [opt0_none, ↓reduceIte, add_zero]; exact h0
      · fin_cases pj
        · dsimp only
          have hpj' : orderPIdx oi j = some 0 := hpj
          have hbj_eq : orderB oi x y j = x := ((rSlotR_eq_ite_b0 oi x y j).1 (by simp [hpj'])).1
          have hsub : -(orderB oi x y j * rSlotR oi x y i / rSlotR oi x y j) = -(x * rSlotR oi x y i / rSlotR oi x y j) := by rw [hbj_eq]
          rw [hsub] at hdj
          simp only [Fin.zero_eta, opt0_none, ↓reduceIte]
          exact inIV_add h0 hdj
        · dsimp only; simp only [Fin.mk_one, opt0_none, opt0_one, ↓reduceIte, add_zero]; exact h0
      · fin_cases pi
        · dsimp only
          have hpi' : orderPIdx oi i = some 0 := hpi
          have hbi_eq : orderB oi x y i = x := ((rSlotR_eq_ite_b0 oi x y i).1 (by simp [hpi'])).1
          have hsub : -(orderB oi x y i * rSlotR oi x y j / rSlotR oi x y i) = -(x * rSlotR oi x y j / rSlotR oi x y i) := by rw [hbi_eq]
          rw [hsub] at hdi
          simp only [Fin.zero_eta, ↓reduceIte]
          exact inIV_add h0 hdi
        · dsimp only; simp only [Fin.mk_one, opt0_none, opt0_one, ↓reduceIte, add_zero]; exact h0
      · fin_cases pi <;> fin_cases pj
        · have hpi' : orderPIdx oi i = some 0 := hpi
          have hpj' : orderPIdx oi j = some 0 := hpj
          exact absurd (orderPIdx_ne hij hpi' hpj') (by simp)
        · dsimp only
          have hpi' : orderPIdx oi i = some 0 := hpi
          have hbi_eq : orderB oi x y i = x := ((rSlotR_eq_ite_b0 oi x y i).1 (by simp [hpi'])).1
          have hsub : -(orderB oi x y i * rSlotR oi x y j / rSlotR oi x y i) = -(x * rSlotR oi x y j / rSlotR oi x y i) := by rw [hbi_eq]
          rw [hsub] at hdi
          simp only [Fin.zero_eta, ↓reduceIte]
          exact inIV_add h0 hdi
        · dsimp only
          have hpj' : orderPIdx oi j = some 0 := hpj
          have hbj_eq : orderB oi x y j = x := ((rSlotR_eq_ite_b0 oi x y j).1 (by simp [hpj'])).1
          have hsub : -(orderB oi x y j * rSlotR oi x y i / rSlotR oi x y j) = -(x * rSlotR oi x y i / rSlotR oi x y j) := by rw [hbj_eq]
          rw [hsub] at hdj
          simp only [Fin.zero_eta, Fin.mk_one, opt0_one, ↓reduceIte]
          exact inIV_add h0 hdj
        · have hpi' : orderPIdx oi i = some 1 := hpi
          have hpj' : orderPIdx oi j = some 1 := hpj
          exact absurd (orderPIdx_ne hij hpi' hpj') (by simp)
    have hstep1 : InIV ((beStep oi b0IV b1IV r0 r1 Dmat acc e).2) (a1 + beStep1R oi x y φ e) := by
      unfold beStep beStep1R; dsimp only
      rcases hpi : orderPIdx oi (edgeI1 e) with _ | pi <;> rcases hpj : orderPIdx oi (edgeI2 e) with _ | pj
      · dsimp only; simp only [opt1_none, ↓reduceIte, add_zero]; exact h1
      · fin_cases pj
        · dsimp only; simp only [Fin.zero_eta, opt1_none, opt1_zero, ↓reduceIte, add_zero]; exact h1
        · dsimp only
          have hpj' : orderPIdx oi j = some 1 := hpj
          have hbj_eq : orderB oi x y j = y := ((rSlotR_eq_ite_b0 oi x y j).2 (by simp [hpj'])).1
          have hsub : -(orderB oi x y j * rSlotR oi x y i / rSlotR oi x y j) = -(y * rSlotR oi x y i / rSlotR oi x y j) := by rw [hbj_eq]
          rw [hsub] at hdj
          simp only [Fin.mk_one, opt1_none, ↓reduceIte]
          exact inIV_add h1 hdj
      · fin_cases pi
        · dsimp only; simp only [Fin.zero_eta, opt1_none, opt1_zero, ↓reduceIte, add_zero]; exact h1
        · dsimp only
          have hpi' : orderPIdx oi i = some 1 := hpi
          have hbi_eq : orderB oi x y i = y := ((rSlotR_eq_ite_b0 oi x y i).2 (by simp [hpi'])).1
          have hsub : -(orderB oi x y i * rSlotR oi x y j / rSlotR oi x y i) = -(y * rSlotR oi x y j / rSlotR oi x y i) := by rw [hbi_eq]
          rw [hsub] at hdi
          simp only [Fin.mk_one, ↓reduceIte]
          exact inIV_add h1 hdi
      · fin_cases pi <;> fin_cases pj
        · have hpi' : orderPIdx oi i = some 0 := hpi
          have hpj' : orderPIdx oi j = some 0 := hpj
          exact absurd (orderPIdx_ne hij hpi' hpj') (by simp)
        · dsimp only
          have hpj' : orderPIdx oi j = some 1 := hpj
          have hbj_eq : orderB oi x y j = y := ((rSlotR_eq_ite_b0 oi x y j).2 (by simp [hpj'])).1
          have hsub : -(orderB oi x y j * rSlotR oi x y i / rSlotR oi x y j) = -(y * rSlotR oi x y i / rSlotR oi x y j) := by rw [hbj_eq]
          rw [hsub] at hdj
          simp only [Fin.zero_eta, Fin.mk_one, opt1_zero, ↓reduceIte]
          exact inIV_add h1 hdj
        · dsimp only
          have hpi' : orderPIdx oi i = some 1 := hpi
          have hbi_eq : orderB oi x y i = y := ((rSlotR_eq_ite_b0 oi x y i).2 (by simp [hpi'])).1
          have hsub : -(orderB oi x y i * rSlotR oi x y j / rSlotR oi x y i) = -(y * rSlotR oi x y j / rSlotR oi x y i) := by rw [hbi_eq]
          rw [hsub] at hdi
          simp only [Fin.mk_one, ↓reduceIte]
          exact inIV_add h1 hdi
        · have hpi' : orderPIdx oi i = some 1 := hpi
          have hpj' : orderPIdx oi j = some 1 := hpj
          exact absurd (orderPIdx_ne hij hpi' hpj') (by simp)
    have hrec := ih (beStep oi b0IV b1IV r0 r1 Dmat acc e) (a0 + beStep0R oi x y φ e) (a1 + beStep1R oi x y φ e) hstep0 hstep1
    simpa only [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using hrec

private lemma sum_finRange_10 (f : Fin 10 → ℝ) :
    ((List.finRange 10).map f).sum = ∑ e : Fin 10, f e := by
  simp [Fin.sum_univ_succ, List.finRange]

private lemma beAffFast_sound {oi : Fin 2} {b0l b0h b1l b1h bc0 bc1 : ℤ} {r0 r1 : IV}
    {Dmat : Fin 20 → ℤ} {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hbv : boxValid b0l b0h b1l b1h = true)
    (hr0 : r0 = ivSqrt (ivSub ivOne (ivSq ⟨b0l, b0h⟩))) (hr1 : r1 = ivSqrt (ivSub ivOne (ivSq ⟨b1l, b1h⟩)))
    (hr0_pos : 0 < r0.l) (hr1_pos : 0 < r1.l)
    (hbc0_mem : b0l ≤ bc0 ∧ bc0 ≤ b0h) (hbc1_mem : b1l ≤ bc1 ∧ bc1 ≤ b1h)
    (hD : ∀ e : Fin 10, InIV ⟨(dirEdgeIdx Dmat e).1, (dirEdgeIdx Dmat e).2⟩ (φ (edgeI2 e) - φ (edgeI1 e)))
    (hin : InBox b0l b0h b1l b1h b0 b1) :
    let be := beAffFast oi ⟨b0l, b0h⟩ ⟨b1l, b1h⟩ r0 r1 (ivC bc0) (ivC bc1) Dmat
    let bc0R : ℝ := (bc0 : ℝ) / S_val
    let bc1R : ℝ := (bc1 : ℝ) / S_val
    ∃ d0 d1 : ℝ, InIV be.g0 d0 ∧ InIV be.g1 d1 ∧
      InIV be.v (softSeven (1 - 2 * bc0R ^ 2) + softSeven (1 - 2 * bc1R ^ 2)) ∧
      orbitEnergy oi b0 b1 φ - orbitEnergy oi bc0R bc1R φ = d0 * (b0 - bc0R) + d1 * (b1 - bc1R) := by
  have hS := S_posR
  have hbv' := hbv; unfold boxValid at hbv'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbv'
  rcases hbv' with ⟨⟨⟨⟨⟨hbl0, _⟩, h01hh⟩, hbl1⟩, _⟩, hbh1⟩
  have hbh0 : b0h ≤ bh_val := le_trans h01hh hbh1
  set b0IV : IV := ⟨b0l, b0h⟩; set b1IV : IV := ⟨b1l, b1h⟩
  set bc0R : ℝ := (bc0 : ℝ) / S_val; set bc1R : ℝ := (bc1 : ℝ) / S_val
  have hIcc_box : ∀ {u : ℝ} {l h : ℤ}, InIV ⟨l, h⟩ u ↔ u ∈ Set.Icc ((l : ℝ) / S_val) (h / S_val) :=
    fun {_ _ _} => inIV_iff_Icc
  have hbc0_iv : InIV b0IV bc0R := ⟨by dsimp only [b0IV, bc0R]; rw [mul_div_cancel₀ _ hS.ne']; exact_mod_cast hbc0_mem.1,
    by dsimp only [b0IV, bc0R]; rw [mul_div_cancel₀ _ hS.ne']; exact_mod_cast hbc0_mem.2⟩
  have hbc1_iv : InIV b1IV bc1R := ⟨by dsimp only [b1IV, bc1R]; rw [mul_div_cancel₀ _ hS.ne']; exact_mod_cast hbc1_mem.1,
    by dsimp only [b1IV, bc1R]; rw [mul_div_cancel₀ _ hS.ne']; exact_mod_cast hbc1_mem.2⟩
  have hbc0U := box_mem_unit hbl0 hbh0 hbc0_iv
  have hbc1U := box_mem_unit hbl1 hbh1 hbc1_iv
  have hbc0_pt : InIV (ivC bc0) bc0R := inIV_c bc0 bc0R (by dsimp only [bc0R]; field_simp [hS.ne'])
  have hbc1_pt : InIV (ivC bc1) bc1R := inIV_c bc1 bc1R (by dsimp only [bc1R]; field_simp [hS.ne'])
  have hv_in : InIV (beAffFast oi b0IV b1IV r0 r1 (ivC bc0) (ivC bc1) Dmat).v
      (softSeven (1 - 2 * bc0R ^ 2) + softSeven (1 - 2 * bc1R ^ 2)) := by
    unfold beAffFast; dsimp only
    have h0sq : InIV (ivSub ivOne (ivMul ivTwo (ivSq (ivC bc0)))) (1 - 2 * bc0R ^ 2) := by
      convert inIV_sub inIV_one (inIV_mul inIV_two (inIV_sq hbc0_pt)) using 1; ring
    have h1sq : InIV (ivSub ivOne (ivMul ivTwo (ivSq (ivC bc1)))) (1 - 2 * bc1R ^ 2) := by
      convert inIV_sub inIV_one (inIV_mul inIV_two (inIV_sq hbc1_pt)) using 1; ring
    exact inIV_add (inIV_fhF h0sq (abs_le.mpr ⟨by nlinarith [hbc0U.1, hbc0U.2], by nlinarith [hbc0U.1]⟩))
      (inIV_fhF h1sq (abs_le.mpr ⟨by nlinarith [hbc1U.1, hbc1U.2], by nlinarith [hbc1U.1]⟩))
  have horb_eq : ∀ x y, orbitEnergy oi x y φ =
      softSeven (1 - 2 * x ^ 2) + softSeven (1 - 2 * y ^ 2) + ∑ e : Fin 10, orbPairR oi x y φ e := fun _ _ => rfl
  have hd0_orb : ∀ y ∈ Set.Icc ((b1l : ℝ) / S_val) (b1h / S_val),
      ∀ t ∈ Set.Icc ((b0l : ℝ) / S_val) (b0h / S_val),
      HasDerivAt (fun x => orbitEnergy oi x y φ)
        (-(2 * t * softSeven (1 - 2 * t ^ 2)) + ∑ e : Fin 10, beStep0R oi t y φ e) t := by
    intro y hy t ht
    have htU := box_mem_unit hbl0 hbh0 (hIcc_box.mpr ht)
    have hyU := box_mem_unit hbl1 hbh1 (hIcc_box.mpr hy)
    have hs1 := (hasDerivAt_softSeven_one_sub_two_sq t).add (hasDerivAt_const t (softSeven (1 - 2 * y ^ 2)))
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 10))) fun e _ =>
      hasDerivAt_orbPairR_b0 oi φ e htU hyU
    exact ((hs1.add hsum).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp only [horb_eq, Pi.add_apply, Finset.sum_apply])
  have hd1_orb : ∀ x ∈ Set.Icc ((b0l : ℝ) / S_val) (b0h / S_val),
      ∀ t ∈ Set.Icc ((b1l : ℝ) / S_val) (b1h / S_val),
      HasDerivAt (fun y => orbitEnergy oi x y φ)
        (-(2 * t * softSeven (1 - 2 * t ^ 2)) + ∑ e : Fin 10, beStep1R oi x t φ e) t := by
    intro x hx t ht
    have hxU := box_mem_unit hbl0 hbh0 (hIcc_box.mpr hx)
    have htU := box_mem_unit hbl1 hbh1 (hIcc_box.mpr ht)
    have hs1 := (hasDerivAt_const t (softSeven (1 - 2 * x ^ 2))).add (hasDerivAt_softSeven_one_sub_two_sq t)
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 10))) fun e _ =>
      hasDerivAt_orbPairR_b1 oi φ e hxU htU
    exact ((hs1.add hsum).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp only [horb_eq, Pi.add_apply, Finset.sum_apply])
  have hg_in : ∀ x ∈ Set.Icc ((b0l : ℝ) / S_val) (b0h / S_val),
      ∀ y ∈ Set.Icc ((b1l : ℝ) / S_val) (b1h / S_val),
      InIV (beAffFast oi b0IV b1IV r0 r1 (ivC bc0) (ivC bc1) Dmat).g0
        (-(2 * x * softSeven (1 - 2 * x ^ 2)) + ∑ e : Fin 10, beStep0R oi x y φ e) ∧
      InIV (beAffFast oi b0IV b1IV r0 r1 (ivC bc0) (ivC bc1) Dmat).g1
        (-(2 * y * softSeven (1 - 2 * y ^ 2)) + ∑ e : Fin 10, beStep1R oi x y φ e) := by
    intro x hx y hy
    have hxIV := hIcc_box.mpr hx; have hyIV := hIcc_box.mpr hy
    have hxU := box_mem_unit hbl0 hbh0 hxIV; have hyU := box_mem_unit hbl1 hbh1 hyIV
    have hr0_in : InIV r0 (Real.sqrt (1 - x ^ 2)) := by
      rw [hr0]; exact inIV_sqrt (by convert inIV_sub inIV_one (inIV_sq hxIV) using 1; ring) (one_sub_sq_pos_of_unit hxU.1 hxU.2).le
    have hr1_in : InIV r1 (Real.sqrt (1 - y ^ 2)) := by
      rw [hr1]; exact inIV_sqrt (by convert inIV_sub inIV_one (inIV_sq hyIV) using 1; ring) (one_sub_sq_pos_of_unit hyU.1 hyU.2).le
    have h0sq : InIV (ivSub ivOne (ivMul ivTwo (ivSq b0IV))) (1 - 2 * x ^ 2) := by
      convert inIV_sub inIV_one (inIV_mul inIV_two (inIV_sq hxIV)) using 1; ring
    have h1sq : InIV (ivSub ivOne (ivMul ivTwo (ivSq b1IV))) (1 - 2 * y ^ 2) := by
      convert inIV_sub inIV_one (inIV_mul inIV_two (inIV_sq hyIV)) using 1; ring
    have hg0_init : InIV (ivNeg (ivMul (ivMul ivTwo b0IV) (fhF (ivSub ivOne (ivMul ivTwo (ivSq b0IV))))))
        (-(2 * x * softSeven (1 - 2 * x ^ 2))) :=
      inIV_neg (inIV_mul (inIV_mul inIV_two hxIV)
        (inIV_fhF h0sq (abs_le.mpr ⟨by nlinarith [hxU.1, hxU.2], by nlinarith [hxU.1]⟩)))
    have hg1_init : InIV (ivNeg (ivMul (ivMul ivTwo b1IV) (fhF (ivSub ivOne (ivMul ivTwo (ivSq b1IV))))))
        (-(2 * y * softSeven (1 - 2 * y ^ 2))) :=
      inIV_neg (inIV_mul (inIV_mul inIV_two hyIV)
        (inIV_fhF h1sq (abs_le.mpr ⟨by nlinarith [hyU.1, hyU.2], by nlinarith [hyU.1]⟩)))
    have hfold := inIV_beStep oi hxIV hyIV hxU hyU hr0_in hr1_in hr0_pos hr1_pos hD
      (List.finRange 10)
      (ivNeg (ivMul (ivMul ivTwo b0IV) (fhF (ivSub ivOne (ivMul ivTwo (ivSq b0IV))))),
       ivNeg (ivMul (ivMul ivTwo b1IV) (fhF (ivSub ivOne (ivMul ivTwo (ivSq b1IV))))))
      (-(2 * x * softSeven (1 - 2 * x ^ 2))) (-(2 * y * softSeven (1 - 2 * y ^ 2))) hg0_init hg1_init
    unfold beAffFast; dsimp only
    rw [sum_finRange_10, sum_finRange_10] at hfold
    exact hfold
  obtain ⟨d0, d1, hmvt, hd0_in, hd1_in⟩ := two_var_mvt (hIcc_box.mp hin.1) (hIcc_box.mp hbc0_iv)
    (hIcc_box.mp hin.2.1) (hIcc_box.mp hbc1_iv) hd0_orb hd1_orb
    (fun x hx y hy => (hg_in x hx y hy).1) (fun x hx y hy => (hg_in x hx y hy).2)
  exact ⟨d0, d1, hd0_in, hd1_in, hv_in, hmvt⟩

private noncomputable def hlTermR (oi : Fin 2) (bc0R bc1R : ℝ) (ref : Fin 5 → ℤ) (g0 : Fin 10 → ℤ)
    (φ : Fin 5 → ℝ) (e : Fin 10) : ℝ :=
  let i := edgeI1 e; let j := edgeI2 e
  let zR : ℝ := ((ref j - ref i : ℤ) : ℝ) / S_val
  let dR : ℝ := φ j - φ i
  let p := rSlotR oi bc0R bc1R i * rSlotR oi bc0R bc1R j
  let c := orderB oi bc0R bc1R i * orderB oi bc0R bc1R j
  let m := orderW oi i * orderW oi j
  let vvR := epairR p c (Real.cos (Real.pi * zR)) m
  let gradR := -Real.pi * p * Real.sin (Real.pi * zR) * vvR / 2
  let g0R : ℝ := (g0 e : ℝ) / S_val
  vvR - g0R * zR + (gradR - g0R) * (dR - zR)

private lemma hlStep_sound (oi : Fin 2) {bc0 bc1 : ℤ} {rc0 rc1 : IV}
    {ref : Fin 5 → ℤ} {g0 Hlo : Fin 10 → ℤ} {Dmat : Fin 20 → ℤ} {φ : Fin 5 → ℝ}
    (hbc0U : 0 < (bc0 : ℝ) / S_val ∧ (bc0 : ℝ) / S_val < 1)
    (hbc1U : 0 < (bc1 : ℝ) / S_val ∧ (bc1 : ℝ) / S_val < 1)
    (hrc0 : rc0 = ivSqrt (ivSub ivOne (ivSq (ivC bc0))))
    (hrc1 : rc1 = ivSqrt (ivSub ivOne (ivSq (ivC bc1))))
    (hD : ∀ e : Fin 10, InIV ⟨(dirEdgeIdx Dmat e).1, (dirEdgeIdx Dmat e).2⟩ (φ (edgeI2 e) - φ (edgeI1 e))) :
    ∀ (es : List (Fin 10)) (st : Bool × IV) (accR : ℝ),
      st.1 = true → InIV st.2 accR →
      (es.foldl (hlStep oi (ivC bc0) (ivC bc1) rc0 rc1 ref g0 Hlo Dmat (ivSq PI_IV)) st).1 = true →
      InIV (es.foldl (hlStep oi (ivC bc0) (ivC bc1) rc0 rc1 ref g0 Hlo Dmat (ivSq PI_IV)) st).2
        (accR + (es.map (hlTermR oi ((bc0 : ℝ) / S_val) ((bc1 : ℝ) / S_val) ref g0 φ)).sum) ∧
      ∀ e ∈ es, ∀ ψ : ℝ,
        ψ ∈ Set.Icc (min (φ (edgeI2 e) - φ (edgeI1 e)) (((ref (edgeI2 e) - ref (edgeI1 e) : ℤ) : ℝ) / S_val))
          (max (φ (edgeI2 e) - φ (edgeI1 e)) (((ref (edgeI2 e) - ref (edgeI1 e) : ℤ) : ℝ) / S_val)) →
        (Hlo e : ℝ) / S_val ≤ epairR (rSlotR oi ((bc0 : ℝ) / S_val) ((bc1 : ℝ) / S_val) (edgeI1 e) *
          rSlotR oi ((bc0 : ℝ) / S_val) ((bc1 : ℝ) / S_val) (edgeI2 e))
          (orderB oi ((bc0 : ℝ) / S_val) ((bc1 : ℝ) / S_val) (edgeI1 e) *
          orderB oi ((bc0 : ℝ) / S_val) ((bc1 : ℝ) / S_val) (edgeI2 e))
          (Real.cos (Real.pi * ψ)) (orderW oi (edgeI1 e) * orderW oi (edgeI2 e)) * Real.pi ^ 2 *
          ((rSlotR oi ((bc0 : ℝ) / S_val) ((bc1 : ℝ) / S_val) (edgeI1 e) *
            rSlotR oi ((bc0 : ℝ) / S_val) ((bc1 : ℝ) / S_val) (edgeI2 e)) ^ 2 *
            (1 - Real.cos (Real.pi * ψ) ^ 2) / 4 -
           (rSlotR oi ((bc0 : ℝ) / S_val) ((bc1 : ℝ) / S_val) (edgeI1 e) *
            rSlotR oi ((bc0 : ℝ) / S_val) ((bc1 : ℝ) / S_val) (edgeI2 e)) *
            Real.cos (Real.pi * ψ) / 2) := by
  have hS := S_posR
  set bc0R : ℝ := (bc0 : ℝ) / S_val; set bc1R : ℝ := (bc1 : ℝ) / S_val
  have hbc0_pt : InIV (ivC bc0) bc0R := inIV_c bc0 bc0R (by dsimp only [bc0R]; field_simp [hS.ne'])
  have hbc1_pt : InIV (ivC bc1) bc1R := inIV_c bc1 bc1R (by dsimp only [bc1R]; field_simp [hS.ne'])
  have hrc0_in : InIV rc0 (Real.sqrt (1 - bc0R ^ 2)) := by
    rw [hrc0]; exact inIV_sqrt (by convert inIV_sub inIV_one (inIV_sq hbc0_pt) using 1; ring) (one_sub_sq_pos_of_unit hbc0U.1 hbc0U.2).le
  have hrc1_in : InIV rc1 (Real.sqrt (1 - bc1R ^ 2)) := by
    rw [hrc1]; exact inIV_sqrt (by convert inIV_sub inIV_one (inIV_sq hbc1_pt) using 1; ring) (one_sub_sq_pos_of_unit hbc1U.1 hbc1U.2).le
  intro es
  induction es with
  | nil =>
    intro st accR _ hacc _
    refine ⟨by simpa using hacc, fun e he => by simp at he⟩
  | cons e rest ih =>
    intro st accR hst1 hacc hfold1
    have hst_stay : ∀ (l : List (Fin 10)) (s0 : Bool × IV),
        (l.foldl (hlStep oi (ivC bc0) (ivC bc1) rc0 rc1 ref g0 Hlo Dmat (ivSq PI_IV)) s0).1 = true →
        s0.1 = true := by
      intro l
      induction l with
      | nil => intro s0 hs0; exact hs0
      | cons x xs ihl =>
        intro s0 hs0
        have hstep := ihl _ hs0
        unfold hlStep at hstep
        simp only [Bool.and_eq_true] at hstep
        exact hstep.1.1
    have hstep1 : (hlStep oi (ivC bc0) (ivC bc1) rc0 rc1 ref g0 Hlo Dmat (ivSq PI_IV) st e).1 = true :=
      hst_stay rest _ hfold1
    have hstep1' := hstep1
    unfold hlStep at hstep1'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep1'
    rcases hstep1' with ⟨⟨_, hdj⟩, hHlo⟩
    set i := edgeI1 e; set j := edgeI2 e
    set dj := dirEdgeIdx Dmat e
    set z := ref j - ref i
    set d_iv : IV := ⟨min dj.1 z, max dj.2 z⟩
    set rci := rSlot oi rc0 rc1 i; set rcj := rSlot oi rc0 rc1 j
    set bci := slotIV oi (ivC bc0) (ivC bc1) i; set bcj := slotIV oi (ivC bc0) (ivC bc1) j
    have hrci := inIV_rSlot_fast oi hrc0_in hrc1_in i
    have hrcj := inIV_rSlot_fast oi hrc0_in hrc1_in j
    have hbci := inIV_slot oi hbc0_pt hbc1_pt i
    have hbcj := inIV_slot oi hbc0_pt hbc1_pt j
    have hui := orderB_unit_lt_one oi hbc0U hbc1U i
    have huj := orderB_unit_lt_one oi hbc0U hbc1U j
    set zR : ℝ := (z : ℝ) / S_val
    set dR : ℝ := φ j - φ i
    have hz_in : InIV (ivC z) zR := inIV_c z zR (by dsimp only [zR]; field_simp [hS.ne'])
    have hDe := hD e
    have hterm_in : InIV (hlStep oi (ivC bc0) (ivC bc1) rc0 rc1 ref g0 Hlo Dmat (ivSq PI_IV) st e).2
        (accR + hlTermR oi bc0R bc1R ref g0 φ e) := by
      unfold hlStep hlTermR; dsimp only
      have hrci' : InIV rci (rSlotR oi bc0R bc1R i) := by rw [rSlotR_eq_sqrt]; exact hrci
      have hrcj' : InIV rcj (rSlotR oi bc0R bc1R j) := by rw [rSlotR_eq_sqrt]; exact hrcj
      have hv_in := inIV_epairF (m := orderW oi i * orderW oi j) hui.2.2 huj.2.2
        (Real.abs_cos_le_one _) (inIV_mul hrci' hrcj') (inIV_mul hbci hbcj) (inIV_cp_ptF z)
      have hgrad_in : InIV (ivDivConstFast (ivMul (ivNeg PI_IV) (ivMul (ivMul rci rcj) (ivMul (cp_ptF (S_val / 2 - z))
          (epairF (ivMul rci rcj) (ivMul bci bcj) (cp_ptF z) (orderW oi i * orderW oi j : ℕ))))) 2)
          (-Real.pi * (rSlotR oi bc0R bc1R i * rSlotR oi bc0R bc1R j) * Real.sin (Real.pi * zR) *
            epairR (rSlotR oi bc0R bc1R i * rSlotR oi bc0R bc1R j)
              (orderB oi bc0R bc1R i * orderB oi bc0R bc1R j) (Real.cos (Real.pi * zR))
              (orderW oi i * orderW oi j) / 2) := by
        have hm := inIV_mul (inIV_neg inIV_PI)
          (inIV_mul (inIV_mul hrci' hrcj') (inIV_mul (inIV_sinpiPt z) hv_in))
        convert inIV_divConstFast (by decide : (0 : ℤ) < 2) hm using 1; ring
      have hg0_in : InIV (ivC (g0 e)) ((g0 e : ℝ) / S_val) :=
        inIV_c (g0 e) ((g0 e : ℝ) / S_val) (by field_simp [hS.ne'])
      have hdz_in : InIV (ivSub ⟨dj.1, dj.2⟩ (ivC z)) (dR - zR) := inIV_sub hDe hz_in
      exact inIV_add hacc (inIV_add (inIV_sub hv_in (inIV_mul hg0_in hz_in))
        (inIV_mul (inIV_sub hgrad_in hg0_in) hdz_in))
    have hrec := ih _ (accR + hlTermR oi bc0R bc1R ref g0 φ e) hstep1 hterm_in hfold1
    refine ⟨by simpa only [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using hrec.1, ?_⟩
    intro e' he' ψ hψ
    simp only [List.mem_cons] at he'
    rcases he' with rfl | he'
    · have hd_iv : InIV d_iv dR := ⟨le_trans (by exact_mod_cast min_le_left dj.1 z) hDe.1,
        le_trans hDe.2 (by exact_mod_cast le_max_left dj.2 z)⟩
      have hz_iv : InIV d_iv zR := ⟨le_trans (by exact_mod_cast min_le_right dj.1 z) hz_in.1,
        le_trans hz_in.2 (by exact_mod_cast le_max_right dj.2 z)⟩
      have hψ_iv : InIV d_iv ψ := by
        have hmin_le : (d_iv.l : ℝ) ≤ (S_val : ℝ) * min dR zR := by
          rw [mul_min_of_nonneg _ _ hS.le]; exact le_min hd_iv.1 hz_iv.1
        have hmax_ge : (S_val : ℝ) * max dR zR ≤ (d_iv.h : ℝ) := by
          rw [mul_max_of_nonneg _ _ hS.le]; exact max_le hd_iv.2 hz_iv.2
        exact ⟨le_trans hmin_le (mul_le_mul_of_nonneg_left hψ.1 hS.le),
          le_trans (mul_le_mul_of_nonneg_left hψ.2 hS.le) hmax_ge⟩
      have hcs := inIV_cospiF hψ_iv
      have ht1 : InIV (ivSub ivOne (ivSq (cospiF d_iv))) (1 - Real.cos (Real.pi * ψ) ^ 2) := by
        convert inIV_sub inIV_one (inIV_sq hcs) using 1; ring
      have hrci' : InIV rci (rSlotR oi bc0R bc1R i) := by rw [rSlotR_eq_sqrt]; exact hrci
      have hrcj' : InIV rcj (rSlotR oi bc0R bc1R j) := by rw [rSlotR_eq_sqrt]; exact hrcj
      have hp := inIV_mul hrci' hrcj'
      have hc := inIV_mul hbci hbcj
      have hp2 : InIV (ivSq (ivMul rci rcj)) ((rSlotR oi bc0R bc1R i * rSlotR oi bc0R bc1R j) ^ 2) := by
        convert inIV_sq hp using 1; ring
      have ht2 : InIV (ivSub (ivDivConstFast (ivMul (ivSq (ivMul rci rcj)) (ivSub ivOne (ivSq (cospiF d_iv)))) 4)
            (ivDivConstFast (ivMul (ivMul rci rcj) (cospiF d_iv)) 2))
          ((rSlotR oi bc0R bc1R i * rSlotR oi bc0R bc1R j) ^ 2 * (1 - Real.cos (Real.pi * ψ) ^ 2) / 4 -
            (rSlotR oi bc0R bc1R i * rSlotR oi bc0R bc1R j) * Real.cos (Real.pi * ψ) / 2) :=
        inIV_sub (inIV_divConstFast (by decide : (0 : ℤ) < 4) (inIV_mul hp2 ht1))
          (inIV_divConstFast (by decide : (0 : ℤ) < 2) (inIV_mul hp hcs))
      have hpi2 : InIV (ivSq PI_IV) (Real.pi ^ 2) := by
        convert inIV_sq inIV_PI using 1; ring
      have hh := inIV_mul (inIV_epairF (m := orderW oi i * orderW oi j) hui.2.2 huj.2.2 (Real.abs_cos_le_one _) hp hc hcs)
        (inIV_mul hpi2 ht2)
      have hle : (Hlo e' : ℝ) ≤ (S_val : ℝ) *
          (epairR (rSlotR oi bc0R bc1R i * rSlotR oi bc0R bc1R j)
            (orderB oi bc0R bc1R i * orderB oi bc0R bc1R j) (Real.cos (Real.pi * ψ))
            (orderW oi i * orderW oi j) * Real.pi ^ 2 *
          ((rSlotR oi bc0R bc1R i * rSlotR oi bc0R bc1R j) ^ 2 * (1 - Real.cos (Real.pi * ψ) ^ 2) / 4 -
            rSlotR oi bc0R bc1R i * rSlotR oi bc0R bc1R j * Real.cos (Real.pi * ψ) / 2)) :=
        by simpa only [bci, bcj, mul_assoc] using le_trans (Int.cast_le.mpr hHlo) hh.1
      exact (div_le_iff₀ hS).mpr (by simpa only [mul_comm _ (S_val : ℝ)] using hle)
    · exact hrec.2 e' he' ψ hψ

private lemma epair_taylor2 {p c zR dR g_e H_e : ℝ} {m : ℕ}
    (hlb : ∀ ψ ∈ Set.Icc (min dR zR) (max dR zR),
      H_e ≤ epairR p c (Real.cos (Real.pi * ψ)) m * Real.pi ^ 2 *
        (p ^ 2 * (1 - Real.cos (Real.pi * ψ) ^ 2) / 4 - p * Real.cos (Real.pi * ψ) / 2)) :
    epairR p c (Real.cos (Real.pi * zR)) m - g_e * zR +
      ((-Real.pi * p * Real.sin (Real.pi * zR) * epairR p c (Real.cos (Real.pi * zR)) m / 2 - g_e) * (dR - zR)) +
      g_e * dR + (H_e / 2) * (dR - zR) ^ 2 ≤ epairR p c (Real.cos (Real.pi * dR)) m := by
  set Δ : ℝ := dR - zR
  set f : ℝ → ℝ := fun ψ => epairR p c (Real.cos (Real.pi * ψ)) m
  set f' : ℝ → ℝ := fun ψ => -Real.pi * p * Real.sin (Real.pi * ψ) * epairR p c (Real.cos (Real.pi * ψ)) m / 2
  set f'' : ℝ → ℝ := fun ψ => epairR p c (Real.cos (Real.pi * ψ)) m * Real.pi ^ 2 *
    (p ^ 2 * (1 - Real.cos (Real.pi * ψ) ^ 2) / 4 - p * Real.cos (Real.pi * ψ) / 2)
  set g : ℝ → ℝ := fun s => f (zR + s * Δ) - H_e * Δ ^ 2 * s ^ 2 / 2
  set g' : ℝ → ℝ := fun s => Δ * f' (zR + s * Δ) - H_e * Δ ^ 2 * s
  set g'' : ℝ → ℝ := fun s => Δ ^ 2 * (f'' (zR + s * Δ) - H_e)
  have hψ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, zR + s * Δ ∈ Set.Icc (min dR zR) (max dR zR) := by
    intro s hs
    rcases le_total dR zR with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]; exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    · rw [min_eq_right hle, max_eq_left hle]; exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s _ => by
    have hlin : HasDerivAt (fun t : ℝ => zR + t * Δ) Δ s :=
      ((hasDerivAt_const s zR).add ((hasDerivAt_id' s).mul_const Δ)).congr_deriv (by ring)
    have hf1 := (hasDerivAt_epair_cos (p := p) (c := c) m (ψ := zR + s * Δ)).comp s hlin
    have hpow : HasDerivAt (fun t : ℝ => H_e * Δ ^ 2 * t ^ 2 / 2) (H_e * Δ ^ 2 * s) s := by
      have := ((hasDerivAt_pow 2 s).const_mul (H_e * Δ ^ 2)).div_const 2
      exact this.congr_deriv (by ring)
    exact (hf1.sub hpow).congr_deriv (by dsimp only [g']; ring)
  have hg' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' s) s := fun s _ => by
    have hlin : HasDerivAt (fun t : ℝ => zR + t * Δ) Δ s :=
      ((hasDerivAt_const s zR).add ((hasDerivAt_id' s).mul_const Δ)).congr_deriv (by ring)
    have hf2 := ((hasDerivAt_epair_cos_deriv (p := p) (c := c) m (ψ := zR + s * Δ)).comp s hlin).const_mul Δ
    have hs1 : HasDerivAt (fun t : ℝ => H_e * Δ ^ 2 * t) (H_e * Δ ^ 2) s :=
      ((hasDerivAt_id' s).const_mul (H_e * Δ ^ 2)).congr_deriv (by ring)
    exact (hf2.sub hs1).congr_deriv (by dsimp only [g'']; ring)
  have hg'' : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g'' s := fun s hs => by
    have hlb' := hlb (zR + s * Δ) (hψ_mem s hs)
    exact mul_nonneg (sq_nonneg Δ) (sub_nonneg.mpr hlb')
  have htay := taylor2_ge_of_deriv2_nonneg hg hg' hg''
  dsimp only [g, g'] at htay
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero, one_mul, one_pow] at htay
  have heq_f : f (zR + Δ) = epairR p c (Real.cos (Real.pi * dR)) m := by
    dsimp only [f, Δ]; ring_nf
  dsimp only [f, f'] at htay
  linarith [htay, heq_f]

private lemma angularTaylor_sound {oi : Fin 2} {bc0 bc1 : ℤ} {rc0 rc1 : IV}
    {ref : Fin 5 → ℤ} {g0 Hlo : Fin 10 → ℤ} {cp : Fin 4 → ℤ} {cU : Fin 6 → ℤ}
    {Dmat : Fin 20 → ℤ} {φ : Fin 5 → ℝ}
    (hbc0U : 0 < (bc0 : ℝ) / S_val ∧ (bc0 : ℝ) / S_val < 1)
    (hbc1U : 0 < (bc1 : ℝ) / S_val ∧ (bc1 : ℝ) / S_val < 1)
    (hrc0 : rc0 = ivSqrt (ivSub ivOne (ivSq (ivC bc0))))
    (hrc1 : rc1 = ivSqrt (ivSub ivOne (ivSq (ivC bc1))))
    (href0 : ref 0 = 0) (hphi0 : φ 0 = 0)
    (hD : ∀ e : Fin 10, InIV ⟨(dirEdgeIdx Dmat e).1, (dirEdgeIdx Dmat e).2⟩ (φ (edgeI2 e) - φ (edgeI1 e)))
    (hpd : checkPD4 Hlo cp cU = true)
    (hhl : ((List.finRange 10).foldl (hlStep oi (ivC bc0) (ivC bc1) rc0 rc1 ref g0 Hlo Dmat (ivSq PI_IV)) (true, ⟨0, 0⟩)).1 = true) :
    let linV := ((List.finRange 10).foldl (hlStep oi (ivC bc0) (ivC bc1) rc0 rc1 ref g0 Hlo Dmat (ivSq PI_IV)) (true, ⟨0, 0⟩)).2
    let bc0R : ℝ := (bc0 : ℝ) / S_val
    let bc1R : ℝ := (bc1 : ℝ) / S_val
    ∃ linR : ℝ, InIV linV linR ∧
      linR + ∑ e : Fin 10, ((g0 e : ℝ) / S_val) * (φ (edgeI2 e) - φ (edgeI1 e)) ≤
        ∑ e : Fin 10, orbPairR oi bc0R bc1R φ e := by
  set bc0R : ℝ := (bc0 : ℝ) / S_val; set bc1R : ℝ := (bc1 : ℝ) / S_val
  have hS := S_posR
  have h0iv : InIV (⟨0, 0⟩ : IV) (0 : ℝ) := ⟨by simp, by simp⟩
  obtain ⟨hl_in, hh_lb⟩ := hlStep_sound oi hbc0U hbc1U hrc0 hrc1 hD (List.finRange 10) (true, ⟨0, 0⟩) 0 rfl h0iv hhl
  rw [zero_add, sum_finRange_10] at hl_in
  refine ⟨∑ e : Fin 10, hlTermR oi bc0R bc1R ref g0 φ e, hl_in, ?_⟩
  have hpair : ∀ e : Fin 10,
      hlTermR oi bc0R bc1R ref g0 φ e + ((g0 e : ℝ) / S_val) * (φ (edgeI2 e) - φ (edgeI1 e)) +
        ((Hlo e : ℝ) / (2 * S_val)) * ((φ (edgeI2 e) - φ (edgeI1 e)) - ((ref (edgeI2 e) - ref (edgeI1 e) : ℤ) : ℝ) / S_val) ^ 2 ≤
      orbPairR oi bc0R bc1R φ e := by
    intro e
    have hsub := epair_taylor2 (g_e := (g0 e : ℝ) / S_val) (H_e := (Hlo e : ℝ) / S_val)
      (hh_lb e (List.mem_finRange e))
    have hHs : (Hlo e : ℝ) / (2 * S_val) = ((Hlo e : ℝ) / S_val) / 2 := by ring
    dsimp only [hlTermR, orbPairR]
    rw [hHs]
    exact hsub
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 10))) fun e _ => hpair e
  simp only [Finset.sum_add_distrib] at hsum
  set u : Fin 4 → ℝ := fun k => φ k.succ - (ref k.succ : ℝ) / S_val
  have hquad_nn : 0 ≤ edgeQuadR Hlo u := pd4_sound hpd u
  have hu_eq : (∑ e : Fin 10, ((Hlo e : ℝ) / (2 * S_val)) *
      ((φ (edgeI2 e) - φ (edgeI1 e)) - ((ref (edgeI2 e) - ref (edgeI1 e) : ℤ) : ℝ) / S_val) ^ 2) =
      edgeQuadR Hlo u / (2 * S_val) := by
    unfold edgeQuadR
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    set ū : Fin 5 → ℝ := ![0, u 0, u 1, u 2, u 3]
    have hū : ∀ v : Fin 5, ū v = φ v - (ref v : ℝ) / S_val := by
      intro v; fin_cases v
      · simp [ū, hphi0, href0]
      · simp [ū, u]
      · simp [ū, u]
      · simp [ū, u]
      · simp [ū, u]
    rw [hū (edgeI2 e), hū (edgeI1 e)]
    push_cast; ring
  have hq_nn : 0 ≤ edgeQuadR Hlo u / (2 * S_val) := div_nonneg hquad_nn (by linarith)
  linarith

private lemma dirX_ne_dirY (k : Fin 20) : dirX k ≠ dirY k := by fin_cases k <;> decide

private lemma transStep_ineq (va ga0 ga1 d0 d1 dx0 dx1 v c phi : ℝ)
    (hphi : phi ≤ v + d0 * dx0 + d1 * dx1) (hc : 0 ≤ c) :
    (va + -c * v) + (ga0 + -c * d0) * dx0 + (ga1 + -c * d1) * dx1 ≤
      va + ga0 * dx0 + ga1 * dx1 + c * (-phi) := by
  have h := mul_le_mul_of_nonneg_left hphi hc
  linarith [show c * (v + d0 * dx0 + d1 * dx1) = c * v + c * d0 * dx0 + c * d1 * dx1 by ring,
    show (va + -c * v) + (ga0 + -c * d0) * dx0 + (ga1 + -c * d1) * dx1 -
      (va + ga0 * dx0 + ga1 * dx1 + c * (-phi)) = c * phi - c * (v + d0 * dx0 + d1 * dx1) by ring]

private lemma checkTang_sound {oi : Fin 2} {b0l b0h b1l b1h : ℤ}
    {aVec al ah : Fin 10 → ℤ} {ref : Fin 5 → ℤ} {g0 Hlo : Fin 10 → ℤ}
    {cp : Fin 4 → ℤ} {cU : Fin 6 → ℤ}
    {Dmat : Fin 20 → ℤ} {walks : Fin 20 → List (Fin 5)} {lam : Fin 20 → ℤ}
    {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hchk : checkTang oi b0l b0h b1l b1h aVec al ah ref g0 Hlo cp cU Dmat walks lam = true)
    (hin : InBox b0l b0h b1l b1h b0 b1) (hvc : ValidMirrorConfig oi b0 b1 φ) :
    sevenBudget < orbitEnergy oi b0 b1 φ := by
  have hS := S_posR
  have hchk' := hchk
  unfold checkTang at hchk'
  rw [Bool.and_eq_true] at hchk'; rcases hchk' with ⟨hbv, hchk'⟩
  dsimp only at hchk'
  rw [Bool.and_eq_true] at hchk'; rcases hchk' with ⟨hblk1, hchk'⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hblk1
  rcases hblk1 with ⟨⟨⟨⟨⟨⟨⟨⟨hr0_l, hr1_l⟩, hrl0_l⟩, hrl1_l⟩, hrh0_l⟩, hrh1_l⟩, hallA⟩, hwalks⟩, href0⟩
  rw [Bool.and_eq_true] at hchk'; rcases hchk' with ⟨hblk2, hchk'⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hblk2
  rcases hblk2 with ⟨⟨⟨hbc0_l, hbc0_h⟩, hbc1_l⟩, hbc1_h⟩
  rw [Bool.and_eq_true] at hchk'; rcases hchk' with ⟨hblk3, hchk'⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hblk3
  rcases hblk3 with ⟨hrc0_l, hrc1_l⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk'
  rcases hchk' with ⟨⟨⟨hrawOk, hhOk⟩, hflowOk⟩, hTlt⟩
  rcases hhOk with ⟨hpd4, hhl⟩
  rcases hflowOk with ⟨hlam_nn, hflow_co⟩
  set b0IV : IV := ⟨b0l, b0h⟩; set b1IV : IV := ⟨b1l, b1h⟩
  set r0 := ivSqrt (ivSub ivOne (ivSq b0IV)); set r1 := ivSqrt (ivSub ivOne (ivSq b1IV))
  set rl0 := ivSqrt (ivSub ivOne (ivSq ⟨b0l, b0l⟩)); set rl1 := ivSqrt (ivSub ivOne (ivSq ⟨b1l, b1l⟩))
  set rh0 := ivSqrt (ivSub ivOne (ivSq ⟨b0h, b0h⟩)); set rh1 := ivSqrt (ivSub ivOne (ivSq ⟨b1h, b1h⟩))
  set bc0 := (b0l + b0h) / 2; set bc1 := (b1l + b1h) / 2
  set rc0 := ivSqrt (ivSub ivOne (ivSq (ivC bc0))); set rc1 := ivSqrt (ivSub ivOne (ivSq (ivC bc1)))
  set r0_3 := ivMul r0 (ivSq r0); set r1_3 := ivMul r1 (ivSq r1)
  have hbv' := hbv; unfold boxValid at hbv'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbv'
  rcases hbv' with ⟨⟨⟨⟨⟨hbl0, _⟩, h01hh⟩, hbl1⟩, _⟩, hbh1⟩
  have hbh0 : b0h ≤ bh_val := le_trans h01hh hbh1
  have hedgeA : ∀ e : Fin 10,
      (S_val : ℝ) * (φ (edgeI2 e) - φ (edgeI1 e)) ≤ ((2 * S_val - aVec e : ℤ) : ℝ) ∧
      (S_val : ℝ) * (φ (edgeI1 e) - φ (edgeI2 e)) ≤ ((-aVec e : ℤ) : ℝ) := fun e =>
    checkEdgeAFast_sound hbv rfl rfl rfl rfl
      ((List.all_eq_true.mp hallA) e (List.mem_finRange e)) hin hvc
  have hDmat_dir : ∀ k : Fin 20, (S_val : ℝ) * (φ (dirY k) - φ (dirX k)) ≤ (Dmat k : ℝ) := by
    intro k
    have hk := (List.all_eq_true.mp hwalks) k (List.mem_finRange k)
    cases hw : walks k with
    | nil => rw [hw] at hk; simp at hk
    | cons u xs =>
      cases xs with
      | nil => rw [hw] at hk; simp at hk
      | cons v rest =>
        rw [hw] at hk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
        rcases hk with ⟨⟨hu, hlast⟩, hws_le⟩
        subst hu
        have hws := walkSumD0_of_edges hedgeA (dirX k) (v :: rest)
        rw [hlast] at hws
        exact le_trans hws (by exact_mod_cast hws_le)
  have hDmat_edge : ∀ e : Fin 10,
      InIV ⟨(dirEdgeIdx Dmat e).1, (dirEdgeIdx Dmat e).2⟩ (φ (edgeI2 e) - φ (edgeI1 e)) := by
    intro e
    have hij : edgeI1 e < edgeI2 e := by fin_cases e <;> decide
    unfold dirEdgeIdx; dsimp only
    constructor
    · rcases hji : dirOf (edgeI2 e) (edgeI1 e) with _ | kji
      · obtain ⟨k, hk, _⟩ := dirOf_spec (edgeI2 e) (edgeI1 e) hij.ne'
        rw [hji] at hk; simp at hk
      · dsimp only
        obtain ⟨k, hk, hxk, hyk⟩ := dirOf_spec (edgeI2 e) (edgeI1 e) hij.ne'
        rw [hk] at hji; injection hji with hk_eq; subst hk_eq
        have hle := hDmat_dir k
        rw [hxk, hyk] at hle
        push_cast; linarith
    · rcases hij' : dirOf (edgeI1 e) (edgeI2 e) with _ | kij
      · obtain ⟨k, hk, _⟩ := dirOf_spec (edgeI1 e) (edgeI2 e) hij.ne
        rw [hij'] at hk; simp at hk
      · dsimp only
        obtain ⟨k, hk, hxk, hyk⟩ := dirOf_spec (edgeI1 e) (edgeI2 e) hij.ne
        rw [hk] at hij'; injection hij' with hk_eq; subst hk_eq
        have hle := hDmat_dir k
        rw [hxk, hyk] at hle
        exact hle
  set bc0R : ℝ := (bc0 : ℝ) / S_val; set bc1R : ℝ := (bc1 : ℝ) / S_val
  have hIcc_box : ∀ {u : ℝ} {l h : ℤ}, InIV ⟨l, h⟩ u ↔ u ∈ Set.Icc ((l : ℝ) / S_val) (h / S_val) :=
    fun {_ _ _} => inIV_iff_Icc
  have hbc0_iv : InIV b0IV bc0R := by
    have h0eq : (S_val : ℝ) * bc0R = bc0 := by dsimp only [bc0R]; field_simp [hS.ne']
    exact ⟨by rw [h0eq]; exact_mod_cast hbc0_l, by rw [h0eq]; exact_mod_cast hbc0_h⟩
  have hbc1_iv : InIV b1IV bc1R := by
    have h1eq : (S_val : ℝ) * bc1R = bc1 := by dsimp only [bc1R]; field_simp [hS.ne']
    exact ⟨by rw [h1eq]; exact_mod_cast hbc1_l, by rw [h1eq]; exact_mod_cast hbc1_h⟩
  have hbc0U := box_mem_unit hbl0 hbh0 hbc0_iv
  have hbc1U := box_mem_unit hbl1 hbh1 hbc1_iv
  obtain ⟨d0_be, d1_be, hd0_be, hd1_be, hv_be, horb_mvt⟩ :=
    beAffFast_sound hbv rfl rfl hr0_l hr1_l ⟨hbc0_l, hbc0_h⟩ ⟨hbc1_l, hbc1_h⟩ hDmat_edge hin
  obtain ⟨linR, hlin_iv, hlin_le⟩ :=
    angularTaylor_sound hbc0U hbc1U rfl rfl href0 hvc.2.2.2.1 hDmat_edge hpd4 hhl
  set mkR : Fin 10 → AffIV × AffIV × Bool :=
    fun e => rawEdgeFast oi b0IV b1IV r0 r1 (ivC bc0) (ivC bc1) rc0 rc1 r0_3 r1_3 (al e) (ah e) e
  have hrawAll : ∀ e : Fin 10, (mkR e).2.2 = true := by
    intro e
    rcases hrawOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    fin_cases e <;> assumption
  have hrawSound : ∀ e : Fin 10,
      ∃ (vUp vDn d0 d1 : ℝ), InAff (mkR e).1 vUp d0 d1 ∧ InAff (mkR e).2.1 vDn d0 d1 ∧
        (φ (edgeI2 e) - φ (edgeI1 e) ≤ vUp + d0 * (b0 - bc0R) + d1 * (b1 - bc1R)) ∧
        (φ (edgeI1 e) - φ (edgeI2 e) ≤ vDn + d0 * (b0 - bc0R) + d1 * (b1 - bc1R)) := fun e =>
    rawEdgeFast_sound hbv rfl rfl rfl rfl rfl rfl ⟨hbc0_l, hbc0_h⟩ ⟨hbc1_l, hbc1_h⟩ (hrawAll e) hin hvc
  have hgetRaw_eq : ∀ e : Fin 10,
      (match e with
      | 0 => mkR 0 | 1 => mkR 1 | 2 => mkR 2 | 3 => mkR 3 | 4 => mkR 4
      | 5 => mkR 5 | 6 => mkR 6 | 7 => mkR 7 | 8 => mkR 8 | 9 => mkR 9) = mkR e := by
    intro e; fin_cases e <;> rfl
  let getRaw (e : Fin 10) : AffIV × AffIV × Bool :=
    match e with
    | 0 => mkR 0 | 1 => mkR 1 | 2 => mkR 2 | 3 => mkR 3 | 4 => mkR 4
    | 5 => mkR 5 | 6 => mkR 6 | 7 => mkR 7 | 8 => mkR 8 | 9 => mkR 9
  have hstep_trans : ∀ (ks : List (Fin 20)) (acc : AffIV) (va ga0 ga1 : ℝ),
      InAff acc va ga0 ga1 →
      ∃ vt gt0 gt1 : ℝ, InAff (ks.foldl (transStep getRaw lam) acc) vt gt0 gt1 ∧
        vt + gt0 * (b0 - bc0R) + gt1 * (b1 - bc1R) ≤
          va + ga0 * (b0 - bc0R) + ga1 * (b1 - bc1R) +
            (ks.map (fun k => ((lam k : ℝ) / S_val) * (φ (dirX k) - φ (dirY k)))).sum := by
    intro ks
    induction ks with
    | nil =>
      intro acc va ga0 ga1 hacc
      exact ⟨va, ga0, ga1, hacc, by simp⟩
    | cons k rest ih =>
      intro acc va ga0 ga1 hacc
      have hlamk : 0 ≤ lam k := of_decide_eq_true (List.all_eq_true.mp hlam_nn k (List.mem_finRange k))
      have hnext : ∃ va' ga0' ga1' : ℝ,
          InAff (transStep getRaw lam acc k) va' ga0' ga1' ∧
          va' + ga0' * (b0 - bc0R) + ga1' * (b1 - bc1R) ≤
            va + ga0 * (b0 - bc0R) + ga1 * (b1 - bc1R) +
              ((lam k : ℝ) / S_val) * (φ (dirX k) - φ (dirY k)) := by
        unfold transStep
        by_cases hkz : lam k = 0
        · simp only [hkz, beq_self_eq_true, ↓reduceIte]
          exact ⟨va, ga0, ga1, hacc, by simp only [Int.cast_zero, zero_div, zero_mul, add_zero, le_rfl]⟩
        · have hbeq : (lam k == 0) = false := beq_false_of_ne hkz
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          set x := dirX k; set y := dirY k
          have hk0R : 0 ≤ (lam k : ℝ) / S_val := div_nonneg (by exact_mod_cast hlamk) hS.le
          have hneg_lam : ((-lam k : ℤ) : ℝ) = -(lam k : ℝ) := by push_cast; ring
          cases hxy : edgeOf x y with
          | some e =>
            obtain ⟨vUp, _, d0, d1, hup, _, hphi_le, _⟩ := hrawSound e
            rcases edgeOf_some hxy with ⟨h1, h2⟩
            rw [← hgetRaw_eq e] at hup
            refine ⟨va + ((-lam k : ℤ) : ℝ) / S_val * vUp,
              ga0 + ((-lam k : ℤ) : ℝ) / S_val * d0,
              ga1 + ((-lam k : ℤ) : ℝ) / S_val * d1,
              inAff_add hacc (inAff_sc (-lam k) hup), ?_⟩
            rw [h1, h2] at hphi_le
            rw [hneg_lam]
            have hgoal := transStep_ineq va ga0 ga1 d0 d1 (b0 - bc0R) (b1 - bc1R) vUp ((lam k : ℝ) / S_val) (φ y - φ x) hphi_le hk0R
            rw [neg_sub] at hgoal
            simpa only [neg_div] using hgoal
          | none =>
            cases hyx : edgeOf y x with
            | some e =>
              obtain ⟨_, vDn, d0, d1, _, hdn, _, hphi_le⟩ := hrawSound e
              rcases edgeOf_some hyx with ⟨h1, h2⟩
              rw [← hgetRaw_eq e] at hdn
              refine ⟨va + ((-lam k : ℤ) : ℝ) / S_val * vDn,
                ga0 + ((-lam k : ℤ) : ℝ) / S_val * d0,
                ga1 + ((-lam k : ℤ) : ℝ) / S_val * d1,
                inAff_add hacc (inAff_sc (-lam k) hdn), ?_⟩
              rw [h1, h2] at hphi_le
              rw [hneg_lam]
              have hgoal := transStep_ineq va ga0 ga1 d0 d1 (b0 - bc0R) (b1 - bc1R) vDn ((lam k : ℝ) / S_val) (φ y - φ x) hphi_le hk0R
              rw [neg_sub] at hgoal
              simpa only [neg_div] using hgoal
            | none =>
              have hxy_ne : x ≠ y := dirX_ne_dirY k
              rcases lt_trichotomy x y with hlt | heq | hgt
              · obtain ⟨e, he, _⟩ := edgeOf_spec x y hlt; rw [hxy] at he; simp at he
              · exact absurd heq hxy_ne
              · obtain ⟨e, he, _⟩ := edgeOf_spec y x hgt; rw [hyx] at he; simp at he
      obtain ⟨va', ga0', ga1', hacc', hineq1⟩ := hnext
      obtain ⟨vt, gt0, gt1, hfin, hineq2⟩ := ih _ va' ga0' ga1' hacc'
      refine ⟨vt, gt0, gt1, hfin, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      linarith
  obtain ⟨vt, gt0, gt1, htrans_aff, htrans_le⟩ := hstep_trans (List.finRange 20) affZero 0 0 0 inAff_zero
  simp only [zero_add, zero_mul, add_zero] at htrans_le
  have hco_fold : ∀ (es : List (Fin 10)) (acc : ℤ) (v : Fin 5),
      ((es.foldl (fun s e => s + (if edgeI2 e = v then g0 e else 0) - (if edgeI1 e = v then g0 e else 0)) acc : ℤ) : ℝ) =
      (acc : ℝ) + (es.map (fun e => (if edgeI2 e = v then (g0 e : ℝ) else 0) -
        (if edgeI1 e = v then (g0 e : ℝ) else 0))).sum := by
    intro es
    induction es with
    | nil => intro acc v; simp
    | cons e rest ih =>
      intro acc v
      simp only [List.foldl, List.map, List.sum_cons, ih]
      push_cast; ring
  have hflow_fold : ∀ (ks : List (Fin 20)) (acc : ℤ) (v : Fin 5),
      ((ks.foldl (fun s k => s + (if dirX k = v then lam k else 0) - (if dirY k = v then lam k else 0)) acc : ℤ) : ℝ) =
      (acc : ℝ) + (ks.map (fun k => (if dirX k = v then (lam k : ℝ) else 0) -
        (if dirY k = v then (lam k : ℝ) else 0))).sum := by
    intro ks
    induction ks with
    | nil => intro acc v; simp
    | cons k rest ih =>
      intro acc v
      simp only [List.foldl, List.map, List.sum_cons, ih]
      push_cast; ring
  have hco_sum : ∑ v : Fin 5, (↑((List.finRange 10).foldl (fun s e =>
      s + (if edgeI2 e = v then g0 e else 0) - (if edgeI1 e = v then g0 e else 0)) (0 : ℤ)) : ℝ) * φ v =
      ∑ e : Fin 10, (g0 e : ℝ) * (φ (edgeI2 e) - φ (edgeI1 e)) := by
    have h1 : ∀ v : Fin 5, (↑((List.finRange 10).foldl (fun s e =>
        s + (if edgeI2 e = v then g0 e else 0) - (if edgeI1 e = v then g0 e else 0)) (0 : ℤ)) : ℝ) =
        ∑ e : Fin 10, ((if edgeI2 e = v then (g0 e : ℝ) else 0) -
          (if edgeI1 e = v then (g0 e : ℝ) else 0)) := by
      intro v
      have := hco_fold (List.finRange 10) 0 v
      rw [Int.cast_zero, zero_add, sum_finRange_10] at this
      exact this
    simp_rw [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [sub_mul]
    rw [Finset.sum_sub_distrib]
    have hs2 : (∑ v : Fin 5, (if edgeI2 e = v then (g0 e : ℝ) else 0) * φ v) = (g0 e : ℝ) * φ (edgeI2 e) := by simp
    have hs1 : (∑ v : Fin 5, (if edgeI1 e = v then (g0 e : ℝ) else 0) * φ v) = (g0 e : ℝ) * φ (edgeI1 e) := by simp
    rw [hs2, hs1]; ring
  have hflow_sum : ∑ v : Fin 5, (↑((List.finRange 20).foldl (fun s k =>
      s + (if dirX k = v then lam k else 0) - (if dirY k = v then lam k else 0)) (0 : ℤ)) : ℝ) * φ v =
      S_val * ((List.finRange 20).map (fun k => ((lam k : ℝ) / S_val) * (φ (dirX k) - φ (dirY k)))).sum := by
    have h1 : ∀ v : Fin 5, (↑((List.finRange 20).foldl (fun s k =>
        s + (if dirX k = v then lam k else 0) - (if dirY k = v then lam k else 0)) (0 : ℤ)) : ℝ) =
        ∑ k : Fin 20, ((if dirX k = v then (lam k : ℝ) else 0) -
          (if dirY k = v then (lam k : ℝ) else 0)) := by
      intro v
      have := hflow_fold (List.finRange 20) 0 v
      rw [Int.cast_zero, zero_add] at this
      have hsf20 : ∀ g : Fin 20 → ℝ, ((List.finRange 20).map g).sum = ∑ k : Fin 20, g k := by
        intro g; simp [Fin.sum_univ_succ, List.finRange]
      rw [hsf20] at this
      exact this
    simp_rw [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsf20 : ((List.finRange 20).map (fun k => ((lam k : ℝ) / S_val) * (φ (dirX k) - φ (dirY k)))).sum =
        ∑ k : Fin 20, ((lam k : ℝ) / S_val) * (φ (dirX k) - φ (dirY k)) := by
      simp [Fin.sum_univ_succ, List.finRange]
    rw [hsf20, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sub_mul]
    rw [Finset.sum_sub_distrib]
    have hsx : (∑ v : Fin 5, (if dirX k = v then (lam k : ℝ) else 0) * φ v) = (lam k : ℝ) * φ (dirX k) := by simp
    have hsy : (∑ v : Fin 5, (if dirY k = v then (lam k : ℝ) else 0) * φ v) = (lam k : ℝ) * φ (dirY k) := by simp
    rw [hsx, hsy]; field_simp [hS.ne']
  have hflow_eq : ∑ e : Fin 10, ((g0 e : ℝ) / S_val) * (φ (edgeI2 e) - φ (edgeI1 e)) =
      ((List.finRange 20).map (fun k => ((lam k : ℝ) / S_val) * (φ (dirX k) - φ (dirY k)))).sum := by
    have hv_eq : ∀ v : Fin 5,
        (↑((List.finRange 20).foldl (fun s k => s + (if dirX k = v then lam k else 0) - (if dirY k = v then lam k else 0)) (0 : ℤ)) : ℝ) =
        (↑((List.finRange 10).foldl (fun s e => s + (if edgeI2 e = v then g0 e else 0) - (if edgeI1 e = v then g0 e else 0)) (0 : ℤ)) : ℝ) := by
      intro v; exact_mod_cast beq_iff_eq.mp (List.all_eq_true.mp hflow_co v (List.mem_finRange v))
    have hsum_eq : ∑ v : Fin 5, (↑((List.finRange 20).foldl (fun s k =>
        s + (if dirX k = v then lam k else 0) - (if dirY k = v then lam k else 0)) (0 : ℤ)) : ℝ) * φ v =
        ∑ v : Fin 5, (↑((List.finRange 10).foldl (fun s e =>
          s + (if edgeI2 e = v then g0 e else 0) - (if edgeI1 e = v then g0 e else 0)) (0 : ℤ)) : ℝ) * φ v :=
      Finset.sum_congr rfl fun v _ => by rw [hv_eq v]
    rw [hflow_sum, hco_sum] at hsum_eq
    have hdiv : (S_val : ℝ) * ((List.finRange 20).map (fun k => ((lam k : ℝ) / S_val) * (φ (dirX k) - φ (dirY k)))).sum =
        (S_val : ℝ) * ∑ e : Fin 10, ((g0 e : ℝ) / S_val) * (φ (edgeI2 e) - φ (edgeI1 e)) := by
      rw [hsum_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      field_simp [hS.ne']
    exact mul_left_cancel₀ hS.ne' hdiv.symm
  have hbe_aff : InAff (beAffFast oi b0IV b1IV r0 r1 (ivC bc0) (ivC bc1) Dmat)
      (softSeven (1 - 2 * bc0R ^ 2) + softSeven (1 - 2 * bc1R ^ 2)) d0_be d1_be :=
    ⟨hv_be, hd0_be, hd1_be⟩
  have hlin_aff : InAff ⟨((List.finRange 10).foldl (hlStep oi (ivC bc0) (ivC bc1) rc0 rc1 ref g0 Hlo Dmat (ivSq PI_IV)) (true, ⟨0, 0⟩)).2,
      ⟨0, 0⟩, ⟨0, 0⟩⟩ linR 0 0 :=
    ⟨hlin_iv, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩
  have htot_aff := inAff_add hbe_aff (inAff_add hlin_aff htrans_aff)
  have hdx0 : InIV ⟨b0l - bc0, b0h - bc0⟩ (b0 - bc0R) := by
    refine ⟨?_, ?_⟩ <;> dsimp only [bc0R]
    · have : (S_val : ℝ) * (b0 - (bc0 : ℝ) / S_val) = (S_val : ℝ) * b0 - bc0 := by field_simp [hS.ne']
      rw [this]; push_cast; linarith [hin.1.1]
    · have : (S_val : ℝ) * (b0 - (bc0 : ℝ) / S_val) = (S_val : ℝ) * b0 - bc0 := by field_simp [hS.ne']
      rw [this]; push_cast; linarith [hin.1.2]
  have hdx1 : InIV ⟨b1l - bc1, b1h - bc1⟩ (b1 - bc1R) := by
    refine ⟨?_, ?_⟩ <;> dsimp only [bc1R]
    · have : (S_val : ℝ) * (b1 - (bc1 : ℝ) / S_val) = (S_val : ℝ) * b1 - bc1 := by field_simp [hS.ne']
      rw [this]; push_cast; linarith [hin.2.1.1]
    · have : (S_val : ℝ) * (b1 - (bc1 : ℝ) / S_val) = (S_val : ℝ) * b1 - bc1 := by field_simp [hS.ne']
      rw [this]; push_cast; linarith [hin.2.1.2]
  have heval_le := evalAff_le htot_aff hdx0 hdx1
  have horb_eq_bc : orbitEnergy oi bc0R bc1R φ =
      (softSeven (1 - 2 * bc0R ^ 2) + softSeven (1 - 2 * bc1R ^ 2)) + ∑ e : Fin 10, orbPairR oi bc0R bc1R φ e := rfl
  have horb_lb : (softSeven (1 - 2 * bc0R ^ 2) + softSeven (1 - 2 * bc1R ^ 2)) + (linR + vt) +
      (d0_be + (0 + gt0)) * (b0 - bc0R) + (d1_be + (0 + gt1)) * (b1 - bc1R) ≤ orbitEnergy oi b0 b1 φ := by
    have hm1 : orbitEnergy oi b0 b1 φ =
        (softSeven (1 - 2 * bc0R ^ 2) + softSeven (1 - 2 * bc1R ^ 2)) + ∑ e : Fin 10, orbPairR oi bc0R bc1R φ e +
        (d0_be * (b0 - bc0R) + d1_be * (b1 - bc1R)) := by
      have hm0 := eq_add_of_sub_eq horb_mvt
      rw [add_comm] at hm0
      change orbitEnergy oi b0 b1 φ = orbitEnergy oi bc0R bc1R φ + _ at hm0
      rw [hm0, horb_eq_bc]
    have hm2 : linR + (vt + gt0 * (b0 - bc0R) + gt1 * (b1 - bc1R)) ≤ ∑ e : Fin 10, orbPairR oi bc0R bc1R φ e := by
      have hhl' : linR + ∑ e : Fin 10, (g0 e : ℝ) / S_val * (φ (edgeI2 e) - φ (edgeI1 e)) ≤
          ∑ e : Fin 10, orbPairR oi bc0R bc1R φ e := hlin_le
      rw [hflow_eq] at hhl'
      exact le_trans (add_le_add_right htrans_le linR) hhl'
    have hm3 : (softSeven (1 - 2 * bc0R ^ 2) + softSeven (1 - 2 * bc1R ^ 2)) +
        (linR + (vt + gt0 * (b0 - bc0R) + gt1 * (b1 - bc1R))) +
        (d0_be * (b0 - bc0R) + d1_be * (b1 - bc1R)) ≤ orbitEnergy oi b0 b1 φ :=
      (add_le_add_left (add_le_add_right hm2 _) _).trans_eq hm1.symm
    have hm4 : (softSeven (1 - 2 * bc0R ^ 2) + softSeven (1 - 2 * bc1R ^ 2)) + (linR + vt) +
        (d0_be + (0 + gt0)) * (b0 - bc0R) + (d1_be + (0 + gt1)) * (b1 - bc1R) =
        (softSeven (1 - 2 * bc0R ^ 2) + softSeven (1 - 2 * bc1R ^ 2)) +
          (linR + (vt + gt0 * (b0 - bc0R) + gt1 * (b1 - bc1R))) +
          (d0_be * (b0 - bc0R) + d1_be * (b1 - bc1R)) := by ring
    exact le_trans hm4.le hm3
  have hT_lt : (T_IV.h : ℝ) < (S_val : ℝ) * orbitEnergy oi b0 b1 φ := by
    have hltR := (Int.cast_lt (R := ℝ)).mpr hTlt
    have hev_sc : (S_val : ℝ) * ((softSeven (1 - 2 * bc0R ^ 2) + softSeven (1 - 2 * bc1R ^ 2)) + (linR + vt) +
        (d0_be + (0 + gt0)) * (b0 - bc0R) + (d1_be + (0 + gt1)) * (b1 - bc1R)) ≤ (S_val : ℝ) * orbitEnergy oi b0 b1 φ :=
      mul_le_mul_of_nonneg_left horb_lb hS.le
    exact lt_of_lt_of_le hltR (heval_le.trans hev_sc)
  have hs_lt : (S_val : ℝ) * sevenBudget < (S_val : ℝ) * orbitEnergy oi b0 b1 φ :=
    lt_of_le_of_lt sevenBudget_le_T hT_lt
  exact lt_of_mul_lt_mul_left hs_lt hS.le

end

inductive TangTree where
  | cap1 (ci cj : Fin 5)
  | capcyc (cyc : List (Fin 5)) (aVec : Fin 10 → ℤ)
  | tang (aVec al ah : Fin 10 → ℤ) (ref : Fin 5 → ℤ) (g0 Hlo : Fin 10 → ℤ)
      (cp : Fin 4 → ℤ) (cU : Fin 6 → ℤ)
      (Dmat : Fin 20 → ℤ) (walks : Fin 20 → List (Fin 5)) (lam : Fin 20 → ℤ)
  | split (ax : Fin 2) (mid : ℤ) (l r : TangTree)

def checkTangTree (oi : Fin 2) (b0l b0h b1l b1h : ℤ) : TangTree → Bool
  | .cap1 ci cj => checkCap1 oi b0l b0h b1l b1h ci cj
  | .capcyc cyc aVec => checkCapCyc oi b0l b0h b1l b1h cyc aVec
  | .tang aVec al ah ref g0 Hlo cp cU Dmat walks lam =>
    checkTang oi b0l b0h b1l b1h aVec al ah ref g0 Hlo cp cU Dmat walks lam
  | .split ax mid l r =>
    let c0 := clampBox b0l (if ax = 0 then mid else b0h) b1l (if ax = 0 then b1h else mid)
    let c1 := clampBox (if ax = 0 then mid else b0l) b0h (if ax = 0 then b1l else mid) b1h
    checkTangTree oi c0.1 c0.2.1 c0.2.2.1 c0.2.2.2 l &&
    checkTangTree oi c1.1 c1.2.1 c1.2.2.1 c1.2.2.2 r

lemma checkTangTree_sound {oi : Fin 2} : ∀ (t : TangTree) {b0l b0h b1l b1h : ℤ} {b0 b1 : ℝ} {φ : Fin 5 → ℝ},
    checkTangTree oi b0l b0h b1l b1h t = true →
    InBox b0l b0h b1l b1h b0 b1 → ValidMirrorConfig oi b0 b1 φ →
    sevenBudget < orbitEnergy oi b0 b1 φ
  | .cap1 _ _, _, _, _, _, _, _, _, hok, hin, hvc => False.elim (checkCap1_sound hok hin hvc)
  | .capcyc _ _, _, _, _, _, _, _, _, hok, hin, hvc => False.elim (checkCapCyc_sound hok hin hvc)
  | .tang _ _ _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, _, hok, hin, hvc => checkTang_sound hok hin hvc
  | .split ax mid l r, b0l, b0h, b1l, b1h, b0, b1, φ, hok, hin, hvc => by
    unfold checkTangTree at hok
    simp only [Bool.and_eq_true] at hok
    set c0 := clampBox b0l (if ax = 0 then mid else b0h) b1l (if ax = 0 then b1h else mid)
    set c1 := clampBox (if ax = 0 then mid else b0l) b0h (if ax = 0 then b1l else mid) b1h
    have hs := split_box_mem (ax := ax) (b0l := b0l) (b0h := b0h) (b1l := b1l) (b1h := b1h) (mid := mid)
      (c0_0l := c0.1) (c0_0h := c0.2.1) (c0_1l := c0.2.2.1) (c0_1h := c0.2.2.2)
      (c1_0l := c1.1) (c1_0h := c1.2.1) (c1_1l := c1.2.2.1) (c1_1h := c1.2.2.2)
      (by fin_cases ax <;> rfl) (by fin_cases ax <;> rfl) hin
    rcases hs with hin0 | hin1
    · exact checkTangTree_sound l hok.1 hin0 hvc
    · exact checkTangTree_sound r hok.2 hin1 hvc

end Sphere.Work.M631
