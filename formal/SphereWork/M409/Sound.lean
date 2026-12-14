import SphereWork.M409.Core

namespace Sphere.Work.M409

open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

lemma inIV_caseList_mem {sp : CaseSpec} (hsp : sp ∈ caseList) :
    checkOneCase sp = true := by
  have hall := allCases_ok
  unfold checkAllCases at hall
  rw [List.all_eq_true] at hall
  exact hall sp hsp

private lemma list_forall2_getD {α β : Type*} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β} (d1 : α) (d2 : β), R d1 d2 → List.Forall₂ R as bs →
      ∀ i : ℕ, R (as.getD i d1) (bs.getD i d2)
  | [], [], _, _, h0, .nil, _ => h0
  | a :: _, b :: _, _, _, _, .cons hab _, 0 => hab
  | _ :: as, _ :: bs, d1, d2, h0, .cons _ hrest, i + 1 =>
    list_forall2_getD d1 d2 h0 hrest i

private lemma list_forall2_append {α β : Type*} {R : α → β → Prop}
    {a1 a2 : List α} {b1 b2 : List β} (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

private lemma list_forall2_reverse {α β : Type*} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → List.Forall₂ R as.reverse bs.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hab hrest => by
    simpa [List.reverse_cons] using list_forall2_append (list_forall2_reverse hrest) (.cons hab .nil)

private lemma ring7_eq_triangles :
    ring7 = triangles7 ((Real.sqrt 7 - 1) / 6) ((-Real.sqrt 7 - 1) / 6) (Real.pi / 3) := by
  unfold ring7
  congr 1 <;> ring

lemma inIV_Q7_shiftSum (hM405 : M405) (k : ℕ) :
    InIV (refMIV Q7_iv k) (shiftSum ring7 k) := by
  rcases hM405 with ⟨_, _, _, hring, _⟩
  let x : ℝ := (Real.sqrt 7 - 1) / 6
  let y : ℝ := (-Real.sqrt 7 - 1) / 6
  let t3 : ℝ := (3 * x ^ 2 - 1) / 2
  let t4 : ℝ := (3 * y ^ 2 - 1) / 2
  let t5 : ℝ := -1 / 6 + Real.sqrt 21 / 12
  let t6 : ℝ := -1 / 6 - Real.sqrt 21 / 6
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : (2 : ℝ) < Real.sqrt 7 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_nonneg 7]
    have h2 : Real.sqrt 7 < 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_nonneg 7]
    dsimp [x]; exact ⟨by linarith, by linarith⟩
  have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : (2 : ℝ) < Real.sqrt 7 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_nonneg 7]
    have h2 : Real.sqrt 7 < 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_nonneg 7]
    dsimp [y]; exact ⟨by linarith, by linarith⟩
  have hs7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have hshift : shiftSum ring7 k =
      ([(3 : ℝ) * (1 + x) ^ k, 3 * (1 + y) ^ k, 3 * (1 + t3) ^ k,
        3 * (1 + t4) ^ k, 6 * (1 + t5) ^ k, 3 * (1 + t6) ^ k]).sum := by
    have hre := hring (fun t => (1 + t) ^ k) x y hx_mem hy_mem
    rw [show shiftSum ring7 k = Energy (dot (fun t => (1 + t) ^ k)) ring7 from rfl, ring7_eq_triangles, hre]
    unfold ringEnergy
    dsimp only
    have hx_pos : 0 ≤ 1 - x ^ 2 := by nlinarith [hx_mem.1, hx_mem.2]
    have hy_pos : 0 ≤ 1 - y ^ 2 := by nlinarith [hy_mem.1, hy_mem.2]
    have hmul_eq : (1 - x ^ 2) * (1 - y ^ 2) = 21 / 36 := by
      have hx2 : 1 - x ^ 2 = (28 + 2 * Real.sqrt 7) / 36 := by
        calc 1 - x ^ 2 = (35 - Real.sqrt 7 * Real.sqrt 7 + 2 * Real.sqrt 7) / 36 := by dsimp [x]; ring
          _ = (28 + 2 * Real.sqrt 7) / 36 := by rw [hs7]; ring
      have hy2 : 1 - y ^ 2 = (28 - 2 * Real.sqrt 7) / 36 := by
        calc 1 - y ^ 2 = (35 - Real.sqrt 7 * Real.sqrt 7 - 2 * Real.sqrt 7) / 36 := by dsimp [y]; ring
          _ = (28 - 2 * Real.sqrt 7) / 36 := by rw [hs7]; ring
      rw [hx2, hy2]
      calc ((28 + 2 * Real.sqrt 7) / 36) * ((28 - 2 * Real.sqrt 7) / 36) = (784 - 4 * (Real.sqrt 7 * Real.sqrt 7)) / 1296 := by ring
        _ = 21 / 36 := by rw [hs7]; norm_num
    have hw : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) = Real.sqrt 21 / 6 := by
      rw [← Real.sqrt_mul hx_pos, hmul_eq, show (21 : ℝ) / 36 = 21 / 6 ^ 2 by norm_num,
          Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have hxy : x * y = -1 / 6 := by
      calc x * y = (1 - Real.sqrt 7 * Real.sqrt 7) / 36 := by dsimp [x, y]; ring
        _ = -1 / 6 := by rw [hs7]; norm_num
    have ht5 : x * y + (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / 2 = t5 := by
      rw [hxy, hw]; dsimp [t5]; ring
    have ht6 : x * y - Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) = t6 := by
      rw [hxy, hw]
    rw [ht5, ht6]
    dsimp only [t3, t4]
    simp only [List.sum_cons, List.sum_nil]
    ring
  rw [hshift]
  dsimp only [refMIV, Q7_iv]
  have hs7iv : InIV (ivSqrt (ivZ 7)) (Real.sqrt 7) := by simpa using inIV_sqrt (inIV_z 7) (by norm_num)
  have hs21iv : InIV (ivSqrt (ivZ 21)) (Real.sqrt 21) := by simpa using inIV_sqrt (inIV_z 21) (by norm_num)
  have hxIV : InIV (ivDivPos (ivSub (ivSqrt (ivZ 7)) (ivZ 1)) (ivZ 6)) x := by
    convert inIV_divPos (inIV_sub hs7iv (inIV_z 1)) (inIV_z 6) (by unfold ivZ ivC S_val; decide) using 1
    all_goals (try dsimp [x]; norm_num; try ring)
  have hyIV : InIV (ivDivPos (ivSub (ivNeg (ivSqrt (ivZ 7))) (ivZ 1)) (ivZ 6)) y := by
    convert inIV_divPos (inIV_sub (inIV_neg hs7iv) (inIV_z 1)) (inIV_z 6) (by unfold ivZ ivC S_val; decide) using 1
    all_goals (try dsimp [y]; norm_num; try ring)
  have ht3IV : InIV (ivDivPos (ivSub (ivMul (ivZ 3) (ivMul (ivDivPos (ivSub (ivSqrt (ivZ 7)) (ivZ 1)) (ivZ 6))
      (ivDivPos (ivSub (ivSqrt (ivZ 7)) (ivZ 1)) (ivZ 6)))) (ivZ 1)) (ivZ 2)) t3 := by
    convert inIV_divPos (inIV_sub (inIV_mul (inIV_z 3) (inIV_mul hxIV hxIV)) (inIV_z 1)) (inIV_z 2)
      (by unfold ivZ ivC S_val; decide) using 1
    all_goals (try dsimp [t3, x]; norm_num; try ring)
  have ht4IV : InIV (ivDivPos (ivSub (ivMul (ivZ 3) (ivMul (ivDivPos (ivSub (ivNeg (ivSqrt (ivZ 7))) (ivZ 1)) (ivZ 6))
      (ivDivPos (ivSub (ivNeg (ivSqrt (ivZ 7))) (ivZ 1)) (ivZ 6)))) (ivZ 1)) (ivZ 2)) t4 := by
    convert inIV_divPos (inIV_sub (inIV_mul (inIV_z 3) (inIV_mul hyIV hyIV)) (inIV_z 1)) (inIV_z 2)
      (by unfold ivZ ivC S_val; decide) using 1
    all_goals (try dsimp [t4, y]; norm_num; try ring)
  have ht5IV : InIV (ivAdd (ivRat (-1) 6) (ivDivPos (ivSqrt (ivZ 21)) (ivZ 12))) t5 := by
    convert inIV_add (inIV_rat (-1) 6 (by decide)) (inIV_divPos hs21iv (inIV_z 12) (by unfold ivZ ivC S_val; decide)) using 1
    all_goals (try dsimp [t5]; norm_num; try ring)
  have ht6IV : InIV (ivSub (ivRat (-1) 6) (ivDivPos (ivSqrt (ivZ 21)) (ivZ 6))) t6 := by
    convert inIV_sub (inIV_rat (-1) 6 (by decide)) (inIV_divPos hs21iv (inIV_z 6) (by unfold ivZ ivC S_val; decide)) using 1
    all_goals (try dsimp [t6]; norm_num; try ring)
  refine inIV_sumIV ?_
  simp only [List.map_cons, List.map_nil]
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
    (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)))))
  · convert inIV_mul (inIV_z 3) (inIV_pow (inIV_add (inIV_z 1) hxIV) k) using 1; simp only [Int.cast_ofNat, Int.cast_one]
  · convert inIV_mul (inIV_z 3) (inIV_pow (inIV_add (inIV_z 1) hyIV) k) using 1; simp only [Int.cast_ofNat, Int.cast_one]
  · convert inIV_mul (inIV_z 3) (inIV_pow (inIV_add (inIV_z 1) ht3IV) k) using 1; simp only [Int.cast_ofNat, Int.cast_one]
  · convert inIV_mul (inIV_z 3) (inIV_pow (inIV_add (inIV_z 1) ht4IV) k) using 1; simp only [Int.cast_ofNat, Int.cast_one]
  · convert inIV_mul (inIV_z 6) (inIV_pow (inIV_add (inIV_z 1) ht5IV) k) using 1; simp only [Int.cast_ofNat, Int.cast_one]
  · convert inIV_mul (inIV_z 3) (inIV_pow (inIV_add (inIV_z 1) ht6IV) k) using 1; simp only [Int.cast_ofNat, Int.cast_one]

lemma Q7_nodes_le_tau {tau : IV} {tauR : ℝ} (htau : InIV tau tauR)
    (hq : Q7_iv.all (fun (_, t) => 0 ≤ (ivAdd (ivZ 1) t).l && t.h < tau.l) = true) (k tail : ℕ)
    (hk : tail ≤ k) (hM405 : M405) :
    shiftSum ring7 k ≤ (1 + tauR) ^ (k - tail) * shiftSum ring7 tail := by
  rcases hM405 with ⟨_, _, _, hring, _⟩
  let x : ℝ := (Real.sqrt 7 - 1) / 6
  let y : ℝ := (-Real.sqrt 7 - 1) / 6
  let t3 : ℝ := (3 * x ^ 2 - 1) / 2
  let t4 : ℝ := (3 * y ^ 2 - 1) / 2
  let t5 : ℝ := -1 / 6 + Real.sqrt 21 / 12
  let t6 : ℝ := -1 / 6 - Real.sqrt 21 / 6
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : (2 : ℝ) < Real.sqrt 7 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_nonneg 7]
    have h2 : Real.sqrt 7 < 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_nonneg 7]
    dsimp [x]; exact ⟨by linarith, by linarith⟩
  have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : (2 : ℝ) < Real.sqrt 7 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_nonneg 7]
    have h2 : Real.sqrt 7 < 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_nonneg 7]
    dsimp [y]; exact ⟨by linarith, by linarith⟩
  have hs7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have hsq : ∀ (m : ℕ), shiftSum ring7 m =
      3 * (1 + x) ^ m + 3 * (1 + y) ^ m + 3 * (1 + t3) ^ m +
      3 * (1 + t4) ^ m + 6 * (1 + t5) ^ m + 3 * (1 + t6) ^ m := by
    intro m
    have hre := hring (fun t => (1 + t) ^ m) x y hx_mem hy_mem
    rw [show shiftSum ring7 m = Energy (dot (fun t => (1 + t) ^ m)) ring7 from rfl, ring7_eq_triangles, hre]
    unfold ringEnergy
    dsimp only
    have hx_pos : 0 ≤ 1 - x ^ 2 := by nlinarith [hx_mem.1, hx_mem.2]
    have hy_pos : 0 ≤ 1 - y ^ 2 := by nlinarith [hy_mem.1, hy_mem.2]
    have hmul_eq : (1 - x ^ 2) * (1 - y ^ 2) = 21 / 36 := by
      have hx2 : 1 - x ^ 2 = (28 + 2 * Real.sqrt 7) / 36 := by
        calc 1 - x ^ 2 = (35 - Real.sqrt 7 * Real.sqrt 7 + 2 * Real.sqrt 7) / 36 := by dsimp [x]; ring
          _ = (28 + 2 * Real.sqrt 7) / 36 := by rw [hs7]; ring
      have hy2 : 1 - y ^ 2 = (28 - 2 * Real.sqrt 7) / 36 := by
        calc 1 - y ^ 2 = (35 - Real.sqrt 7 * Real.sqrt 7 - 2 * Real.sqrt 7) / 36 := by dsimp [y]; ring
          _ = (28 - 2 * Real.sqrt 7) / 36 := by rw [hs7]; ring
      rw [hx2, hy2]
      calc ((28 + 2 * Real.sqrt 7) / 36) * ((28 - 2 * Real.sqrt 7) / 36) = (784 - 4 * (Real.sqrt 7 * Real.sqrt 7)) / 1296 := by ring
        _ = 21 / 36 := by rw [hs7]; norm_num
    have hw : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) = Real.sqrt 21 / 6 := by
      rw [← Real.sqrt_mul hx_pos, hmul_eq, show (21 : ℝ) / 36 = 21 / 6 ^ 2 by norm_num,
          Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have hxy : x * y = -1 / 6 := by
      calc x * y = (1 - Real.sqrt 7 * Real.sqrt 7) / 36 := by dsimp [x, y]; ring
        _ = -1 / 6 := by rw [hs7]; norm_num
    have ht5 : x * y + (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / 2 = t5 := by
      rw [hxy, hw]; dsimp [t5]; ring
    have ht6 : x * y - Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) = t6 := by
      rw [hxy, hw]
    rw [ht5, ht6]; dsimp only [t3, t4]; ring
  have hs7iv : InIV (ivSqrt (ivZ 7)) (Real.sqrt 7) := by simpa using inIV_sqrt (inIV_z 7) (by norm_num)
  have hs21iv : InIV (ivSqrt (ivZ 21)) (Real.sqrt 21) := by simpa using inIV_sqrt (inIV_z 21) (by norm_num)
  have hxIV : InIV (ivDivPos (ivSub (ivSqrt (ivZ 7)) (ivZ 1)) (ivZ 6)) x := by
    convert inIV_divPos (inIV_sub hs7iv (inIV_z 1)) (inIV_z 6) (by unfold ivZ ivC S_val; decide) using 1
    all_goals (try dsimp [x]; norm_num; try ring)
  have hyIV : InIV (ivDivPos (ivSub (ivNeg (ivSqrt (ivZ 7))) (ivZ 1)) (ivZ 6)) y := by
    convert inIV_divPos (inIV_sub (inIV_neg hs7iv) (inIV_z 1)) (inIV_z 6) (by unfold ivZ ivC S_val; decide) using 1
    all_goals (try dsimp [y]; norm_num; try ring)
  have ht3IV : InIV (ivDivPos (ivSub (ivMul (ivZ 3) (ivMul (ivDivPos (ivSub (ivSqrt (ivZ 7)) (ivZ 1)) (ivZ 6))
      (ivDivPos (ivSub (ivSqrt (ivZ 7)) (ivZ 1)) (ivZ 6)))) (ivZ 1)) (ivZ 2)) t3 := by
    convert inIV_divPos (inIV_sub (inIV_mul (inIV_z 3) (inIV_mul hxIV hxIV)) (inIV_z 1)) (inIV_z 2)
      (by unfold ivZ ivC S_val; decide) using 1
    all_goals (try dsimp [t3, x]; norm_num; try ring)
  have ht4IV : InIV (ivDivPos (ivSub (ivMul (ivZ 3) (ivMul (ivDivPos (ivSub (ivNeg (ivSqrt (ivZ 7))) (ivZ 1)) (ivZ 6))
      (ivDivPos (ivSub (ivNeg (ivSqrt (ivZ 7))) (ivZ 1)) (ivZ 6)))) (ivZ 1)) (ivZ 2)) t4 := by
    convert inIV_divPos (inIV_sub (inIV_mul (inIV_z 3) (inIV_mul hyIV hyIV)) (inIV_z 1)) (inIV_z 2)
      (by unfold ivZ ivC S_val; decide) using 1
    all_goals (try dsimp [t4, y]; norm_num; try ring)
  have ht5IV : InIV (ivAdd (ivRat (-1) 6) (ivDivPos (ivSqrt (ivZ 21)) (ivZ 12))) t5 := by
    convert inIV_add (inIV_rat (-1) 6 (by decide)) (inIV_divPos hs21iv (inIV_z 12) (by unfold ivZ ivC S_val; decide)) using 1
    all_goals (try dsimp [t5]; norm_num; try ring)
  have ht6IV : InIV (ivSub (ivRat (-1) 6) (ivDivPos (ivSqrt (ivZ 21)) (ivZ 6))) t6 := by
    convert inIV_sub (inIV_rat (-1) 6 (by decide)) (inIV_divPos hs21iv (inIV_z 6) (by unfold ivZ ivC S_val; decide)) using 1
    all_goals (try dsimp [t6]; norm_num; try ring)
  have hle_tau : ∀ {tIV : IV} {t : ℝ}, tIV.h < tau.l → 0 ≤ (ivAdd (ivZ 1) tIV).l → InIV tIV t →
      0 ≤ 1 + t ∧ 1 + t ≤ 1 + tauR := by
    intro tIV t hlt hnn ht
    have hltR : (tIV.h : ℝ) < tau.l := by exact_mod_cast hlt
    have hnnR : (0 : ℝ) ≤ (ivAdd (ivZ 1) tIV).l := by exact_mod_cast hnn
    have h1 := inIV_add (inIV_z 1) ht
    have ht_lt : (S_val : ℝ) * t < (S_val : ℝ) * tauR := lt_of_le_of_lt ht.2 (lt_of_lt_of_le hltR htau.1)
    have ht_ge : 0 ≤ (S_val : ℝ) * (1 + t) := le_trans hnnR h1.1
    exact ⟨nonneg_of_mul_nonneg_right ht_ge S_posR, by linarith only [lt_of_mul_lt_mul_left ht_lt S_posR.le]⟩
  rw [List.all_eq_true] at hq
  have h_item : ∀ {m : ℤ} {tIV : IV} {t : ℝ}, InIV tIV t → (m, tIV) ∈ Q7_iv →
      0 ≤ 1 + t ∧ 1 + t ≤ 1 + tauR := by
    intro m tIV t htIV hmem
    have hh := hq (m, tIV) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hle_tau hh.2 hh.1 htIV
  have bx := @h_item 3 _ x hxIV (by unfold Q7_iv; simp)
  have by_ := @h_item 3 _ y hyIV (by unfold Q7_iv; simp)
  have bt3 := @h_item 3 _ t3 ht3IV (by unfold Q7_iv; simp)
  have bt4 := @h_item 3 _ t4 ht4IV (by unfold Q7_iv; simp)
  have bt5 := @h_item 6 _ t5 ht5IV (by unfold Q7_iv; simp)
  have bt6 := @h_item 3 _ t6 ht6IV (by unfold Q7_iv; simp)
  have step : ∀ {t : ℝ}, 0 ≤ 1 + t → 1 + t ≤ 1 + tauR →
      (1 + t) ^ k ≤ (1 + tauR) ^ (k - tail) * (1 + t) ^ tail := by
    intro t ht0 htt
    have hk_eq : k = tail + (k - tail) := (Nat.add_sub_cancel' hk).symm
    conv_lhs => rw [hk_eq]
    rw [pow_add]
    calc (1 + t) ^ tail * (1 + t) ^ (k - tail)
        ≤ (1 + t) ^ tail * (1 + tauR) ^ (k - tail) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 htt _) (pow_nonneg ht0 _)
      _ = (1 + tauR) ^ (k - tail) * (1 + t) ^ tail := mul_comm _ _
  have s1 := mul_le_mul_of_nonneg_left (step bx.1 bx.2) (by norm_num : (0 : ℝ) ≤ 3)
  have s2 := mul_le_mul_of_nonneg_left (step by_.1 by_.2) (by norm_num : (0 : ℝ) ≤ 3)
  have s3 := mul_le_mul_of_nonneg_left (step bt3.1 bt3.2) (by norm_num : (0 : ℝ) ≤ 3)
  have s4 := mul_le_mul_of_nonneg_left (step bt4.1 bt4.2) (by norm_num : (0 : ℝ) ≤ 3)
  have s5 := mul_le_mul_of_nonneg_left (step bt5.1 bt5.2) (by norm_num : (0 : ℝ) ≤ 6)
  have s6 := mul_le_mul_of_nonneg_left (step bt6.1 bt6.2) (by norm_num : (0 : ℝ) ≤ 3)
  rw [hsq k, hsq tail]
  have hcomb := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add s1 s2) s3) s4) s5) s6
  calc 3 * (1 + x) ^ k + 3 * (1 + y) ^ k + 3 * (1 + t3) ^ k + 3 * (1 + t4) ^ k + 6 * (1 + t5) ^ k + 3 * (1 + t6) ^ k
      ≤ _ := hcomb
    _ = (1 + tauR) ^ (k - tail) *
        (3 * (1 + x) ^ tail + 3 * (1 + y) ^ tail + 3 * (1 + t3) ^ tail + 3 * (1 + t4) ^ tail + 6 * (1 + t5) ^ tail + 3 * (1 + t6) ^ tail) := by ring

lemma inIV_Q8_shiftSum (hM405 : M405) (k : ℕ) :
    InIV (refMIV Q8_iv k) (shiftSum qEight k) := by
  rcases hM405 with ⟨_, _, _, _, hant⟩
  have hanti := hant (1 / 3) (by norm_num) (by norm_num)
  let t1 : ℝ := (-1 - Real.sqrt 2) / 3
  let t2 : ℝ := -1 / 3
  let t3 : ℝ := (-1 + Real.sqrt 2) / 3
  let t4 : ℝ := 1 / 3
  have hshift : shiftSum qEight k =
      ([(8 : ℝ) * (1 + t1) ^ k, 4 * (1 + t2) ^ k, 8 * (1 + t3) ^ k, 8 * (1 + t4) ^ k]).sum := by
    have hre := hanti.2.1 (fun t => (1 + t) ^ k)
    rw [show shiftSum qEight k = Energy (dot (fun t => (1 + t) ^ k)) (antiprism (1 / 3)) from rfl, hre]
    unfold squareEnergy
    have h2 : (1 - (1 : ℝ) / 3) / Real.sqrt 2 = Real.sqrt 2 / 3 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]; rw [hs2]; ring
    dsimp only
    rw [h2]
    dsimp only [t1, t2, t3, t4]
    simp only [List.sum_cons, List.sum_nil]
    ring
  rw [hshift]
  dsimp only [refMIV, Q8_iv]
  have hs2 : InIV (ivSqrt (ivZ 2)) (Real.sqrt 2) := by
    simpa using inIV_sqrt (inIV_z 2) (by norm_num)
  have ht1IV : InIV (ivDivPos (ivSub (ivZ (-1)) (ivSqrt (ivZ 2))) (ivZ 3)) t1 := by
    convert inIV_divPos (inIV_sub (inIV_z (-1)) hs2) (inIV_z 3) (by unfold ivZ ivC S_val; decide) using 1
    all_goals (try dsimp [t1]; norm_num; try ring)
  have ht2IV : InIV (ivRat (-1) 3) t2 := inIV_rat (-1) 3 (by decide)
  have ht3IV : InIV (ivDivPos (ivAdd (ivZ (-1)) (ivSqrt (ivZ 2))) (ivZ 3)) t3 := by
    convert inIV_divPos (inIV_add (inIV_z (-1)) hs2) (inIV_z 3) (by unfold ivZ ivC S_val; decide) using 1
    all_goals (try dsimp [t3]; norm_num; try ring)
  have ht4IV : InIV (ivRat 1 3) t4 := inIV_rat 1 3 (by decide)
  refine inIV_sumIV ?_
  simp only [List.map_cons, List.map_nil]
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)))
  · convert inIV_mul (inIV_z 8) (inIV_pow (inIV_add (inIV_z 1) ht1IV) k) using 1; simp only [Int.cast_ofNat, Int.cast_one]
  · convert inIV_mul (inIV_z 4) (inIV_pow (inIV_add (inIV_z 1) ht2IV) k) using 1; simp only [Int.cast_ofNat, Int.cast_one]
  · convert inIV_mul (inIV_z 8) (inIV_pow (inIV_add (inIV_z 1) ht3IV) k) using 1; simp only [Int.cast_ofNat, Int.cast_one]
  · convert inIV_mul (inIV_z 8) (inIV_pow (inIV_add (inIV_z 1) ht4IV) k) using 1; simp only [Int.cast_ofNat, Int.cast_one]

lemma Q8_nodes_le_tau {tau : IV} {tauR : ℝ} (htau : InIV tau tauR)
    (hq : Q8_iv.all (fun (_, t) => 0 ≤ (ivAdd (ivZ 1) t).l && t.h < tau.l) = true) (k tail : ℕ)
    (hk : tail ≤ k) (hM405 : M405) :
    shiftSum qEight k ≤ (1 + tauR) ^ (k - tail) * shiftSum qEight tail := by
  rcases hM405 with ⟨_, _, _, _, hant⟩
  have hanti := hant (1 / 3) (by norm_num) (by norm_num)
  let t1 : ℝ := (-1 - Real.sqrt 2) / 3
  let t2 : ℝ := -1 / 3
  let t3 : ℝ := (-1 + Real.sqrt 2) / 3
  let t4 : ℝ := 1 / 3
  have hsq : ∀ (m : ℕ), shiftSum qEight m =
      8 * (1 + t1) ^ m + 4 * (1 + t2) ^ m + 8 * (1 + t3) ^ m + 8 * (1 + t4) ^ m := by
    intro m
    have hre := hanti.2.1 (fun t => (1 + t) ^ m)
    rw [show shiftSum qEight m = Energy (dot (fun t => (1 + t) ^ m)) (antiprism (1 / 3)) from rfl, hre]
    unfold squareEnergy
    have h2 : (1 - (1 : ℝ) / 3) / Real.sqrt 2 = Real.sqrt 2 / 3 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]; rw [hs2]; ring
    dsimp only
    rw [h2]; dsimp only [t1, t2, t3, t4]; ring
  have hs2 : InIV (ivSqrt (ivZ 2)) (Real.sqrt 2) := by
    simpa using inIV_sqrt (inIV_z 2) (by norm_num)
  have ht1IV : InIV (ivDivPos (ivSub (ivZ (-1)) (ivSqrt (ivZ 2))) (ivZ 3)) t1 := by
    convert inIV_divPos (inIV_sub (inIV_z (-1)) hs2) (inIV_z 3) (by unfold ivZ ivC S_val; decide) using 1
    all_goals (try dsimp [t1]; norm_num; try ring)
  have ht2IV : InIV (ivRat (-1) 3) t2 := inIV_rat (-1) 3 (by decide)
  have ht3IV : InIV (ivDivPos (ivAdd (ivZ (-1)) (ivSqrt (ivZ 2))) (ivZ 3)) t3 := by
    convert inIV_divPos (inIV_add (inIV_z (-1)) hs2) (inIV_z 3) (by unfold ivZ ivC S_val; decide) using 1
    all_goals (try dsimp [t3]; norm_num; try ring)
  have ht4IV : InIV (ivRat 1 3) t4 := inIV_rat 1 3 (by decide)
  have hle_tau : ∀ {tIV : IV} {t : ℝ}, tIV.h < tau.l → 0 ≤ (ivAdd (ivZ 1) tIV).l → InIV tIV t →
      0 ≤ 1 + t ∧ 1 + t ≤ 1 + tauR := by
    intro tIV t hlt hnn ht
    have hltR : (tIV.h : ℝ) < tau.l := by exact_mod_cast hlt
    have hnnR : (0 : ℝ) ≤ (ivAdd (ivZ 1) tIV).l := by exact_mod_cast hnn
    have h1 := inIV_add (inIV_z 1) ht
    have ht_lt : (S_val : ℝ) * t < (S_val : ℝ) * tauR := lt_of_le_of_lt ht.2 (lt_of_lt_of_le hltR htau.1)
    have ht_ge : 0 ≤ (S_val : ℝ) * (1 + t) := le_trans hnnR h1.1
    exact ⟨nonneg_of_mul_nonneg_right ht_ge S_posR, by linarith only [lt_of_mul_lt_mul_left ht_lt S_posR.le]⟩
  rw [List.all_eq_true] at hq
  have h_item : ∀ {m : ℤ} {tIV : IV} {t : ℝ}, InIV tIV t → (m, tIV) ∈ Q8_iv →
      0 ≤ 1 + t ∧ 1 + t ≤ 1 + tauR := by
    intro m tIV t htIV hmem
    have hh := hq (m, tIV) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hle_tau hh.2 hh.1 htIV
  have bt1 := @h_item 8 _ t1 ht1IV (by unfold Q8_iv; simp)
  have bt2 := @h_item 4 _ t2 ht2IV (by unfold Q8_iv; simp)
  have bt3 := @h_item 8 _ t3 ht3IV (by unfold Q8_iv; simp)
  have bt4 := @h_item 8 _ t4 ht4IV (by unfold Q8_iv; simp)
  have step : ∀ {t : ℝ}, 0 ≤ 1 + t → 1 + t ≤ 1 + tauR →
      (1 + t) ^ k ≤ (1 + tauR) ^ (k - tail) * (1 + t) ^ tail := by
    intro t ht0 htt
    have hk_eq : k = tail + (k - tail) := (Nat.add_sub_cancel' hk).symm
    conv_lhs => rw [hk_eq]
    rw [pow_add]
    calc (1 + t) ^ tail * (1 + t) ^ (k - tail)
        ≤ (1 + t) ^ tail * (1 + tauR) ^ (k - tail) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 htt _) (pow_nonneg ht0 _)
      _ = (1 + tauR) ^ (k - tail) * (1 + t) ^ tail := mul_comm _ _
  have s1 := mul_le_mul_of_nonneg_left (step bt1.1 bt1.2) (by norm_num : (0 : ℝ) ≤ 8)
  have s2 := mul_le_mul_of_nonneg_left (step bt2.1 bt2.2) (by norm_num : (0 : ℝ) ≤ 4)
  have s3 := mul_le_mul_of_nonneg_left (step bt3.1 bt3.2) (by norm_num : (0 : ℝ) ≤ 8)
  have s4 := mul_le_mul_of_nonneg_left (step bt4.1 bt4.2) (by norm_num : (0 : ℝ) ≤ 8)
  rw [hsq k, hsq tail]
  have hcomb := add_le_add (add_le_add (add_le_add s1 s2) s3) s4
  calc 8 * (1 + t1) ^ k + 4 * (1 + t2) ^ k + 8 * (1 + t3) ^ k + 8 * (1 + t4) ^ k
      ≤ _ := hcomb
    _ = (1 + tauR) ^ (k - tail) * (8 * (1 + t1) ^ tail + 4 * (1 + t2) ^ tail + 8 * (1 + t3) ^ tail + 8 * (1 + t4) ^ tail) := by ring

def evalPolyR (cs : List ℝ) (t : ℝ) : ℝ :=
  cs.reverse.foldl (fun acc c => acc * t + c) 0

lemma evalPolyR_four (c0 c1 c2 c3 t : ℝ) :
    evalPolyR [c0, c1, c2, c3] t = c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 := by
  simp only [evalPolyR, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
             List.foldl_cons, List.foldl_nil]
  ring

lemma evalPolyR_three (c0 c1 c2 t : ℝ) :
    evalPolyR [c0, c1, c2] t = c0 + c1 * t + c2 * t ^ 2 := by
  simp only [evalPolyR, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
             List.foldl_cons, List.foldl_nil]
  ring

lemma inIV_evPoly {csIV : List IV} {csR : List ℝ} {tIV : IV} {t : ℝ}
    (hc : List.Forall₂ InIV csIV csR) (ht : InIV tIV t) :
    InIV (evPolyIV csIV tIV) (evalPolyR csR t) := by
  have go : ∀ (accIV : IV) (accR : ℝ), InIV accIV accR →
      ∀ {xs : List IV} {ys : List ℝ}, List.Forall₂ InIV xs ys →
      InIV (xs.foldl (fun a c => ivAdd (ivMul a tIV) c) accIV) (ys.foldl (fun a c => a * t + c) accR) := by
    intro accIV accR ha xs ys h
    induction h generalizing accIV accR with
    | nil => simpa using ha
    | cons hxy _ ih =>
      simp only [List.foldl_cons]
      exact ih _ _ (inIV_add (inIV_mul ha ht) hxy)
  unfold evPolyIV evalPolyR
  exact go (ivC 0) 0 (inIV_c 0 0 (by ring)) (list_forall2_reverse hc)

lemma hermite_deriv_formula {n : ℕ} (hn : 4 ≤ n) (a : ℝ) :
    deriv (fun x : ℝ => (1 * (1 + x)) ^ n) a = (n : ℝ) * (1 + a) ^ (n - 1) := by
  have h1 : (fun x : ℝ => (1 * (1 + x)) ^ n) = (fun x : ℝ => (1 + x) ^ n) := by ext x; ring
  rw [h1]
  have hd : HasDerivAt (fun x : ℝ => (1 + x) ^ n) ((n : ℝ) * (1 + a) ^ (n - 1)) a := by
    have hb : HasDerivAt (fun x : ℝ => 1 + x) 1 a := (hasDerivAt_id a).const_add 1
    convert (hb.pow n) using 1
    ring
  exact hd.deriv

lemma cubicAt_coeff_form {n : ℕ} (hn : 4 ≤ n) {a b : ℝ} :
    let fa := (1 + a) ^ n
    let fb := (1 + b) ^ n
    let da := (n : ℝ) * (1 + a) ^ (n - 1)
    let db := (n : ℝ) * (1 + b) ^ (n - 1)
    let w := b - a
    let d2 := (fb - fa - da * w) / w ^ 2
    let d3 := (db - da - 2 * (d2 * w)) / w ^ 2
    let c0 := fa - da * a + d2 * a ^ 2 - d3 * (a ^ 2 * b)
    let c1 := da - 2 * (d2 * a) + d3 * (a ^ 2 + 2 * (a * b))
    let c2 := d2 - d3 * (2 * a + b)
    ∀ t : ℝ, cubicAt (fun x => (1 * (1 + x)) ^ n) a b t = c0 + c1 * t + c2 * t ^ 2 + d3 * t ^ 3 := by
  intro fa fb da db w d2 d3 c0 c1 c2 t
  unfold cubicAt
  dsimp only
  rw [hermite_deriv_formula hn a, hermite_deriv_formula hn b]
  have ha : (1 * (1 + a)) ^ n = fa := by dsimp [fa]; ring
  have hb : (1 * (1 + b)) ^ n = fb := by dsimp [fb]; ring
  rw [ha, hb]
  dsimp only [c0, c1, c2, d3, d2, w, fa, fb, da, db]
  ring

lemma hermiteIV_sound {n : ℕ} (hn : 4 ≤ n) {aIV bIV : IV} {a b : ℝ}
    (ha : InIV aIV a) (hb : InIV bIV b)
    (hw2 : 0 < (ivMul (ivSub bIV aIV) (ivSub bIV aIV)).l) :
    let fa := (1 + a) ^ n
    let fb := (1 + b) ^ n
    let da := (n : ℝ) * (1 + a) ^ (n - 1)
    let db := (n : ℝ) * (1 + b) ^ (n - 1)
    let w := b - a
    let d2 := (fb - fa - da * w) / w ^ 2
    let d3 := (db - da - 2 * (d2 * w)) / w ^ 2
    let c0 := fa - da * a + d2 * a ^ 2 - d3 * (a ^ 2 * b)
    let c1 := da - 2 * (d2 * a) + d3 * (a ^ 2 + 2 * (a * b))
    let c2 := d2 - d3 * (2 * a + b)
    List.Forall₂ InIV (hermiteIV n aIV bIV) [c0, c1, c2, d3] := by
  intro fa fb da db w d2 d3 c0 c1 c2
  have hfa := inIV_pow (inIV_add (inIV_z 1) ha) n
  have hfb := inIV_pow (inIV_add (inIV_z 1) hb) n
  have hda := inIV_mul (inIV_z n) (inIV_pow (inIV_add (inIV_z 1) ha) (n - 1))
  have hdb := inIV_mul (inIV_z n) (inIV_pow (inIV_add (inIV_z 1) hb) (n - 1))
  have hwIV := inIV_sub hb ha
  have hw2IV := inIV_mul hwIV hwIV
  have hd2 := inIV_divPos (inIV_sub (inIV_sub hfb hfa) (inIV_mul hda hwIV)) hw2IV hw2
  have hd3 := inIV_divPos (inIV_sub (inIV_sub hdb hda) (inIV_mul (inIV_z 2) (inIV_mul hd2 hwIV))) hw2IV hw2
  have ha2 := inIV_mul ha ha
  have h2ab := inIV_add (inIV_mul (inIV_z 2) ha) hb
  have ha2_2ab := inIV_add ha2 (inIV_mul (inIV_z 2) (inIV_mul ha hb))
  have ha2b := inIV_mul ha2 hb
  have hc0 := inIV_add (inIV_sub hfa (inIV_mul hda ha)) (inIV_sub (inIV_mul hd2 ha2) (inIV_mul hd3 ha2b))
  have hc1 := inIV_add (inIV_sub hda (inIV_mul (inIV_z 2) (inIV_mul hd2 ha))) (inIV_mul hd3 ha2_2ab)
  have hc2 := inIV_sub hd2 (inIV_mul hd3 h2ab)
  dsimp only [hermiteIV]
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)))
  · convert hc0 using 1; dsimp only [c0, c1, c2, d3, d2, w, fa, fb, da, db]; simp only [Int.cast_ofNat, Int.cast_one, Int.cast_natCast]; try ring
  · convert hc1 using 1; dsimp only [c0, c1, c2, d3, d2, w, fa, fb, da, db]; simp only [Int.cast_ofNat, Int.cast_one, Int.cast_natCast]; try ring
  · convert hc2 using 1; dsimp only [c0, c1, c2, d3, d2, w, fa, fb, da, db]; simp only [Int.cast_ofNat, Int.cast_one, Int.cast_natCast]; try ring
  · convert hd3 using 1; dsimp only [c0, c1, c2, d3, d2, w, fa, fb, da, db]; simp only [Int.cast_ofNat, Int.cast_one, Int.cast_natCast]; try ring

def remQuad (n : ℕ) (b t : ℝ) : ℝ :=
  (1 + t) ^ n - (1 + b) ^ (n - 2) * (1 + (2 - (n : ℝ)) * b + ((n : ℝ) - 1 + 1 + (2 - (n : ℝ)) * b) * t + ((n : ℝ) - 1) * t ^ 2)

lemma remQuad_factor {n : ℕ} (hn : 3 ≤ n) (b t : ℝ) :
    remQuad n b t = (1 + t) * ((1 + t) ^ (n - 1) - ((n : ℝ) - 1) * (1 + b) ^ (n - 2) * (1 + t) +
      ((n : ℝ) - 2) * (1 + b) ^ (n - 1)) := by
  unfold remQuad
  have h1t : (1 + t) ^ n = (1 + t) ^ (n - 1) * (1 + t) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have h1b : (1 + b) ^ (n - 1) = (1 + b) ^ (n - 2) * (1 + b) := by
    rw [← pow_succ, show (n - 2) + 1 = n - 1 by omega]
  rw [h1t, h1b]
  ring

private lemma geom_diff_identity (u v : ℝ) : ∀ m : ℕ,
    (u - v) * ∑ j ∈ Finset.range m, u ^ j * v ^ (m - 1 - j) = u ^ m - v ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := geom_diff_identity u v m
    rw [Finset.sum_range_succ]
    have hsplit : ∑ x ∈ Finset.range m, u ^ x * v ^ (m + 1 - 1 - x) =
        v * ∑ x ∈ Finset.range m, u ^ x * v ^ (m - 1 - x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hexp : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hsplit]
    have htop : m + 1 - 1 - m = 0 := by omega
    rw [htop, pow_zero, mul_one, mul_add]
    have h2 : (u - v) * (v * ∑ x ∈ Finset.range m, u ^ x * v ^ (m - 1 - x)) = v * (u ^ m - v ^ m) := by
      rw [mul_left_comm, ih]
    rw [h2]
    ring

lemma am_gm_pow_diff : ∀ (m : ℕ) (u v : ℝ), 2 ≤ m → 0 ≤ u → 0 ≤ v →
    0 ≤ u ^ m - (m : ℝ) * v ^ (m - 1) * u + ((m : ℝ) - 1) * v ^ m := by
  intro m u v hm hu hv
  have hgeo := geom_diff_identity u v m
  have hex : u ^ m - (m : ℝ) * v ^ (m - 1) * u + ((m : ℝ) - 1) * v ^ m =
      (u - v) * ((∑ j ∈ Finset.range m, u ^ j * v ^ (m - 1 - j)) - (m : ℝ) * v ^ (m - 1)) := by
    have hvm : v ^ m = v ^ (m - 1) * v := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have heq : (m : ℝ) * v ^ (m - 1) * u - ((m : ℝ) - 1) * v ^ m =
        (u - v) * ((m : ℝ) * v ^ (m - 1)) + v ^ m := by
      calc (m : ℝ) * v ^ (m - 1) * u - ((m : ℝ) - 1) * v ^ m
          = (m : ℝ) * v ^ (m - 1) * u - (m : ℝ) * (v ^ (m - 1) * v) + v ^ m := by rw [← hvm]; ring
        _ = (u - v) * ((m : ℝ) * v ^ (m - 1)) + v ^ m := by ring
    calc u ^ m - (m : ℝ) * v ^ (m - 1) * u + ((m : ℝ) - 1) * v ^ m
        = (u ^ m - v ^ m) - ((m : ℝ) * v ^ (m - 1) * u - ((m : ℝ) - 1) * v ^ m - v ^ m) := by ring
      _ = (u - v) * ∑ j ∈ Finset.range m, u ^ j * v ^ (m - 1 - j) - (u - v) * ((m : ℝ) * v ^ (m - 1)) := by
          rw [hgeo, heq]; ring
      _ = (u - v) * ((∑ j ∈ Finset.range m, u ^ j * v ^ (m - 1 - j)) - (m : ℝ) * v ^ (m - 1)) := by ring
  rw [hex]
  rcases le_total v u with hvu | huv
  · refine mul_nonneg (sub_nonneg.mpr hvu) ?_
    have hle : (m : ℝ) * v ^ (m - 1) = ∑ _ ∈ Finset.range m, v ^ (m - 1) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hle, sub_nonneg]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hexp : v ^ (m - 1) = v ^ j * v ^ (m - 1 - j) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hexp]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hvu j) (pow_nonneg hv _)
  · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huv) ?_
    have hle : (m : ℝ) * v ^ (m - 1) = ∑ _ ∈ Finset.range m, v ^ (m - 1) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hle, sub_nonpos]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hexp : v ^ (m - 1) = v ^ j * v ^ (m - 1 - j) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hexp]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huv j) (pow_nonneg hv _)

lemma remQuad_nonneg {n : ℕ} (hn : 3 ≤ n) {b t : ℝ} (hb : -1 ≤ b) (ht : -1 ≤ t) :
    0 ≤ remQuad n b t := by
  rw [remQuad_factor hn b t]
  have hu : 0 ≤ 1 + t := by linarith
  have hv : 0 ≤ 1 + b := by linarith
  refine mul_nonneg hu ?_
  have h1 := am_gm_pow_diff (n - 1) (1 + t) (1 + b) (by omega) hu hv
  have hle1 : 1 ≤ n := by omega
  have cast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by push_cast [hle1]; rfl
  have hn2 : (n - 1) - 1 = n - 2 := by omega
  rw [cast1, hn2] at h1
  linarith

lemma remQuad_shift {n : ℕ} (hn : 3 ≤ n) (b h : ℝ) :
    remQuad n b (b + h) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * (1 + b) ^ (n - 2) * h ^ 2 +
      ∑ j ∈ Finset.Icc 3 n, ((Nat.choose n j : ℕ) : ℝ) * (1 + b) ^ (n - j) * h ^ j := by
  have hsum : (1 + (b + h)) ^ n = ∑ j ∈ Finset.range (n + 1),
      ((Nat.choose n j : ℕ) : ℝ) * (1 + b) ^ (n - j) * h ^ j := by
    rw [show 1 + (b + h) = h + (1 + b) by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsplit : Finset.range (n + 1) = {0, 1, 2} ∪ Finset.Icc 3 n := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Icc 3 n) := by
    rw [Finset.disjoint_left]; intro j hj; simp at hj; intro hc; simp at hc; omega
  unfold remQuad
  rw [hsum, hsplit, Finset.sum_union hdisj]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
             OfNat.one_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton,
             Nat.reduceEqDiff, Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one,
             Nat.choose_one_right, pow_one]
  have hch2 : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hle : 1 ≤ n := by omega
    rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num), Nat.cast_mul]
    push_cast [hle]; ring
  have hp1 : (1 + b) ^ n = (1 + b) ^ (n - 2) * (1 + b) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hp2 : (1 + b) ^ (n - 1) = (1 + b) ^ (n - 2) * (1 + b) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  rw [hch2, hp1, hp2]
  ring

lemma remQuad_max_mono {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : -1 ≤ b) :
    Monotone (fun t => remQuad n b (max t b)) := by
  intro x y hxy
  have h0 : 0 ≤ 1 + b := by linarith
  have hrx : max x b = b + max (x - b) 0 := by rcases le_total x b with h | h <;> simp [h] <;> linarith
  have hry : max y b = b + max (y - b) 0 := by rcases le_total y b with h | h <;> simp [h] <;> linarith
  dsimp only
  rw [hrx, hry, remQuad_shift hn b, remQuad_shift hn b]
  have hmax : max (x - b) 0 ≤ max (y - b) 0 := max_le_max (sub_le_sub_right hxy b) le_rfl
  have hx0 : 0 ≤ max (x - b) 0 := le_max_right _ _
  have hnR : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hc2 : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * (1 + b) ^ (n - 2) :=
    mul_nonneg (by nlinarith only [hnR]) (pow_nonneg h0 _)
  refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hmax 2) hc2) ?_
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hmax j) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))

lemma convexOn_pow_max_zero (k : ℕ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => (max t 0) ^ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · simpa using (convexOn_const (1 : ℝ) convex_univ)
  · have hmax : ConvexOn ℝ Set.univ (fun t : ℝ => max t 0) :=
      (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
    have himg : (fun t : ℝ => max t 0) '' Set.univ = Set.Ici (0 : ℝ) := by
      ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ici]
      exact ⟨fun ⟨_, ht⟩ => ht ▸ le_max_right _ _, fun hy => ⟨y, max_eq_left hy⟩⟩
    have hc : ConvexOn ℝ ((fun t : ℝ => max t 0) '' Set.univ) (fun y : ℝ => y ^ k) := by
      rw [himg]; exact convexOn_pow k
    have hm : MonotoneOn (fun y : ℝ => y ^ k) ((fun t : ℝ => max t 0) '' Set.univ) := by
      rw [himg]; exact fun a ha _ _ hab => pow_le_pow_left₀ ha hab k
    exact hc.comp hmax hm

lemma remQuad_max_convex {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : -1 ≤ b) :
    ConvexOn ℝ Set.univ (fun t => remQuad n b (max t b)) := by
  have h0 : 0 ≤ 1 + b := by linarith
  have hfn : (fun t : ℝ => remQuad n b (max t b)) = fun t : ℝ =>
      ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * (1 + b) ^ (n - 2) * (max (t - b) 0) ^ 2 +
      ∑ j ∈ Finset.Icc 3 n, ((Nat.choose n j : ℕ) : ℝ) * (1 + b) ^ (n - j) * (max (t - b) 0) ^ j := by
    ext t
    have hr : max t b = b + max (t - b) 0 := by rcases le_total t b with h | h <;> simp [h] <;> linarith
    rw [hr, remQuad_shift hn b]
  rw [hfn]
  have shift_cvx : ∀ (k : ℕ) (c : ℝ), 0 ≤ c →
      ConvexOn ℝ Set.univ (fun t : ℝ => c * (max (t - b) 0) ^ k) := by
    intro k c hc
    have hc1 : ConvexOn ℝ Set.univ (fun t : ℝ => (max (t + (-b)) 0) ^ k) :=
      (convexOn_pow_max_zero k).comp_affineMap (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (-b))
    simpa [Function.comp_def, sub_eq_add_neg] using hc1.smul hc
  have hnR : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hlead := shift_cvx 2 (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * (1 + b) ^ (n - 2))
    (mul_nonneg (by nlinarith only [hnR]) (pow_nonneg h0 _))
  refine hlead.add ?_
  have hsum : ∀ (S : Finset ℕ),
      ConvexOn ℝ Set.univ (fun t : ℝ => ∑ j ∈ S, ((Nat.choose n j : ℕ) : ℝ) * (1 + b) ^ (n - j) * (max (t - b) 0) ^ j) := by
    intro S
    induction S using Finset.induction with
    | empty => simpa using (convexOn_const (0 : ℝ) convex_univ)
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (shift_cvx a (((Nat.choose n a : ℕ) : ℝ) * (1 + b) ^ (n - a))
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))).add ih
  exact hsum (Finset.Icc 3 n)

lemma quadIV_sound {n : ℕ} (hn : 3 ≤ n) {bIV : IV} {b : ℝ} (hb : InIV bIV b) :
    let ob := (1 + b) ^ (n - 2)
    let B := ((n : ℝ) - 1) * ob
    let C := ob * (1 + (2 - (n : ℝ)) * b)
    List.Forall₂ InIV (quadIV n bIV) [C, B + C, B] := by
  intro ob B C
  have hob := inIV_pow (inIV_add (inIV_z 1) hb) (n - 2)
  have hB : InIV (ivMul (ivZ (n - 1)) (ivPow (ivAdd (ivZ 1) bIV) (n - 2))) B := by
    convert inIV_mul (inIV_z ((n : ℤ) - 1)) hob using 1
    dsimp [B, ob]; simp only [Int.cast_ofNat, Int.cast_one, Int.cast_natCast, Int.cast_sub]; try ring
  have hC : InIV (ivMul (ivPow (ivAdd (ivZ 1) bIV) (n - 2)) (ivAdd (ivZ 1) (ivMul (ivZ (2 - (n : ℤ))) bIV))) C := by
    convert inIV_mul hob (inIV_add (inIV_z 1) (inIV_mul (inIV_z (2 - (n : ℤ))) hb)) using 1
    dsimp [C, ob]; simp only [Int.cast_ofNat, Int.cast_one, Int.cast_natCast, Int.cast_sub]; try ring
  dsimp only [quadIV]
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
  · exact hC
  · exact inIV_add hB hC
  · exact hB

lemma moment1_ge (hM122 : M122) {N : ℕ} {X : Points N} (hX : UnitPoints X) :
    -(N : ℝ) / 2 ≤ moment X 1 := by
  have hm := (hM122 N X hX).1
  have hsq : 0 ≤ ‖∑ i, X i‖ ^ 2 := sq_nonneg _
  linarith

lemma moment2_eq (hM122 : M122) {N : ℕ} {X : Points N} (hX : UnitPoints X) :
    moment X 2 = ((N : ℝ) ^ 2 - 3 * N) / 6 + frameError X / 2 := by
  have hm := (hM122 N X hX).2
  linarith

lemma frameError_nonneg {N : ℕ} (X : Points N) : 0 ≤ frameError X := by
  unfold frameError
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma tensorSq_nonneg {N k : ℕ} (X : Points N) : 0 ≤ tensorSq X k := by
  unfold tensorSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma moment3_ge (hM121 : M121) {N : ℕ} {X : Points N} (hX : UnitPoints X) :
    -(N : ℝ) / 2 ≤ moment X 3 := by
  have hm := hM121 N 3 X hX
  have hnn := tensorSq_nonneg X (k := 3)
  linarith

lemma tensorSq_one_eq {N : ℕ} (X : Points N) :
    tensorSq X 1 = ‖∑ i, X i‖ ^ 2 := by
  unfold tensorSq
  have heq : (∑ a : Fin 1 → Fin 3, (∑ i, ∏ j, X i (a j)) ^ 2) = ∑ c : Fin 3, (∑ i, X i c) ^ 2 := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun a => ?_
    simp [Fin.prod_univ_one]
  rw [heq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hre : (∑ i : Fin N, X i c) = (∑ i : Fin N, X i) c := by simp
  rw [hre, RCLike.inner_apply, conj_trivial, sq]

private lemma pair_eq_of_lt_eq {α : Type*} [LinearOrder α] {p q : α × α}
    (hp : p.1 < p.2) (hq : q.1 < q.2) (heq : ({p.1, p.2} : Finset α) = {q.1, q.2}) : p = q := by
  have hp1 : p.1 ∈ ({q.1, q.2} : Finset α) := heq ▸ Finset.mem_insert_self p.1 {p.2}
  have hp2 : p.2 ∈ ({q.1, q.2} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
  have hq1 : q.1 ∈ ({p.1, p.2} : Finset α) := heq.symm ▸ Finset.mem_insert_self q.1 {q.2}
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 hq1
  rcases hp1 with h1 | h1
  · rcases hp2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hp.ne
    · exact Prod.ext h1 h2
  · rcases hq1 with h2 | h2
    · exact absurd (h2.trans h1) hq.ne
    · have hlt : p.2 < q.2 := h2 ▸ hq
      rw [← h1] at hlt
      exact absurd (lt_trans hp hlt) (lt_irrefl _)

lemma shiftSum_expand (n : ℕ) (X : Points n) :
    shiftSum X 0 = (n : ℝ) * (n - 1) / 2 ∧
    shiftSum X 1 = (n : ℝ) * (n - 1) / 2 + moment X 1 ∧
    shiftSum X 2 = (n : ℝ) * (n - 1) / 2 + 2 * moment X 1 + moment X 2 ∧
    shiftSum X 3 = (n : ℝ) * (n - 1) / 2 + 3 * moment X 1 + 3 * moment X 2 + moment X 3 := by
  have hc0 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (1 : ℝ)) = (n : ℝ) * (n - 1) / 2 := by
    have hcard : (∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card : ℝ) = (n : ℝ) * (n - 1) / 2 := by
      have h1 : (∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card) =
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => (p.1, p.2)) (fun p hp => by simp at hp ⊢; exact hp)
          (fun p _ q _ hpq => by
            rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
            simp only [Prod.mk.injEq] at hpq
            rw [hpq.1, hpq.2])
          (fun p hp => ⟨⟨p.1, p.2⟩, by simp at hp ⊢; exact hp, rfl⟩)
      have h2 : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = Nat.choose n 2 := by
        calc (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card
            = ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
              refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
              · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
              · intro p hp q hq hpq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
                exact pair_eq_of_lt_eq hp hq hpq
              · intro s hs; rw [Finset.mem_powersetCard] at hs
                rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
                rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
                · exact ⟨(a, b), by simp [hlt_ab], rfl⟩
                · exact ⟨(b, a), by simp [hgt_ab], Finset.pair_comm b a⟩
          _ = Nat.choose n 2 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hcard_eq : (∑ i : Fin n, ((Finset.univ.filter (fun j : Fin n => i < j)).card : ℝ)) = (Nat.choose n 2 : ℝ) := by
        exact_mod_cast h1.trans h2
      rw [hcard_eq, Nat.choose_two_right,
          Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num), Nat.cast_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · push_cast [hn]; ring
    simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using hcard
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [shiftSum, Energy, dot] using hc0
  · have hsum : shiftSum X 1 =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (1 : ℝ)) + moment X 1 := by
      simp only [shiftSum, moment, Energy, dot, pow_one]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
    linarith [hsum, hc0]
  · have hsum : shiftSum X 2 =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (1 : ℝ)) + 2 * moment X 1 + moment X 2 := by
      simp only [shiftSum, moment, Energy, dot]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith [hsum, hc0]
  · have hsum : shiftSum X 3 =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (1 : ℝ)) + 3 * moment X 1 + 3 * moment X 2 + moment X 3 := by
      simp only [shiftSum, moment, Energy, dot]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith [hsum, hc0]

lemma shiftSum_poly_sum {n : ℕ} (X : Points n) (c0 c1 c2 c3 : ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (c0 + c1 * ⟪X i, X j⟫ + c2 * ⟪X i, X j⟫ ^ 2 + c3 * ⟪X i, X j⟫ ^ 3)) =
    c0 * ((n : ℝ) * (n - 1) / 2) + c1 * moment X 1 + c2 * moment X 2 + c3 * moment X 3 := by
  have hc0 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (1 : ℝ)) = (n : ℝ) * (n - 1) / 2 := by
    simpa [shiftSum, Energy, dot] using (shiftSum_expand n X).1
  simp only [moment, Energy, dot, Finset.mul_sum]
  rw [← hc0, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma poly_base_bound {N : ℕ} (hM121 : M121) (hM122 : M122) {X : Points N} (hX : UnitPoints X)
    {c0 c1 c2 c3 gamma : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hg1 : gamma ≤ c1 / 3) (hg2 : gamma ≤ c2 / 3) (hg3 : gamma ≤ c3) (hgnn : 0 ≤ gamma) :
    c0 * ((N : ℝ) * (N - 1) / 2) + c1 * (-(N : ℝ) / 2) + c2 * (((N : ℝ) ^ 2 - 3 * N) / 6) + c3 * (-(N : ℝ) / 2) +
      gamma * (shiftSum X 3 - ((N : ℝ) * (N - 1) / 2 - 7 * N / 2 + (N : ℝ) ^ 2 / 2)) ≤
    c0 * ((N : ℝ) * (N - 1) / 2) + c1 * moment X 1 + c2 * moment X 2 + c3 * moment X 3 := by
  have hm1 := (hM122 N X hX).1
  have hm2 := (hM122 N X hX).2
  have hm3 := hM121 N 3 X hX
  have he1 : moment X 1 = -(N : ℝ) / 2 + tensorSq X 1 / 2 := by rw [tensorSq_one_eq]; linarith
  have he2 : moment X 2 = ((N : ℝ) ^ 2 - 3 * N) / 6 + frameError X / 2 := by linarith
  have he3 : moment X 3 = -(N : ℝ) / 2 + tensorSq X 3 / 2 := by linarith
  have hs3 : shiftSum X 3 - ((N : ℝ) * (N - 1) / 2 - 7 * N / 2 + (N : ℝ) ^ 2 / 2) =
      3 / 2 * tensorSq X 1 + 3 / 2 * frameError X + 1 / 2 * tensorSq X 3 := by
    rw [(shiftSum_expand N X).2.2.2, he1, he2, he3]; ring
  rw [he1, he2, he3, hs3]
  have t1 : 0 ≤ tensorSq X 1 := tensorSq_nonneg X
  have t2 : 0 ≤ frameError X := frameError_nonneg X
  have t3 : 0 ≤ tensorSq X 3 := tensorSq_nonneg X
  nlinarith

lemma unit_dot_mem {N : ℕ} {X : Points N} (hX : UnitPoints X) (i j : Fin N) :
    ⟪X i, X j⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 := real_inner_le_norm (X i) (X j)
  have h2 := real_inner_le_norm (-X i) (X j)
  rw [hX i, hX j, mul_one] at h1
  rw [inner_neg_left, norm_neg, hX i, hX j, mul_one] at h2
  exact ⟨by linarith, h1⟩

lemma jensen_edge_subset {N k n : ℕ} {X : Points N} (hX : UnitPoints X) (hk : 0 < k) (hn : 1 ≤ n)
    {A : Finset (Fin N × Fin N)} (hAc : A.card = k) (hAlt : ∀ e ∈ A, e.1 < e.2)
    {tau : ℝ} (htau : -1 ≤ tau) (hsum : (k : ℝ) * tau ≤ ∑ e ∈ A, dGram X e.1 e.2) :
    (k : ℝ) * (1 + tau) ^ n ≤ shiftSum X n := by
  let g : ℝ → ℝ := fun t => (max (1 + t) 0) ^ n
  let am : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ 1
  have hf : (fun t : ℝ => max (am t) 0 ^ n) = g :=
    funext fun t => by dsimp [am, g]; rw [add_comm]; rfl
  have hcvx : ConvexOn ℝ Set.univ g := by
    rw [← hf]
    exact (convexOn_pow_max_zero n).comp_affineMap am
  have hmono : Monotone g := by
    intro a b hab
    dsimp [g]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (add_le_add_right hab 1) le_rfl) n
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hw0 : ∀ e ∈ A, (0 : ℝ) ≤ 1 / (k : ℝ) := fun _ _ => div_nonneg zero_le_one hkR.le
  have hw1 : ∑ _ ∈ A, (1 / (k : ℝ)) = 1 := by
    rw [Finset.sum_const, hAc, nsmul_eq_mul, mul_one_div_cancel hkR.ne']
  have hj := hcvx.map_sum_le hw0 hw1 (fun e _ => Set.mem_univ (dGram X e.1 e.2))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hmean : tau ≤ (1 / (k : ℝ)) * ∑ e ∈ A, dGram X e.1 e.2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ hkR, mul_comm]; exact hsum
  have htau_ge : (1 + tau) ^ n ≤ g ((1 / (k : ℝ)) * ∑ e ∈ A, dGram X e.1 e.2) := by
    have hgt : (1 + tau) ^ n = g tau := by dsimp [g]; rw [max_eq_left (by linarith)]
    rw [hgt]; exact hmono hmean
  have hmul : (k : ℝ) * (1 + tau) ^ n ≤ ∑ e ∈ A, (1 + dGram X e.1 e.2) ^ n := by
    have hj' := le_trans htau_ge hj
    rw [mul_comm (k : ℝ) ((1 + tau) ^ n), ← le_div_iff₀ hkR]
    calc (1 + tau) ^ n ≤ (1 / (k : ℝ)) * ∑ e ∈ A, g (dGram X e.1 e.2) := hj'
      _ = (∑ e ∈ A, (1 + dGram X e.1 e.2) ^ n) / k := by
        rw [one_div_mul_eq_div]; congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        have hdot := (unit_dot_mem hX e.1 e.2).1
        dsimp [g, dGram]; rw [max_eq_left (by linarith)]
  have hsub : ∑ e ∈ A, (1 + dGram X e.1 e.2) ^ n ≤ shiftSum X n := by
    let allPairs := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
    have hAsub : A ⊆ allPairs := fun e he => by simp [allPairs, hAlt e he]
    have hnn : ∀ e ∈ allPairs, 0 ≤ (1 + dGram X e.1 e.2) ^ n := fun e _ =>
      pow_nonneg (by dsimp [dGram]; linarith [(unit_dot_mem hX e.1 e.2).1]) n
    have hle_all := Finset.sum_le_sum_of_subset_of_nonneg hAsub fun e he _ => hnn e he
    have heq_all : ∑ e ∈ allPairs, (1 + dGram X e.1 e.2) ^ n = shiftSum X n := by
      have hsig : ∑ p ∈ allPairs, (1 + dGram X p.1 p.2) ^ n =
          ∑ p ∈ Finset.univ.sigma (fun i : Fin N => Finset.univ.filter (fun j : Fin N => i < j)),
            (1 + dGram X p.1 p.2) ^ n := by
        refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => by simp [allPairs] at hp ⊢; exact hp)
          (by rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl)
          (fun p hp => ⟨(p.1, p.2), by simp [allPairs] at hp ⊢; exact hp, rfl⟩)
          (fun _ _ => rfl)
      rw [hsig, Finset.sum_sigma]; rfl
    rwa [heq_all] at hle_all
  exact le_trans hmul hsub

lemma jensen_rem_subset {N k : ℕ} {X : Points N} (hX : UnitPoints X) (hk : 0 < k)
    {A : Finset (Fin N × Fin N)} (hAc : A.card = k) (hAlt : ∀ e ∈ A, e.1 < e.2)
    {tau : ℝ} (hsum : (k : ℝ) * tau ≤ ∑ e ∈ A, dGram X e.1 e.2)
    {rem : ℝ → ℝ} (hnn : ∀ t, -1 ≤ t → 0 ≤ rem t) (hmono : Monotone rem) (hcvx : ConvexOn ℝ Set.univ rem) :
    (k : ℝ) * rem tau ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), rem ⟪X i, X j⟫ := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hw0 : ∀ e ∈ A, (0 : ℝ) ≤ 1 / (k : ℝ) := fun _ _ => div_nonneg zero_le_one hkR.le
  have hw1 : ∑ _ ∈ A, (1 / (k : ℝ)) = 1 := by
    rw [Finset.sum_const, hAc, nsmul_eq_mul, mul_one_div_cancel hkR.ne']
  have hj := hcvx.map_sum_le hw0 hw1 (fun e _ => Set.mem_univ (dGram X e.1 e.2))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hmean : tau ≤ (1 / (k : ℝ)) * ∑ e ∈ A, dGram X e.1 e.2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ hkR, mul_comm]; exact hsum
  have hmul : (k : ℝ) * rem tau ≤ ∑ e ∈ A, rem (dGram X e.1 e.2) := by
    have hj' := le_trans (hmono hmean) hj
    rw [mul_comm (k : ℝ) (rem tau), ← le_div_iff₀ hkR]
    calc rem tau ≤ (1 / (k : ℝ)) * ∑ e ∈ A, rem (dGram X e.1 e.2) := hj'
      _ = (∑ e ∈ A, rem (dGram X e.1 e.2)) / k := by rw [one_div_mul_eq_div]
  let allPairs := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
  have hAsub : A ⊆ allPairs := fun e he => by simp [allPairs, hAlt e he]
  have hle_all := Finset.sum_le_sum_of_subset_of_nonneg hAsub fun e _ _ =>
    hnn (dGram X e.1 e.2) (unit_dot_mem hX e.1 e.2).1
  have heq_all : ∑ e ∈ allPairs, rem (dGram X e.1 e.2) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), rem ⟪X i, X j⟫ := by
    have hsig : ∑ p ∈ allPairs, rem (dGram X p.1 p.2) =
        ∑ p ∈ Finset.univ.sigma (fun i : Fin N => Finset.univ.filter (fun j : Fin N => i < j)),
          rem (dGram X p.1 p.2) := by
      refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => by simp [allPairs] at hp ⊢; exact hp)
        (by rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl)
        (fun p hp => ⟨(p.1, p.2), by simp [allPairs] at hp ⊢; exact hp, rfl⟩)
        (fun _ _ => rfl)
    rw [hsig, Finset.sum_sigma]; rfl
  exact le_trans hmul (heq_all ▸ hle_all)

lemma meanBelow_mono {N : ℕ} (X : Points N) {k1 k2 : ℕ} {t : ℝ} (hk1 : 0 < k1) (hk12 : k1 ≤ k2)
    (hnot : ¬meanBelow X k2 t) : ∃ A : Finset (Fin N × Fin N),
      A.card = k1 ∧ (∀ e ∈ A, e.1 < e.2) ∧ (k1 : ℝ) * t ≤ ∑ e ∈ A, dGram X e.1 e.2 := by
  unfold meanBelow at hnot
  push Not at hnot
  rcases hnot with ⟨A2, hA2c, hA2lt, hA2sum⟩
  let S := A2.powersetCard k1
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, hA2c]
    exact Nat.choose_pos hk12
  by_contra hnone
  have hlt_each : ∀ B ∈ S, ∑ e ∈ B, dGram X e.1 e.2 < (k1 : ℝ) * t := by
    intro B hB
    rw [Finset.mem_powersetCard] at hB
    by_contra hge
    exact hnone ⟨B, hB.2, fun e he => hA2lt e (hB.1 he), le_of_not_gt hge⟩
  have hsum_lt : ∑ B ∈ S, ∑ e ∈ B, dGram X e.1 e.2 < ∑ _ ∈ S, (k1 : ℝ) * t :=
    Finset.sum_lt_sum_of_nonempty hS_ne hlt_each
  have hcard_flt : ∀ e ∈ A2, (S.filter fun B => e ∈ B).card = Nat.choose (k2 - 1) (k1 - 1) := by
    intro e he
    have hbij : (S.filter fun B => e ∈ B).card = ((A2.erase e).powersetCard (k1 - 1)).card := by
      refine Finset.card_bij (fun B _ => B.erase e) ?_ ?_ ?_
      · intro B hB
        simp only [Finset.mem_filter, S, Finset.mem_powersetCard] at hB ⊢
        exact ⟨Finset.erase_subset_erase e hB.1.1, by rw [Finset.card_erase_of_mem hB.2, hB.1.2]⟩
      · intro B1 hB1 B2 hB2 heq
        simp only [Finset.mem_filter] at hB1 hB2
        rw [← Finset.insert_erase hB1.2, ← Finset.insert_erase hB2.2, heq]
      · intro B hB
        rw [Finset.mem_powersetCard] at hB
        have hnot_in : e ∉ B := fun hc => (Finset.mem_erase.mp (hB.1 hc)).1 rfl
        refine ⟨insert e B, ?_, Finset.erase_insert hnot_in⟩
        simp only [Finset.mem_filter, S, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
        exact ⟨Finset.insert_subset_iff.mpr ⟨he, fun x hx => (Finset.erase_subset e A2) (hB.1 hx)⟩,
               by rw [Finset.card_insert_of_notMem hnot_in, hB.2, Nat.sub_add_cancel hk1]⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem he, hA2c]
  have hdouble : ∑ B ∈ S, ∑ e ∈ B, dGram X e.1 e.2 =
      ((Nat.choose (k2 - 1) (k1 - 1) : ℕ) : ℝ) * ∑ e ∈ A2, dGram X e.1 e.2 := by
    have hswap : ∀ B ∈ S, ∑ e ∈ B, dGram X e.1 e.2 = ∑ e ∈ A2, if e ∈ B then dGram X e.1 e.2 else 0 := by
      intro B hB
      rw [Finset.mem_powersetCard] at hB
      rw [← Finset.sum_filter]
      congr 1; ext e; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hB.1 h, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast hcard_flt e he
  have hrhs_eq : ∑ _ ∈ S, (k1 : ℝ) * t = ((Nat.choose k2 k1 : ℕ) : ℝ) * ((k1 : ℝ) * t) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hA2c]
  have hidR : ((Nat.choose k2 k1 : ℕ) : ℝ) * (k1 : ℝ) = ((Nat.choose (k2 - 1) (k1 - 1) : ℕ) : ℝ) * (k2 : ℝ) := by
    have hswap1 : ∀ B ∈ S, (B.card : ℝ) = ∑ e ∈ A2, if e ∈ B then (1 : ℝ) else 0 := by
      intro B hB
      rw [Finset.mem_powersetCard] at hB
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc : B.card = (A2.filter fun e => e ∈ B).card := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hB.1]
      exact_mod_cast hc
    have hlhs : ∑ B ∈ S, (B.card : ℝ) = ((Nat.choose k2 k1 : ℕ) : ℝ) * (k1 : ℝ) := by
      have hcon : ∀ B ∈ S, (B.card : ℝ) = (k1 : ℝ) := fun B hB => by
        rw [Finset.mem_powersetCard] at hB; exact_mod_cast hB.2
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hA2c]
    have hrhs1 : ∑ B ∈ S, (B.card : ℝ) = ∑ e ∈ A2, ((S.filter fun B => e ∈ B).card : ℝ) := by
      rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrhs2 : ∑ e ∈ A2, ((S.filter fun B => e ∈ B).card : ℝ) = ((Nat.choose (k2 - 1) (k1 - 1) : ℕ) : ℝ) * (k2 : ℝ) := by
      have hcon : ∀ e ∈ A2, ((S.filter fun B => e ∈ B).card : ℝ) = ((Nat.choose (k2 - 1) (k1 - 1) : ℕ) : ℝ) :=
        fun e he => by exact_mod_cast hcard_flt e he
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, hA2c, mul_comm]
    linarith only [hlhs, hrhs1, hrhs2]
  have hcm : ((Nat.choose k2 k1 : ℕ) : ℝ) * ((k1 : ℝ) * t) ≤
      ((Nat.choose (k2 - 1) (k1 - 1) : ℕ) : ℝ) * ∑ e ∈ A2, dGram X e.1 e.2 := by
    calc ((Nat.choose k2 k1 : ℕ) : ℝ) * ((k1 : ℝ) * t)
        = (((Nat.choose k2 k1 : ℕ) : ℝ) * (k1 : ℝ)) * t := by ring
      _ = (((Nat.choose (k2 - 1) (k1 - 1) : ℕ) : ℝ) * (k2 : ℝ)) * t := by rw [hidR]
      _ = ((Nat.choose (k2 - 1) (k1 - 1) : ℕ) : ℝ) * ((k2 : ℝ) * t) := by ring
      _ ≤ ((Nat.choose (k2 - 1) (k1 - 1) : ℕ) : ℝ) * ∑ e ∈ A2, dGram X e.1 e.2 :=
        mul_le_mul_of_nonneg_left hA2sum (Nat.cast_nonneg _)
  linarith [hsum_lt, hdouble, hrhs_eq, hcm]

lemma inCap_edge_subset_nn {N r : ℕ} {X : Points N} {h : ℝ} (hX : UnitPoints X)
    (hr : 2 ≤ r) (hh : 0 ≤ h) (hcap : inCap X r h) :
    let k := r * (r - 1) / 2
    let tau := ((r : ℝ) * h ^ 2 - 1) / (r - 1)
    ∃ A : Finset (Fin N × Fin N),
      A.card = k ∧ (∀ e ∈ A, e.1 < e.2) ∧ (k : ℝ) * tau ≤ ∑ e ∈ A, dGram X e.1 e.2 := by
  rcases hcap with ⟨e, I, he_norm, hIc, hIh⟩
  let A := (I ×ˢ I).filter (fun p => p.1 < p.2)
  have hAc : A.card = r * (r - 1) / 2 := by
    have hbij : A.card = (I.powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hp ⊢
        exact ⟨Finset.insert_subset_iff.mpr ⟨hp.1.1, Finset.singleton_subset_iff.mpr hp.1.2⟩,
               Finset.card_pair hp.2.ne⟩
      · intro p hp q hq hpq
        simp only [A, Finset.mem_filter] at hp hq
        exact pair_eq_of_lt_eq hp.2 hq.2 hpq
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
        rcases lt_or_gt_of_ne hab with h1 | h1
        · exact ⟨(a, b), by simp [A, h1, hs.1 (Finset.mem_insert_self a {b}), hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))], rfl⟩
        · exact ⟨(b, a), by simp [A, h1, hs.1 (Finset.mem_insert_self a {b}), hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))], Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, hIc, Nat.choose_two_right]
  have hAlt : ∀ p ∈ A, p.1 < p.2 := fun p hp => (Finset.mem_filter.mp hp).2
  have hsum_e : (r : ℝ) * h ≤ ⟪∑ i ∈ I, X i, e⟫ := by
    rw [sum_inner]
    calc (r : ℝ) * h = ∑ _ ∈ I, h := by rw [Finset.sum_const, hIc, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I, ⟪X i, e⟫ := Finset.sum_le_sum fun i hi => hIh i hi
  have hcs : ((r : ℝ) * h) ^ 2 ≤ ‖∑ i ∈ I, X i‖ ^ 2 := by
    have hnn : 0 ≤ (r : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
    have h1 := pow_le_pow_left₀ hnn hsum_e 2
    have h2 : ⟪∑ i ∈ I, X i, e⟫ ^ 2 ≤ ‖∑ i ∈ I, X i‖ ^ 2 := by
      have hcs0 := abs_real_inner_le_norm (∑ i ∈ I, X i) e
      rw [he_norm, mul_one] at hcs0
      rw [← sq_abs ⟪∑ i ∈ I, X i, e⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs0 2
    exact le_trans h1 h2
  have hexpand : ‖∑ i ∈ I, X i‖ ^ 2 = (r : ℝ) + 2 * ∑ p ∈ A, dGram X p.1 p.2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    have hsq_eq : ∑ i ∈ I, ∑ j ∈ I, ⟪X i, X j⟫ = ∑ p ∈ I ×ˢ I, ⟪X p.1, X p.2⟫ := by
      rw [← Finset.sum_product']
    rw [hsq_eq]
    let D := (I ×ˢ I).filter (fun p => p.1 = p.2)
    let U := (I ×ˢ I).filter (fun p => p.1 < p.2)
    let L := (I ×ˢ I).filter (fun p => p.2 < p.1)
    have hsplit : I ×ˢ I = D ∪ (U ∪ L) := by
      ext p; simp only [D, U, L, Finset.mem_product, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h; rcases lt_trichotomy p.1 p.2 with h1 | h1 | h1
        · right; left; exact ⟨h, h1⟩
        · left; exact ⟨h, h1⟩
        · right; right; exact ⟨h, h1⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint D (U ∪ L) := by
      rw [Finset.disjoint_left]; intro p hp
      simp only [D, Finset.mem_filter] at hp
      intro hc; simp only [U, L, Finset.mem_union, Finset.mem_filter] at hc
      rcases hc with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> [exact absurd hp.2 hlt.ne; exact absurd hp.2 hgt.ne']
    have hd2 : Disjoint U L := by
      rw [Finset.disjoint_left]; intro p hp
      simp only [U, Finset.mem_filter] at hp
      intro hc; simp only [L, Finset.mem_filter] at hc
      exact absurd hp.2 (lt_asymm hc.2)
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
    have hD : ∑ p ∈ D, ⟪X p.1, X p.2⟫ = (r : ℝ) := by
      have hbij : ∑ p ∈ D, ⟪X p.1, X p.2⟫ = ∑ i ∈ I, ⟪X i, X i⟫ := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p hp q hq hpq
          have hp2 := (Finset.mem_filter.mp hp).2
          have hq2 := (Finset.mem_filter.mp hq).2
          exact Prod.ext hpq (hp2.symm.trans (hpq.trans hq2))
        · intro i hi; exact ⟨(i, i), by simp [D, hi], rfl⟩
        · intro p hp; rw [(Finset.mem_filter.mp hp).2]
      rw [hbij]
      calc ∑ i ∈ I, ⟪X i, X i⟫ = ∑ _ ∈ I, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by rw [real_inner_self_eq_norm_sq, hX i, one_pow]
        _ = (r : ℝ) := by simp [hIc]
    have hU : ∑ p ∈ U, ⟪X p.1, X p.2⟫ = ∑ p ∈ A, dGram X p.1 p.2 := rfl
    have hL : ∑ p ∈ L, ⟪X p.1, X p.2⟫ = ∑ p ∈ A, dGram X p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [L, A, Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p _ q _ hpq; exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
      · intro p hp; simp only [L, A, Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
      · intro p _; dsimp [dGram]; exact (real_inner_comm (X p.1) (X p.2)).symm
    rw [hD, hU, hL]; ring
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hrne : (r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hk2 : 2 * (r * (r - 1) / 2 : ℕ) = r * (r - 1) := by
    have : 2 ∣ r * (r - 1) := Nat.even_mul_pred_self r |>.two_dvd
    omega
  have hkR : 2 * ((r * (r - 1) / 2 : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      have : 1 ≤ r := by omega
      push_cast [this]; rfl
    rw [← hcast]
    exact_mod_cast hk2
  refine ⟨A, hAc, hAlt, ?_⟩
  have h1 : (r : ℝ) ^ 2 * h ^ 2 ≤ (r : ℝ) + 2 * ∑ p ∈ A, dGram X p.1 p.2 := by linarith [hcs, hexpand]
  calc ((r * (r - 1) / 2 : ℕ) : ℝ) * (((r : ℝ) * h ^ 2 - 1) / ((r : ℝ) - 1))
      = (2 * ((r * (r - 1) / 2 : ℕ) : ℝ)) * (((r : ℝ) * h ^ 2 - 1) / ((r : ℝ) - 1)) / 2 := by ring
    _ = ((r : ℝ) * ((r : ℝ) - 1)) * (((r : ℝ) * h ^ 2 - 1) / ((r : ℝ) - 1)) / 2 := by rw [hkR]
    _ = ((r : ℝ) ^ 2 * h ^ 2 - (r : ℝ)) / 2 := by field_simp [hrne]; try ring
    _ ≤ ∑ p ∈ A, dGram X p.1 p.2 := by linarith

lemma inCap2_of_edge_ge {N k : ℕ} {X : Points N} (hX : UnitPoints X) (hk : 0 < k)
    {tau : ℝ} (htau : -1 < tau) {A : Finset (Fin N × Fin N)} (hAc : A.card = k)
    (hAlt : ∀ e ∈ A, e.1 < e.2) (hsum : (k : ℝ) * tau ≤ ∑ e ∈ A, dGram X e.1 e.2) :
    inCap X 2 (Real.sqrt ((1 + tau) / 2)) := by
  have hAne : A.Nonempty := by rw [← Finset.card_pos, hAc]; exact hk
  have hex : ∃ p ∈ A, tau ≤ dGram X p.1 p.2 := by
    by_contra hlt
    push Not at hlt
    have hslt : ∑ p ∈ A, dGram X p.1 p.2 < ∑ _ ∈ A, tau := Finset.sum_lt_sum_of_nonempty hAne hlt
    rw [Finset.sum_const, hAc, nsmul_eq_mul] at hslt
    linarith
  rcases hex with ⟨⟨i, j⟩, hij_mem, hij_ge⟩
  dsimp [dGram] at hij_ge
  have hij : i < j := hAlt (i, j) hij_mem
  let u := X i + X j
  have hu_sq : ‖u‖ ^ 2 = 2 * (1 + ⟪X i, X j⟫) := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [u]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hX i, hX j, real_inner_comm (X j) (X i)]
    ring
  have hu_pos : 0 < ‖u‖ := by
    have hpos2 : 0 < ‖u‖ ^ 2 := by rw [hu_sq]; linarith only [htau, hij_ge]
    exact lt_of_le_of_ne (norm_nonneg u) (sq_pos_iff.mp hpos2).symm
  let e : E := (‖u‖⁻¹) • u
  refine ⟨e, {i, j}, ?_, Finset.card_pair hij.ne, fun q hq => ?_⟩
  · dsimp [e]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  · have hsqrt_le : Real.sqrt ((1 + tau) / 2) ≤ ‖u‖ / 2 := by
      have hsq : ((1 + tau) / 2 : ℝ) ≤ (‖u‖ / 2) ^ 2 := by rw [div_pow, hu_sq]; linarith only [hij_ge]
      exact le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq (div_nonneg hu_pos.le (by norm_num))])
    have hinner_u : ⟪X q, u⟫ = ‖u‖ ^ 2 / 2 := by
      rcases Finset.mem_insert.mp hq with hqi | hq'
      · rw [hqi]; dsimp [u]; rw [inner_add_right, real_inner_self_eq_norm_sq, hX i, hu_sq]; ring
      · have hqj : q = j := Finset.mem_singleton.mp hq'
        rw [hqj]; dsimp [u]; rw [inner_add_right, real_inner_self_eq_norm_sq, hX j, real_inner_comm, hu_sq]; ring
    have he_eq : ⟪X q, e⟫ = ‖u‖ / 2 := by
      dsimp [e]; rw [inner_smul_right, hinner_u]; field_simp [hu_pos.ne']; try ring
    linarith only [hsqrt_le, he_eq]

lemma inCap_mono {N r1 r2 : ℕ} {X : Points N} {h : ℝ} (h12 : r1 ≤ r2)
    (hcap : inCap X r2 h) : inCap X r1 h := by
  rcases hcap with ⟨e, I, hn, hIc, hIh⟩
  obtain ⟨J, hJI, hJc⟩ := Finset.exists_subset_card_eq (le_of_le_of_eq h12 hIc.symm)
  exact ⟨e, J, hn, hJc, fun i hi => hIh i (hJI hi)⟩

lemma design2_moments {N : ℕ} (hM121 : M121) (hM122 : M122) {Y : Points N}
    (hYu : UnitPoints Y) (hYd : IsDesign2 Y) :
    moment Y 1 = -(N : ℝ) / 2 ∧ moment Y 2 = ((N : ℝ) ^ 2 - 3 * N) / 6 ∧
    shiftSum Y 1 ≤ (N : ℝ) * (N - 1) / 2 - (N : ℝ) / 2 ∧
    shiftSum Y 2 ≤ (N : ℝ) * (N - 1) / 2 - (N : ℝ) + ((N : ℝ) ^ 2 - 3 * N) / 6 := by
  have hm1 := (hM122 N Y hYu).1
  have hm2 := (hM122 N Y hYu).2
  have hc : ∑ i, Y i = 0 := hYd.1
  have hfe : frameError Y = 0 := by
    unfold frameError
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [hYd.2 a b, sub_self, sq_eq_zero_iff]
  rw [hc, norm_zero, zero_pow (by decide)] at hm1
  rw [hfe, zero_div, add_zero] at hm2
  have he := shiftSum_expand N Y
  refine ⟨by linarith, by linarith, by linarith [he.2.1], by linarith [he.2.2.1]⟩

lemma design3_qEight_three (hM121 : M121) (hM122 : M122) (hM405 : M405) :
    shiftSum qEight 3 = (8 : ℝ) * (8 - 1) / 2 - 7 * 8 / 2 + 8 ^ 2 / 2 := by
  rcases hM405 with ⟨_, hc8, hd3, _, _⟩
  have hYu : UnitPoints qEight := hc8.2
  have hYd2 : IsDesign2 qEight := hd3.1
  have hm := design2_moments hM121 hM122 hYu hYd2
  have hm3 := hM121 8 3 qEight hYu
  have hts : tensorSq qEight 3 = 0 := by
    unfold tensorSq
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [sq_eq_zero_iff]
    simp_rw [Fin.prod_univ_three]
    have ht3 := hd3.2 (a 0) (a 1) (a 2)
    simpa [mul_assoc] using ht3
  rw [hts, zero_sub] at hm3
  have he := (shiftSum_expand 8 qEight).2.2.2
  norm_num at hm hm3 he
  linarith only [hm.1, hm.2.1, hm3, he]

lemma shiftSum3_ge_base (hM121 : M121) (hM122 : M122) {N : ℕ} {X : Points N} (hX : UnitPoints X) :
    (N : ℝ) * (N - 1) / 2 - 7 * N / 2 + (N : ℝ) ^ 2 / 2 ≤ shiftSum X 3 := by
  have hm1 := moment1_ge hM122 hX
  have hm2 := moment2_eq hM122 hX
  have hm3 := moment3_ge hM121 hX
  have hfe := frameError_nonneg X
  have he := (shiftSum_expand N X).2.2.2
  linarith

lemma remPower_one_cube_props (hM407 : M407) {n : ℕ} (hn : 4 ≤ n) {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) :
    let R := remPower n 1 a b
    (∀ t, -1 ≤ t → 0 ≤ R t) ∧ Monotone (fun t => R (max t b)) ∧ ConvexOn ℝ Set.univ (fun t => R (max t b)) := by
  have h := hM407 n 1 a b hn zero_lt_one ha hab
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private lemma inIV_pairs_nat (N : ℕ) :
    InIV (ivZ ((N : ℤ) * ((N : ℤ) - 1) / 2)) ((N : ℝ) * (N - 1) / 2) := by
  let q : ℕ := N * (N - 1) / 2
  have h2q : 2 * q = N * (N - 1) := Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
  have hqZ : (N : ℤ) * ((N : ℤ) - 1) / 2 = (q : ℤ) := by
    have h2qZ : (2 : ℤ) * (q : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp at h2q; simp [h2q]
      · have h0 : ((2 * q : ℕ) : ℤ) = ((N * (N - 1) : ℕ) : ℤ) := congrArg Nat.cast h2q
        push_cast [hN] at h0
        exact h0
    omega
  have hqR : (q : ℝ) = (N : ℝ) * (N - 1) / 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp at h2q; simp [h2q]
    · have h0 : ((2 * q : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := congrArg Nat.cast h2q
      push_cast [hN] at h0
      linarith only [h0]
  rw [hqZ, ← hqR]
  exact inIV_z (q : ℤ)

lemma cubic_step_sound (hM121 : M121) (hM122 : M122) (hM407 : M407)
    {N k n : ℕ} {Q : List (ℤ × IV)} {Y : Points N} {X : Points N}
    (hX : UnitPoints X) (hQ : InIV (refMIV Q n) (shiftSum Y n))
    (hk : 0 < k) (hn : 4 ≤ n)
    {A : Finset (Fin N × Fin N)} (hAc : A.card = k) (hAlt : ∀ e ∈ A, e.1 < e.2)
    {tauIV aIV bIV DIV : IV} {tau a b D : ℝ}
    (htau : InIV tauIV tau) (haIV : InIV aIV a) (hbIV : InIV bIV b) (hDIV : InIV DIV D)
    (htau_ge : -1 ≤ tau) (ha_ge : -1 ≤ a) (hab : a < b) (hb_tau : b ≤ tau)
    (hw2 : 0 < (ivMul (ivSub bIV aIV) (ivSub bIV aIV)).l)
    (hsum : (k : ℝ) * tau ≤ ∑ e ∈ A, dGram X e.1 e.2)
    (hD : D ≤ shiftSum X 3 - ((N : ℝ) * (N - 1) / 2 - 7 * N / 2 + (N : ℝ) ^ 2 / 2))
    (hchk : checkCubicStep N k Q tauIV aIV bIV DIV n = true) :
    shiftSum Y n < shiftSum X n := by
  unfold checkCubicStep at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hgam⟩, hlt⟩
  let fa := (1 + a) ^ n
  let fb := (1 + b) ^ n
  let da := (n : ℝ) * (1 + a) ^ (n - 1)
  let db := (n : ℝ) * (1 + b) ^ (n - 1)
  let w := b - a
  let d2 := (fb - fa - da * w) / w ^ 2
  let d3 := (db - da - 2 * (d2 * w)) / w ^ 2
  let c0 := fa - da * a + d2 * a ^ 2 - d3 * (a ^ 2 * b)
  let c1 := da - 2 * (d2 * a) + d3 * (a ^ 2 + 2 * (a * b))
  let c2 := d2 - d3 * (2 * a + b)
  have hpolyIV := hermiteIV_sound hn haIV hbIV hw2
  have hc0 : InIV ((hermiteIV n aIV bIV).getD 0 (ivC 0)) c0 := by
    simpa using list_forall2_getD (ivC 0) (0 : ℝ) (inIV_c 0 0 (by ring)) hpolyIV 0
  have hc1 : InIV ((hermiteIV n aIV bIV).getD 1 (ivC 0)) c1 := by
    simpa using list_forall2_getD (ivC 0) (0 : ℝ) (inIV_c 0 0 (by ring)) hpolyIV 1
  have hc2 : InIV ((hermiteIV n aIV bIV).getD 2 (ivC 0)) c2 := by
    simpa using list_forall2_getD (ivC 0) (0 : ℝ) (inIV_c 0 0 (by ring)) hpolyIV 2
  have hc3 : InIV ((hermiteIV n aIV bIV).getD 3 (ivC 0)) d3 := by
    simpa using list_forall2_getD (ivC 0) (0 : ℝ) (inIV_c 0 0 (by ring)) hpolyIV 3
  have hc1_nn : 0 ≤ c1 := nonneg_of_mul_nonneg_right (le_trans (by exact_mod_cast hp1.le) hc1.1) S_posR
  have hc2_nn : 0 ≤ c2 := nonneg_of_mul_nonneg_right (le_trans (by exact_mod_cast hp2.le) hc2.1) S_posR
  have hc3_nn : 0 ≤ d3 := nonneg_of_mul_nonneg_right (le_trans (by exact_mod_cast hp3.le) hc3.1) S_posR
  let gammaR := min (min (c1 / 3) (c2 / 3)) d3
  have hgamIV : InIV (ivMin (ivMin (ivDivPos ((hermiteIV n aIV bIV).getD 1 (ivC 0)) (ivZ 3))
      (ivDivPos ((hermiteIV n aIV bIV).getD 2 (ivC 0)) (ivZ 3))) ((hermiteIV n aIV bIV).getD 3 (ivC 0))) gammaR := by
    have hs3 : (0 : ℤ) < (ivZ 3).l := by unfold ivZ ivC S_val; decide
    have hd1 : InIV (ivDivPos ((hermiteIV n aIV bIV).getD 1 (ivC 0)) (ivZ 3)) (c1 / 3) := by
      simpa using inIV_divPos hc1 (inIV_z 3) hs3
    have hd2 : InIV (ivDivPos ((hermiteIV n aIV bIV).getD 2 (ivC 0)) (ivZ 3)) (c2 / 3) := by
      simpa using inIV_divPos hc2 (inIV_z 3) hs3
    exact inIV_min (inIV_min hd1 hd2) hc3
  have hgam_nn : 0 ≤ gammaR := nonneg_of_mul_nonneg_right (le_trans (by exact_mod_cast hgam.le) hgamIV.1) S_posR
  have hb0R := inIV_pairs_nat N
  have hbase1 := inIV_rat (-(N : ℤ)) 2 (by decide)
  have hbase2 := inIV_rat ((N : ℤ) * N - 3 * N) 6 (by decide)
  have hb1R : InIV (ivRat (-(N : ℤ)) 2) (-(N : ℝ) / 2) := by
    convert hbase1 using 1; push_cast; ring
  have hb2R : InIV (ivRat ((N : ℤ) * N - 3 * N) 6) (((N : ℝ) ^ 2 - 3 * N) / 6) := by
    convert hbase2 using 1; push_cast; ring
  let bsumR := c0 * ((N : ℝ) * (N - 1) / 2) + c1 * (-(N : ℝ) / 2) + c2 * (((N : ℝ) ^ 2 - 3 * N) / 6) + d3 * (-(N : ℝ) / 2)
  have hbsumIV : InIV (sumIV [ivMul ((hermiteIV n aIV bIV).getD 0 (ivC 0)) (ivZ (N * (N - 1) / 2)),
      ivMul ((hermiteIV n aIV bIV).getD 1 (ivC 0)) (ivRat (-(N : ℤ)) 2),
      ivMul ((hermiteIV n aIV bIV).getD 2 (ivC 0)) (ivRat ((N : ℤ) * N - 3 * N) 6),
      ivMul ((hermiteIV n aIV bIV).getD 3 (ivC 0)) (ivRat (-(N : ℤ)) 2)]) bsumR := by
    have heq : bsumR = ([c0 * ((N : ℝ) * (N - 1) / 2), c1 * (-(N : ℝ) / 2),
        c2 * (((N : ℝ) ^ 2 - 3 * N) / 6), d3 * (-(N : ℝ) / 2)]).sum := by simp [bsumR]; ring
    rw [heq]
    refine inIV_sumIV ?_
    refine List.Forall₂.cons (inIV_mul hc0 hb0R) (List.Forall₂.cons (inIV_mul hc1 hb1R)
      (List.Forall₂.cons (inIV_mul hc2 hb2R) (List.Forall₂.cons (inIV_mul hc3 hb1R) List.Forall₂.nil)))
  have hp_tau : InIV (evPolyIV (hermiteIV n aIV bIV) tauIV) (c0 + c1 * tau + c2 * tau ^ 2 + d3 * tau ^ 3) := by
    rw [← evalPolyR_four c0 c1 c2 d3 tau]
    exact inIV_evPoly hpolyIV htau
  let remTauR := (1 + tau) ^ n - (c0 + c1 * tau + c2 * tau ^ 2 + d3 * tau ^ 3)
  have hremIV : InIV (ivSub (ivPow (ivAdd (ivZ 1) tauIV) n) (evPolyIV (hermiteIV n aIV bIV) tauIV)) remTauR :=
    inIV_sub (inIV_pow (inIV_add (inIV_z 1) htau) n) hp_tau
  let lbR := bsumR + (gammaR * D + (k : ℝ) * remTauR)
  have hlbIV := inIV_add hbsumIV (inIV_add (inIV_mul hgamIV hDIV) (inIV_mul (inIV_z k) hremIV))
  have hltR := (Int.cast_lt (R := ℝ)).mpr hlt
  have hY_lt_lb : shiftSum Y n < lbR := by
    have hmul : (S_val : ℝ) * shiftSum Y n < (S_val : ℝ) * lbR := lt_of_le_of_lt hQ.2 (lt_of_lt_of_le hltR hlbIV.1)
    exact lt_of_mul_lt_mul_left hmul S_posR.le
  have hR_props := remPower_one_cube_props hM407 hn ha_ge hab
  let R := remPower n 1 a b
  let rem := fun t : ℝ => R (max t b)
  have hrem_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ rem t := fun t ht =>
    hR_props.1 (max t b) (le_trans ht (le_max_left _ _))
  have hp_eq : ∀ t : ℝ, cubicAt (fun x => (1 * (1 + x)) ^ n) a b t = c0 + c1 * t + c2 * t ^ 2 + d3 * t ^ 3 :=
    cubicAt_coeff_form hn
  have hR_def : ∀ t : ℝ, R t = (1 + t) ^ n - (c0 + c1 * t + c2 * t ^ 2 + d3 * t ^ 3) := by
    intro t; dsimp [R, remPower]; rw [← hp_eq t]; simp [mul_one]
  have hpair_le : ∀ t : ℝ, -1 ≤ t →
      c0 + c1 * t + c2 * t ^ 2 + d3 * t ^ 3 + rem t ≤ (1 + t) ^ n := by
    intro t ht
    have hrem_le : rem t ≤ R t := by
      dsimp [rem]
      rcases le_total t b with htb | hbt
      · rw [max_eq_right htb]
        have hRb : R b = 0 := by
          dsimp [R, remPower, cubicAt]
          field_simp [(sub_ne_zero.mpr hab.ne')]
          ring
        rw [hRb]; exact hR_props.1 t ht
      · rw [max_eq_left hbt]
    linarith [hR_def t, hrem_le]
  have hX_split :
      (c0 * ((N : ℝ) * (N - 1) / 2) + c1 * moment X 1 + c2 * moment X 2 + d3 * moment X 3) +
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), rem ⟪X i, X j⟫ ≤ shiftSum X n := by
    rw [← shiftSum_poly_sum X c0 c1 c2 d3]
    simp only [shiftSum, Energy, dot]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => hpair_le ⟪X i, X j⟫ (unit_dot_mem hX i j).1
  have hpoly_part := poly_base_bound hM121 hM122 hX (c0 := c0) hc1_nn hc2_nn hc3_nn
    (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (min_le_left _ _) (min_le_right _ _))
    (min_le_right _ _) hgam_nn
  have hD_part : gammaR * D ≤ gammaR * (shiftSum X 3 - ((N : ℝ) * (N - 1) / 2 - 7 * N / 2 + (N : ℝ) ^ 2 / 2)) :=
    mul_le_mul_of_nonneg_left hD hgam_nn
  have hrem_part := jensen_rem_subset hX hk hAc hAlt hsum hrem_nn hR_props.2.1 hR_props.2.2
  have hrem_tau_eq : rem tau = remTauR := by
    dsimp [rem]; rw [max_eq_left hb_tau, hR_def tau]
  rw [hrem_tau_eq] at hrem_part
  dsimp only [lbR, bsumR, gammaR] at hY_lt_lb hD_part
  linarith only [hY_lt_lb, hX_split, hpoly_part, hD_part, hrem_part]

lemma quad_step_sound (hM121 : M121) (hM122 : M122)
    {N k n : ℕ} {Q : List (ℤ × IV)} {Y : Points N} {X : Points N}
    (hX : UnitPoints X) (hQ : InIV (refMIV Q n) (shiftSum Y n))
    (hk : 0 < k) (hn : 3 ≤ n)
    {A : Finset (Fin N × Fin N)} (hAc : A.card = k) (hAlt : ∀ e ∈ A, e.1 < e.2)
    {tauIV bIV : IV} {tau b : ℝ}
    (htau : InIV tauIV tau) (hbIV : InIV bIV b)
    (hb_ge : -1 ≤ b) (hb_tau : b ≤ tau)
    (hsum : (k : ℝ) * tau ≤ ∑ e ∈ A, dGram X e.1 e.2)
    (hchk : checkQuadStep N k Q tauIV bIV n = true) :
    shiftSum Y n < shiftSum X n := by
  unfold checkQuadStep at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hp1, hp2⟩, hlt⟩
  let ob := (1 + b) ^ (n - 2)
  let B := ((n : ℝ) - 1) * ob
  let C := ob * (1 + (2 - (n : ℝ)) * b)
  have hpolyIV := quadIV_sound hn hbIV
  have hc0 : InIV ((quadIV n bIV).getD 0 (ivC 0)) C := by
    simpa using list_forall2_getD (ivC 0) (0 : ℝ) (inIV_c 0 0 (by ring)) hpolyIV 0
  have hc1 : InIV ((quadIV n bIV).getD 1 (ivC 0)) (B + C) := by
    simpa using list_forall2_getD (ivC 0) (0 : ℝ) (inIV_c 0 0 (by ring)) hpolyIV 1
  have hc2 : InIV ((quadIV n bIV).getD 2 (ivC 0)) B := by
    simpa using list_forall2_getD (ivC 0) (0 : ℝ) (inIV_c 0 0 (by ring)) hpolyIV 2
  have hBC_nn : 0 ≤ B + C := nonneg_of_mul_nonneg_right (le_trans (by exact_mod_cast hp1.le) hc1.1) S_posR
  have hB_nn : 0 ≤ B := nonneg_of_mul_nonneg_right (le_trans (by exact_mod_cast hp2.le) hc2.1) S_posR
  have hb0R := inIV_pairs_nat N
  have hbase1 := inIV_rat (-(N : ℤ)) 2 (by decide)
  have hbase2 := inIV_rat ((N : ℤ) * N - 3 * N) 6 (by decide)
  have hb1R : InIV (ivRat (-(N : ℤ)) 2) (-(N : ℝ) / 2) := by
    convert hbase1 using 1; push_cast; ring
  have hb2R : InIV (ivRat ((N : ℤ) * N - 3 * N) 6) (((N : ℝ) ^ 2 - 3 * N) / 6) := by
    convert hbase2 using 1; push_cast; ring
  let bsumR := C * ((N : ℝ) * (N - 1) / 2) + (B + C) * (-(N : ℝ) / 2) + B * (((N : ℝ) ^ 2 - 3 * N) / 6)
  have hbsumIV : InIV (sumIV [ivMul ((quadIV n bIV).getD 0 (ivC 0)) (ivZ (N * (N - 1) / 2)),
      ivMul ((quadIV n bIV).getD 1 (ivC 0)) (ivRat (-(N : ℤ)) 2),
      ivMul ((quadIV n bIV).getD 2 (ivC 0)) (ivRat ((N : ℤ) * N - 3 * N) 6)]) bsumR := by
    have heq : bsumR = ([C * ((N : ℝ) * (N - 1) / 2), (B + C) * (-(N : ℝ) / 2),
        B * (((N : ℝ) ^ 2 - 3 * N) / 6)]).sum := by simp [bsumR]; ring
    rw [heq]
    refine inIV_sumIV ?_
    refine List.Forall₂.cons (inIV_mul hc0 hb0R) (List.Forall₂.cons (inIV_mul hc1 hb1R)
      (List.Forall₂.cons (inIV_mul hc2 hb2R) List.Forall₂.nil))
  have hp_tau : InIV (evPolyIV (quadIV n bIV) tauIV) (C + (B + C) * tau + B * tau ^ 2) := by
    rw [← evalPolyR_three C (B + C) B tau]
    exact inIV_evPoly hpolyIV htau
  let remTauR := (1 + tau) ^ n - (C + (B + C) * tau + B * tau ^ 2)
  have hremIV : InIV (ivSub (ivPow (ivAdd (ivZ 1) tauIV) n) (evPolyIV (quadIV n bIV) tauIV)) remTauR :=
    inIV_sub (inIV_pow (inIV_add (inIV_z 1) htau) n) hp_tau
  let lbR := bsumR + (k : ℝ) * remTauR
  have hlbIV := inIV_add hbsumIV (inIV_mul (inIV_z k) hremIV)
  have hltR := (Int.cast_lt (R := ℝ)).mpr hlt
  have hY_lt_lb : shiftSum Y n < lbR := by
    have hmul : (S_val : ℝ) * shiftSum Y n < (S_val : ℝ) * lbR := lt_of_le_of_lt hQ.2 (lt_of_lt_of_le hltR hlbIV.1)
    exact lt_of_mul_lt_mul_left hmul S_posR.le
  let rem := fun t : ℝ => remQuad n b (max t b)
  have hrem_nn : ∀ t : ℝ, -1 ≤ t → 0 ≤ rem t := fun t ht =>
    remQuad_nonneg hn hb_ge (le_trans ht (le_max_left _ _))
  have hrem_def : ∀ t : ℝ, remQuad n b t = (1 + t) ^ n - (C + (B + C) * t + B * t ^ 2) := by
    intro t; dsimp [remQuad, B, C, ob]; ring
  have hpair_le : ∀ t : ℝ, -1 ≤ t →
      C + (B + C) * t + B * t ^ 2 + rem t ≤ (1 + t) ^ n := by
    intro t ht
    have hrem_le : rem t ≤ remQuad n b t := by
      dsimp [rem]
      rcases le_total t b with htb | hbt
      · rw [max_eq_right htb]
        have hrb : remQuad n b b = 0 := by
          have hp1 : (1 + b) ^ n = (1 + b) ^ (n - 2) * (1 + b) ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hrem_def b, hp1]
          dsimp [C, B, ob]
          ring
        rw [hrb]; exact remQuad_nonneg hn hb_ge ht
      · rw [max_eq_left hbt]
    linarith [hrem_def t, hrem_le]
  have hX_split :
      (C * ((N : ℝ) * (N - 1) / 2) + (B + C) * moment X 1 + B * moment X 2 + 0 * moment X 3) +
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), rem ⟪X i, X j⟫ ≤ shiftSum X n := by
    rw [← shiftSum_poly_sum X C (B + C) B 0]
    simp only [shiftSum, Energy, dot]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => by simpa [zero_mul] using hpair_le ⟪X i, X j⟫ (unit_dot_mem hX i j).1
  have hpoly_part := poly_base_bound hM121 hM122 hX (c0 := C) hBC_nn hB_nn le_rfl
    (div_nonneg hBC_nn (by norm_num)) (div_nonneg hB_nn (by norm_num)) le_rfl le_rfl
  simp only [zero_mul, add_zero] at hpoly_part
  have hrem_part := jensen_rem_subset hX hk hAc hAlt hsum hrem_nn (remQuad_max_mono hn hb_ge) (remQuad_max_convex hn hb_ge)
  have hrem_tau_eq : rem tau = remTauR := by
    dsimp [rem]; rw [max_eq_left hb_tau, hrem_def tau]
  rw [hrem_tau_eq] at hrem_part
  dsimp only [lbR, bsumR] at hY_lt_lb
  linarith only [hY_lt_lb, hX_split, hpoly_part, hrem_part]

lemma tail_wins_of_subset {N k tail : ℕ} {X Y : Points N}
    (hX : UnitPoints X) (hk : 0 < k) (htail : 1 ≤ tail)
    {A : Finset (Fin N × Fin N)} (hAc : A.card = k) (hAlt : ∀ e ∈ A, e.1 < e.2)
    {tauIV : IV} {tau : ℝ} (htauIV : InIV tauIV tau) (htau0 : 0 < tau)
    (hQ : InIV (refMIV (if N == 7 then Q7_iv else Q8_iv) tail) (shiftSum Y tail))
    (hNodes : ∀ m, tail ≤ m → shiftSum Y m ≤ (1 + tau) ^ (m - tail) * shiftSum Y tail)
    (htailOk : (refMIV (if N == 7 then Q7_iv else Q8_iv) tail).h < (ivMul (ivZ k) (ivPow (ivAdd (ivZ 1) tauIV) tail)).l)
    (hsum : (k : ℝ) * tau ≤ ∑ e ∈ A, dGram X e.1 e.2) :
    shiftSum Y tail < shiftSum X tail ∧ ∀ m, tail ≤ m → shiftSum Y m ≤ shiftSum X m := by
  have hrhsIV := inIV_mul (inIV_z k) (inIV_pow (inIV_add (inIV_z 1) htauIV) tail)
  have hltR : ((refMIV (if N == 7 then Q7_iv else Q8_iv) tail).h : ℝ) <
      ((ivMul (ivZ k) (ivPow (ivAdd (ivZ 1) tauIV) tail)).l : ℝ) := by exact_mod_cast htailOk
  have hstrict_k : shiftSum Y tail < (k : ℝ) * (1 + tau) ^ tail := by
    have hmul : (S_val : ℝ) * shiftSum Y tail < (S_val : ℝ) * ((k : ℝ) * (1 + tau) ^ tail) :=
      lt_of_le_of_lt hQ.2 (lt_of_lt_of_le hltR hrhsIV.1)
    exact lt_of_mul_lt_mul_left hmul S_posR.le
  have htail_lt : shiftSum Y tail < shiftSum X tail :=
    lt_of_lt_of_le hstrict_k (jensen_edge_subset hX hk htail hAc hAlt (by linarith) hsum)
  refine ⟨htail_lt, fun m hm => ?_⟩
  have h1 := hNodes m hm
  have h2 : (1 + tau) ^ (m - tail) * shiftSum Y tail ≤ (1 + tau) ^ (m - tail) * ((k : ℝ) * (1 + tau) ^ tail) :=
    mul_le_mul_of_nonneg_left hstrict_k.le (pow_nonneg (by linarith) _)
  have h3 : (1 + tau) ^ (m - tail) * ((k : ℝ) * (1 + tau) ^ tail) = (k : ℝ) * (1 + tau) ^ m := by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hm]
  have hm_ge1 : 1 ≤ m := le_trans htail hm
  exact le_trans h1 (le_trans h2 (h3 ▸ jensen_edge_subset hX hk hm_ge1 hAc hAlt (by linarith) hsum))

lemma winsPowers_of_case_clean (hM121 : M121) (hM122 : M122) (hM407 : M407) (hM408 : M408)
    {N : ℕ} (sp : CaseSpec) (hsp : sp ∈ caseList) (hN : sp.N = N) (hN78 : N = 7 ∨ N = 8)
    {X Y : Points N} (hX : UnitPoints X)
    (hYeq : ∀ m, InIV (refMIV (if N == 7 then Q7_iv else Q8_iv) m) (shiftSum Y m))
    (hYd2 : IsDesign2 Y) (hYu : UnitPoints Y)
    (hY3_8 : N = 8 → shiftSum Y 3 = (8 : ℝ) * (8 - 1) / 2 - 7 * 8 / 2 + 8 ^ 2 / 2)
    (hNodes : ∀ tauR : ℝ, InIV (ivRat sp.tauNum sp.tauDen) tauR →
      (if N == 7 then Q7_iv else Q8_iv).all (fun (_, t) => 0 ≤ (ivAdd (ivZ 1) t).l && t.h < (ivRat sp.tauNum sp.tauDen).l) = true →
      ∀ m, sp.tail ≤ m → shiftSum Y m ≤ (1 + tauR) ^ (m - sp.tail) * shiftSum Y sp.tail)
    {A : Finset (Fin N × Fin N)} (hAc : A.card = sp.k) (hAlt : ∀ e ∈ A, e.1 < e.2)
    (hsum : (sp.k : ℝ) * ((sp.tauNum : ℝ) / sp.tauDen) ≤ ∑ e ∈ A, dGram X e.1 e.2)
    (hcap_hyp : sp.isCubic = true →
      if sp.capR == 0 then True
      else inCap X sp.capR ((sp.capHNum : ℝ) / sp.capHDen)) :
    winsPowers X Y := by
  subst hN
  have hchk := inIV_caseList_mem hsp
  unfold checkOneCase at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, hkpos⟩, htauDen⟩, hpDen⟩, hcapHDen⟩, hrest⟩
  let Q := if sp.N == 7 then Q7_iv else Q8_iv
  let tauIV := ivRat sp.tauNum sp.tauDen
  let cIV := ivRat sp.cNum sp.pDen
  let aIV := ivRat sp.aNum sp.pDen
  let bIV := ivRat sp.bNum sp.pDen
  let tau : ℝ := (sp.tauNum : ℝ) / sp.tauDen
  let c : ℝ := (sp.cNum : ℝ) / sp.pDen
  let a : ℝ := (sp.aNum : ℝ) / sp.pDen
  let b : ℝ := (sp.bNum : ℝ) / sp.pDen
  have htauIV : InIV tauIV tau := inIV_rat sp.tauNum sp.tauDen (by exact_mod_cast htauDen)
  have hcIV : InIV cIV c := inIV_rat sp.cNum sp.pDen (by exact_mod_cast hpDen)
  have haIV : InIV aIV a := inIV_rat sp.aNum sp.pDen (by exact_mod_cast hpDen)
  have hbIV : InIV bIV b := inIV_rat sp.bNum sp.pDen (by exact_mod_cast hpDen)
  have hc012 : ∀ m ∈ [0, 1, 2], shiftSum Y m ≤ shiftSum X m := by
    have hm_d2 := design2_moments hM121 hM122 hYu hYd2
    have hm1 := moment1_ge hM122 hX
    have hm2 := moment2_eq hM122 hX
    have hfe := frameError_nonneg X
    have hXex := shiftSum_expand sp.N X
    have hYex := shiftSum_expand sp.N Y
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [hYex.1, hXex.1]
    rcases List.mem_cons.mp hm with rfl | hm
    · linarith [hm_d2.2.2.1, hXex.2.1, hm1]
    · have : m = 2 := List.mem_singleton.mp hm; subst this
      linarith [hm_d2.2.2.2, hXex.2.2.1, hm1, hm2, hfe]
  have hpDenR : (0 : ℝ) < sp.pDen := by exact_mod_cast hpDen
  by_cases hcub : sp.isCubic = true
  · rw [hcub] at hrest
    try dsimp only at hrest
    simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq] at hrest
    rcases hrest with ⟨⟨⟨⟨⟨⟨⟨htau0, _⟩, hbtau⟩, hqOk⟩, htailOk⟩,
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hw2⟩, hdenom⟩, ha_lo⟩, hab_int⟩, hc_lo⟩, hch⟩, hh0⟩, hh1⟩, htail4⟩⟩, hm3Ok⟩, hsteps⟩
    have htau_pos : 0 < tau := by
      have : 0 < (S_val : ℝ) * tau := lt_of_lt_of_le (by exact_mod_cast htau0) htauIV.1
      exact pos_of_mul_pos_right this S_posR.le
    have hb_lt_tau : b < tau := by
      have : (S_val : ℝ) * b < (S_val : ℝ) * tau := lt_of_le_of_lt hbIV.2 (lt_of_lt_of_le (by exact_mod_cast hbtau) htauIV.1)
      exact lt_of_mul_lt_mul_left this S_posR.le
    have hab : a < b := div_lt_div_of_pos_right (by exact_mod_cast hab_int) hpDenR
    have ha_ge : -1 ≤ a := by
      have ha_R : -(sp.pDen : ℝ) ≤ sp.aNum := by exact_mod_cast ha_lo
      rw [le_div_iff₀ hpDenR]; linarith only [ha_R]
    have hc_ge : -1 ≤ c := by
      have hc_R : -(sp.pDen : ℝ) ≤ sp.cNum := by exact_mod_cast hc_lo
      rw [le_div_iff₀ hpDenR]; linarith only [hc_R]
    have hNodes' : ∀ m, sp.tail ≤ m → shiftSum Y m ≤ (1 + tau) ^ (m - sp.tail) * shiftSum Y sp.tail :=
      hNodes tau htauIV hqOk
    have htail := tail_wins_of_subset hX hkpos (by omega) hAc hAlt htauIV htau_pos (hYeq sp.tail) hNodes' htailOk hsum
    let r : ℕ := if sp.capR == 0 then 2 else sp.capR
    let hIV := if sp.capR == 0 then ivSqrt (ivDivPos (ivAdd (ivZ 1) tauIV) (ivZ 2)) else ivRat sp.capHNum sp.capHDen
    let h : ℝ := if sp.capR == 0 then Real.sqrt ((1 + tau) / 2) else (sp.capHNum : ℝ) / sp.capHDen
    have hcap_get : inCap X r h := by
      by_cases hcr : (sp.capR == 0) = true
      · simp only [hcr, ite_true, r, h]
        exact inCap2_of_edge_ge hX hkpos (by linarith) hAc hAlt hsum
      · have hcf : (sp.capR == 0) = false := Bool.eq_false_iff.mpr hcr
        simp only [hcf, Bool.false_eq_true, ite_false, r, h]
        have hhc := hcap_hyp hcub
        simp only [hcf, Bool.false_eq_true, ite_false] at hhc
        exact hhc
    have hhIV : InIV hIV h := by
      by_cases hcr : (sp.capR == 0) = true
      · simp only [hcr, ite_true, hIV, h]
        have hs2 : (0 : ℤ) < (ivZ 2).l := by unfold ivZ ivC S_val; decide
        have hpos : 0 ≤ (1 + tau) / 2 := by linarith
        have hd := inIV_divPos (inIV_add (inIV_z 1) htauIV) (inIV_z 2) hs2
        simpa [hpos] using inIV_sqrt (by convert hd using 1; push_cast; ring) hpos
      · have hcf : (sp.capR == 0) = false := Bool.eq_false_iff.mpr hcr
        simp only [hcf, Bool.false_eq_true, ite_false, hIV, h]
        exact inIV_rat sp.capHNum sp.capHDen (by exact_mod_cast hcapHDen)
    have hc_le_h : c ≤ h := by
      have : (S_val : ℝ) * c ≤ (S_val : ℝ) * h := le_trans hcIV.2 (le_trans (by exact_mod_cast hch) hhIV.1)
      exact le_of_mul_le_mul_left this S_posR
    have hh_le1 : h ≤ 1 := by
      have : (S_val : ℝ) * h ≤ (S_val : ℝ) * 1 := le_trans hhIV.2 (by simp; exact_mod_cast hh1)
      exact le_of_mul_le_mul_left this S_posR
    let al : ℝ := 2 * c - 1
    let be : ℝ := 2 * c - c ^ 2
    let C : ℝ := (r : ℝ) * (h + 1) * (h - c) ^ 2 + (sp.N : ℝ) / 3 * al - sp.N * c ^ 2
    let Cp : ℝ := max C 0
    let denomR : ℝ := 4 / 5 + 4 / 9 * al ^ 2 + 5 / 9 * (3 / 5 - be) ^ 2
    let D : ℝ := Cp ^ 2 / denomR
    have hDIV : InIV (defectIV sp.N r hIV cIV) D := by
      have halIV : InIV (ivSub (ivMul (ivZ 2) cIV) (ivZ 1)) al := by
        convert inIV_sub (inIV_mul (inIV_z 2) hcIV) (inIV_z 1) using 1
        dsimp [al]; simp only [Int.cast_ofNat, Int.cast_one]; try ring
      have hbeIV : InIV (ivSub (ivMul (ivZ 2) cIV) (ivMul cIV cIV)) be := by
        convert inIV_sub (inIV_mul (inIV_z 2) hcIV) (inIV_mul hcIV hcIV) using 1
        dsimp [be]; simp only [Int.cast_ofNat, Int.cast_one]; try ring
      have hdenIV : InIV (defectDenomIV cIV) denomR := by
        have ht1 := inIV_mul (inIV_rat 4 9 (by decide)) (inIV_mul halIV halIV)
        have ht2 := inIV_mul (inIV_rat 5 9 (by decide)) (inIV_pow (inIV_sub (inIV_rat 3 5 (by decide)) hbeIV) 2)
        have hall := inIV_add (inIV_rat 4 5 (by decide)) (inIV_add ht1 ht2)
        unfold defectDenomIV
        convert hall using 1
        dsimp [denomR, al, be]; simp only [Int.cast_ofNat, Int.cast_one]; try ring
      have hhmc := inIV_sub hhIV hcIV
      have hC_IV := inIV_sub (inIV_add (inIV_mul (inIV_mul (inIV_z r) (inIV_add hhIV (inIV_z 1))) (inIV_mul hhmc hhmc))
          (inIV_mul (inIV_rat sp.N 3 (by decide)) halIV)) (inIV_mul (inIV_z sp.N) (inIV_mul hcIV hcIV))
      have hC_IV' : InIV
          (ivSub (ivAdd (ivMul (ivMul (ivZ r) (ivAdd hIV (ivZ 1))) (ivMul (ivSub hIV cIV) (ivSub hIV cIV)))
            (ivMul (ivRat sp.N 3) (ivSub (ivMul (ivZ 2) cIV) (ivZ 1)))) (ivMul (ivZ sp.N) (ivMul cIV cIV))) C := by
        convert hC_IV using 1
        dsimp [C, al]; simp only [Int.cast_ofNat, Int.cast_one, Int.cast_natCast]; try ring
      have hCp_IV := inIV_max0 hC_IV'
      dsimp only [defectIV]
      convert inIV_divPos (inIV_mul hCp_IV hCp_IV) hdenIV hdenom using 1
      dsimp [D]; ring
    have hM408_D : D ≤ shiftSum X 3 - ((sp.N : ℝ) * (sp.N - 1) / 2 - 7 * sp.N / 2 + (sp.N : ℝ) ^ 2 / 2) := by
      have hm := hM408 sp.N X r h c hX hcap_get hc_ge hc_le_h hh_le1
      have hdenom_eq : 4 / 5 + 4 * al ^ 2 / 9 + 5 * (3 / 5 - be) ^ 2 / 9 = denomR := by
        dsimp [denomR, al, be]; ring
      have hC_eq : (r : ℝ) * (1 + h) * (h - c) ^ 2 + sp.N * al / 3 - sp.N * c ^ 2 = C := by
        dsimp [C, al]; ring
      dsimp only [al, be] at hdenom_eq hC_eq hm
      rw [hC_eq, hdenom_eq] at hm
      change D ≤ shiftSum X 3 - _ at *
      linarith only [hm]
    have h3 : shiftSum Y 3 ≤ shiftSum X 3 := by
      rcases hN78 with hN7 | hN8
      · have hne8 : (sp.N == 8) = false := beq_false_of_ne (by omega)
        simp only [hne8, Bool.false_or, decide_eq_true_eq] at hm3Ok
        have hL3IV : InIV (ivAdd (ivRat (sp.N * (sp.N - 1) - 7 * sp.N + sp.N * sp.N) 2) (defectIV sp.N r hIV cIV))
            ((sp.N : ℝ) * (sp.N - 1) / 2 - 7 * sp.N / 2 + (sp.N : ℝ) ^ 2 / 2 + D) := by
          have hr1 : InIV (ivRat (sp.N * (sp.N - 1) - 7 * sp.N + sp.N * sp.N) 2)
              ((sp.N : ℝ) * (sp.N - 1) / 2 - 7 * sp.N / 2 + (sp.N : ℝ) ^ 2 / 2) := by
            convert inIV_rat (sp.N * (sp.N - 1) - 7 * sp.N + sp.N * sp.N) 2 (by decide) using 1
            rw [hN7]; norm_num
          exact inIV_add hr1 hDIV
        have hlt3R := (Int.cast_lt (R := ℝ)).mpr hm3Ok
        have hmul : (S_val : ℝ) * shiftSum Y 3 < (S_val : ℝ) * ((sp.N : ℝ) * (sp.N - 1) / 2 - 7 * sp.N / 2 + (sp.N : ℝ) ^ 2 / 2 + D) :=
          lt_of_le_of_lt (hYeq 3).2 (lt_of_lt_of_le hlt3R hL3IV.1)
        have hlt := lt_of_mul_lt_mul_left hmul S_posR.le
        linarith only [hlt, hM408_D]
      · rw [hY3_8 hN8]
        have h3g := shiftSum3_ge_base hM121 hM122 hX
        simpa [hN8] using h3g
    have hsteps_all : ∀ m, 4 ≤ m → m < sp.tail → shiftSum Y m < shiftSum X m := by
      intro m hm4 hmt
      rw [List.all_eq_true] at hsteps
      have hmem : m ∈ (List.range sp.tail).drop 4 := by
        have hlt : m - 4 < ((List.range sp.tail).drop 4).length := by simp; omega
        have hget : ((List.range sp.tail).drop 4)[m - 4]'hlt = m := by simp [List.getElem_drop]; omega
        rw [← hget]
        exact List.getElem_mem hlt
      exact cubic_step_sound hM121 hM122 hM407 hX (hYeq m) hkpos hm4 hAc hAlt htauIV haIV hbIV hDIV
        (by linarith) ha_ge hab hb_lt_tau.le hw2 hsum hM408_D (hsteps m hmem)
    refine ⟨fun m => ?_, sp.tail, by omega, htail.1⟩
    rcases lt_or_ge m 4 with hm4 | hm4
    · interval_cases m
      · exact hc012 0 (by simp)
      · exact hc012 1 (by simp)
      · exact hc012 2 (by simp)
      · exact h3
    · rcases lt_or_ge m sp.tail with hmt | hmt
      · exact (hsteps_all m hm4 hmt).le
      · exact htail.2 m hmt
  · have hcf : sp.isCubic = false := Bool.eq_false_iff.mpr hcub
    rw [hcf] at hrest
    try dsimp only at hrest
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hrest
    rcases hrest with ⟨⟨⟨⟨⟨⟨htau0, _⟩, hbtau⟩, hqOk⟩, htailOk⟩, ⟨hb_lo, htail3⟩⟩, hsteps⟩
    have htau_pos : 0 < tau := by
      have : 0 < (S_val : ℝ) * tau := lt_of_lt_of_le (by exact_mod_cast htau0) htauIV.1
      exact pos_of_mul_pos_right this S_posR.le
    have hb_lt_tau : b < tau := by
      have : (S_val : ℝ) * b < (S_val : ℝ) * tau := lt_of_le_of_lt hbIV.2 (lt_of_lt_of_le (by exact_mod_cast hbtau) htauIV.1)
      exact lt_of_mul_lt_mul_left this S_posR.le
    have hb_ge : -1 ≤ b := by
      have hb_R : -(sp.pDen : ℝ) ≤ sp.bNum := by exact_mod_cast hb_lo
      rw [le_div_iff₀ hpDenR]; linarith only [hb_R]
    have hNodes' : ∀ m, sp.tail ≤ m → shiftSum Y m ≤ (1 + tau) ^ (m - sp.tail) * shiftSum Y sp.tail :=
      hNodes tau htauIV hqOk
    have htail := tail_wins_of_subset hX hkpos (by omega) hAc hAlt htauIV htau_pos (hYeq sp.tail) hNodes' htailOk hsum
    have hsteps_all : ∀ m, 3 ≤ m → m < sp.tail → shiftSum Y m < shiftSum X m := by
      intro m hm3 hmt
      rw [List.all_eq_true] at hsteps
      have hmem : m ∈ (List.range sp.tail).drop 3 := by
        have hlt : m - 3 < ((List.range sp.tail).drop 3).length := by simp; omega
        have hget : ((List.range sp.tail).drop 3)[m - 3]'hlt = m := by simp [List.getElem_drop]; omega
        rw [← hget]
        exact List.getElem_mem hlt
      exact quad_step_sound hM121 hM122 hX (hYeq m) hkpos hm3 hAc hAlt htauIV hbIV hb_ge hb_lt_tau.le hsum (hsteps m hmem)
    refine ⟨fun m => ?_, sp.tail, by omega, htail.1⟩
    rcases lt_or_ge m 3 with hm3 | hm3
    · interval_cases m
      · exact hc012 0 (by simp)
      · exact hc012 1 (by simp)
      · exact hc012 2 (by simp)
    · rcases lt_or_ge m sp.tail with hmt | hmt
      · exact (hsteps_all m hm3 hmt).le
      · exact htail.2 m hmt

lemma verifiedM409 (hM405 : M405) (hM407 : M407) (hM408 : M408) (hM121 : M121) (hM122 : M122) : M409 := by
  have hM405' := hM405
  rcases hM405 with ⟨hd7, hc8, hd3, _, _⟩
  have hQ7_eq : ∀ m, InIV (refMIV (if (7 : ℕ) == 7 then Q7_iv else Q8_iv) m) (shiftSum ring7 m) := fun m => by
    simpa using inIV_Q7_shiftSum hM405' m
  have hQ8_eq : ∀ m, InIV (refMIV (if (8 : ℕ) == 7 then Q7_iv else Q8_iv) m) (shiftSum qEight m) := fun m => by
    simpa using inIV_Q8_shiftSum hM405' m
  have h3_8 := design3_qEight_three hM121 hM122 hM405'
  refine ⟨fun X hX hprof => ?_, fun X hX hprof => ?_⟩
  · unfold profileOK at hprof
    simp only [ite_true] at hprof
    rw [not_and_or] at hprof
    have solveEdge : ∀ (idx : ℕ) (hidx : idx < caseList.length) (k1 : ℕ) (tauN tauD : ℤ),
        caseList[idx].N = 7 → caseList[idx].k = k1 → caseList[idx].tauNum = tauN → caseList[idx].tauDen = tauD →
        caseList[idx].isCubic = true → caseList[idx].capR = 0 →
        ∀ A : Finset (Fin 7 × Fin 7), A.card = k1 → (∀ e ∈ A, e.1 < e.2) →
        (k1 : ℝ) * ((tauN : ℝ) / tauD) ≤ ∑ e ∈ A, dGram X e.1 e.2 →
        winsPowers X ring7 := by
      intro idx hidx k1 tauN tauD hN hk htN htD _ hcap A hAc hAlt hsum
      have hsp := List.getElem_mem hidx
      exact winsPowers_of_case_clean hM121 hM122 hM407 hM408 caseList[idx] hsp hN (Or.inl rfl) hX
        hQ7_eq hd7.2 hd7.1 (fun h => by omega)
        (fun tauR htau hq m hm => by simpa using Q7_nodes_le_tau htau (by simpa using hq) m _ hm hM405')
        (by simpa [hk] using hAc) hAlt (by simpa [hk, htN, htD] using hsum)
        (fun _ => by simp [hcap])
    have solveEdgeQ : ∀ (idx : ℕ) (hidx : idx < caseList.length) (k1 : ℕ) (tauN tauD : ℤ),
        caseList[idx].N = 7 → caseList[idx].k = k1 → caseList[idx].tauNum = tauN → caseList[idx].tauDen = tauD →
        caseList[idx].isCubic = false →
        ∀ A : Finset (Fin 7 × Fin 7), A.card = k1 → (∀ e ∈ A, e.1 < e.2) →
        (k1 : ℝ) * ((tauN : ℝ) / tauD) ≤ ∑ e ∈ A, dGram X e.1 e.2 →
        winsPowers X ring7 := by
      intro idx hidx k1 tauN tauD hN hk htN htD hnq A hAc hAlt hsum
      have hsp := List.getElem_mem hidx
      exact winsPowers_of_case_clean hM121 hM122 hM407 hM408 caseList[idx] hsp hN (Or.inl rfl) hX
        hQ7_eq hd7.2 hd7.1 (fun h => by omega)
        (fun tauR htau hq m hm => by simpa using Q7_nodes_le_tau htau (by simpa using hq) m _ hm hM405')
        (by simpa [hk] using hAc) hAlt (by simpa [hk, htN, htD] using hsum)
        (fun hcub => by simp [hnq] at hcub)
    have solveCap : ∀ (idx : ℕ) (hidx : idx < caseList.length) (r1 : ℕ) (hN_val hD_val : ℤ),
        caseList[idx].N = 7 → caseList[idx].capR = r1 → 2 ≤ r1 →
        caseList[idx].capHNum = hN_val → caseList[idx].capHDen = hD_val →
        caseList[idx].k = r1 * (r1 - 1) / 2 →
        caseList[idx].tauNum * hD_val ^ 2 * (r1 - 1) = (r1 * hN_val ^ 2 - hD_val ^ 2) * caseList[idx].tauDen →
        0 < caseList[idx].tauDen → 0 < hD_val → 0 ≤ (hN_val : ℝ) / hD_val →
        inCap X r1 ((hN_val : ℝ) / hD_val) →
        winsPowers X ring7 := by
      intro idx hidx r1 hNv hDv hN hcr hr2 hhN hhD hkrel htaurel htdpos hhdpos hhnn hcap
      have hsp := List.getElem_mem hidx
      obtain ⟨A, hAc, hAlt, hsum⟩ := inCap_edge_subset_nn hX hr2 hhnn hcap
      have htdR : (0 : ℝ) < caseList[idx].tauDen := by exact_mod_cast htdpos
      have hhdR : (0 : ℝ) < hDv := by exact_mod_cast hhdpos
      have hr1R : (0 : ℝ) < (r1 : ℝ) - 1 := by exact_mod_cast (by omega : (0 : ℤ) < (r1 : ℤ) - 1)
      have htau_eq : ((r1 : ℝ) * ((hNv : ℝ) / hDv) ^ 2 - 1) / (r1 - 1) =
          (caseList[idx].tauNum : ℝ) / caseList[idx].tauDen := by
        have hrelR : (caseList[idx].tauNum : ℝ) * hDv ^ 2 * ((r1 : ℝ) - 1) =
            ((r1 : ℝ) * (hNv : ℝ) ^ 2 - hDv ^ 2) * caseList[idx].tauDen := by
          have : (r1 : ℤ) - 1 = ((r1 - 1 : ℕ) : ℤ) := by omega
          exact_mod_cast htaurel
        field_simp [htdR.ne', hhdR.ne', hr1R.ne']
        linarith
      rw [htau_eq] at hsum
      exact winsPowers_of_case_clean hM121 hM122 hM407 hM408 caseList[idx] hsp hN (Or.inl rfl) hX
        hQ7_eq hd7.2 hd7.1 (fun h => by omega)
        (fun tauR htau hq m hm => by simpa using Q7_nodes_le_tau htau (by simpa using hq) m _ hm hM405')
        (by simpa [hkrel] using hAc) hAlt (by simpa [hkrel] using hsum)
        (fun _ => by simp [hcr, hhN, hhD, show (r1 == 0) = false from beq_false_of_ne (by omega), hcap])
    rcases hprof with hmeans | hcaps
    · simp only [not_forall] at hmeans
      rcases hmeans with ⟨i, hi⟩
      fin_cases i <;> dsimp only at hi
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 0 (by decide) 1 127 200 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 1 (by decide) 2 57 100 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdgeQ 11 (by decide) 3 11 20 (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdgeQ 12 (by decide) 4 19 40 (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdgeQ 13 (by decide) 5 21 50 (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdgeQ 14 (by decide) 6 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdgeQ 15 (by decide) 7 17 50 (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdgeQ 16 (by decide) 8 61 200 (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdgeQ 17 (by decide) 9 7 25 (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdgeQ 18 (by decide) 10 7 25 (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · rcases meanBelow_mono X (by decide) (by decide : 10 ≤ 11) hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdgeQ 18 (by decide) 10 7 25 (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · rcases meanBelow_mono X (by decide) (by decide : 10 ≤ 12) hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdgeQ 18 (by decide) 10 7 25 (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
    · simp only [not_forall, not_not] at hcaps
      rcases hcaps with ⟨i, hi⟩
      fin_cases i <;> dsimp only at hi
      · exact solveCap 19 (by decide) 3 153 200 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by convert hi using 1; norm_num)
      · exact solveCap 20 (by decide) 4 17 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by convert hi using 1; norm_num)
      · exact solveCap 21 (by decide) 5 13 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by convert hi using 1; norm_num)
      · exact solveCap 22 (by decide) 6 63 100 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by convert hi using 1; norm_num)
      · exact solveCap 22 (by decide) 6 63 100 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (inCap_mono (by decide : 6 ≤ 7) (by convert hi using 1; norm_num))
  · unfold profileOK at hprof
    simp only [show (8 : ℕ) ≠ 7 by decide, ite_false] at hprof
    rw [not_and_or] at hprof
    have solveEdge : ∀ (idx : ℕ) (hidx : idx < caseList.length) (k1 : ℕ) (tauN tauD : ℤ),
        caseList[idx].N = 8 → caseList[idx].k = k1 → caseList[idx].tauNum = tauN → caseList[idx].tauDen = tauD →
        caseList[idx].isCubic = true → caseList[idx].capR = 0 →
        ∀ A : Finset (Fin 8 × Fin 8), A.card = k1 → (∀ e ∈ A, e.1 < e.2) →
        (k1 : ℝ) * ((tauN : ℝ) / tauD) ≤ ∑ e ∈ A, dGram X e.1 e.2 →
        winsPowers X qEight := by
      intro idx hidx k1 tauN tauD hN hk htN htD _ hcap A hAc hAlt hsum
      have hsp := List.getElem_mem hidx
      exact winsPowers_of_case_clean hM121 hM122 hM407 hM408 caseList[idx] hsp hN (Or.inr rfl) hX
        hQ8_eq hd3.1 hc8.2 (fun _ => h3_8)
        (fun tauR htau hq m hm => by simpa using Q8_nodes_le_tau htau (by simpa using hq) m _ hm hM405')
        (by simpa [hk] using hAc) hAlt (by simpa [hk, htN, htD] using hsum)
        (fun _ => by simp [hcap])
    have solveCap : ∀ (idx : ℕ) (hidx : idx < caseList.length) (r1 : ℕ) (hN_val hD_val : ℤ),
        caseList[idx].N = 8 → caseList[idx].capR = r1 → 2 ≤ r1 →
        caseList[idx].capHNum = hN_val → caseList[idx].capHDen = hD_val →
        caseList[idx].k = r1 * (r1 - 1) / 2 →
        caseList[idx].tauNum * hD_val ^ 2 * (r1 - 1) = (r1 * hN_val ^ 2 - hD_val ^ 2) * caseList[idx].tauDen →
        0 < caseList[idx].tauDen → 0 < hD_val → 0 ≤ (hN_val : ℝ) / hD_val →
        inCap X r1 ((hN_val : ℝ) / hD_val) →
        winsPowers X qEight := by
      intro idx hidx r1 hNv hDv hN hcr hr2 hhN hhD hkrel htaurel htdpos hhdpos hhnn hcap
      have hsp := List.getElem_mem hidx
      obtain ⟨A, hAc, hAlt, hsum⟩ := inCap_edge_subset_nn hX hr2 hhnn hcap
      have htdR : (0 : ℝ) < caseList[idx].tauDen := by exact_mod_cast htdpos
      have hhdR : (0 : ℝ) < hDv := by exact_mod_cast hhdpos
      have hr1R : (0 : ℝ) < (r1 : ℝ) - 1 := by exact_mod_cast (by omega : (0 : ℤ) < (r1 : ℤ) - 1)
      have htau_eq : ((r1 : ℝ) * ((hNv : ℝ) / hDv) ^ 2 - 1) / (r1 - 1) =
          (caseList[idx].tauNum : ℝ) / caseList[idx].tauDen := by
        have hrelR : (caseList[idx].tauNum : ℝ) * hDv ^ 2 * ((r1 : ℝ) - 1) =
            ((r1 : ℝ) * (hNv : ℝ) ^ 2 - hDv ^ 2) * caseList[idx].tauDen := by
          have : (r1 : ℤ) - 1 = ((r1 - 1 : ℕ) : ℤ) := by omega
          exact_mod_cast htaurel
        field_simp [htdR.ne', hhdR.ne', hr1R.ne']
        linarith
      rw [htau_eq] at hsum
      exact winsPowers_of_case_clean hM121 hM122 hM407 hM408 caseList[idx] hsp hN (Or.inr rfl) hX
        hQ8_eq hd3.1 hc8.2 (fun _ => h3_8)
        (fun tauR htau hq m hm => by simpa using Q8_nodes_le_tau htau (by simpa using hq) m _ hm hM405')
        (by simpa [hkrel] using hAc) hAlt (by simpa [hkrel] using hsum)
        (fun _ => by simp [hcr, hhN, hhD, show (r1 == 0) = false from beq_false_of_ne (by omega), hcap])
    rcases hprof with hmeans | hcaps
    · simp only [not_forall] at hmeans
      rcases hmeans with ⟨i, hi⟩
      fin_cases i <;> dsimp only at hi
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 2 (by decide) 1 121 200 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 3 (by decide) 2 21 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 4 (by decide) 3 12 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 5 (by decide) 4 89 200 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 6 (by decide) 5 83 200 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 7 (by decide) 6 79 200 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · rcases meanBelow_mono X (by decide) (by decide : 6 ≤ 7) hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 7 (by decide) 6 79 200 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 8 (by decide) 8 9 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · rcases meanBelow_mono X (by decide) (by decide : 8 ≤ 9) hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 8 (by decide) 8 9 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 9 (by decide) 10 17 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · rcases meanBelow_mono X (by decide) (by decide : 10 ≤ 11) hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 9 (by decide) 10 17 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
      · unfold meanBelow at hi; push Not at hi; rcases hi with ⟨A, hAc, hAlt, hsum⟩
        exact solveEdge 10 (by decide) 12 17 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A hAc hAlt (by norm_num at hsum ⊢; linarith)
    · simp only [not_forall, not_not] at hcaps
      rcases hcaps with ⟨i, hi⟩
      fin_cases i <;> dsimp only at hi
      · exact solveCap 23 (by decide) 3 79 100 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by convert hi using 1; norm_num)
      · exact solveCap 24 (by decide) 4 18 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by convert hi using 1; norm_num)
      · exact solveCap 25 (by decide) 5 137 200 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by convert hi using 1; norm_num)
      · exact solveCap 26 (by decide) 6 67 100 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by convert hi using 1; norm_num)
      · exact solveCap 27 (by decide) 7 131 200 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by convert hi using 1; norm_num)

end Sphere.Work.M409
