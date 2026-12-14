import SphereWork.M448.Trees

namespace Sphere.Proofs

open scoped BigOperators
open Sphere.Tasks Sphere.Work.M448

namespace M448Proof

private lemma forall_fin6 {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma mat6_0 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 0 = a := rfl
private lemma mat6_1 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 1 = b := rfl
private lemma mat6_2 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 2 = c := rfl
private lemma mat6_3 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 3 = d := rfl
private lemma mat6_4 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 4 = e := rfl
private lemma mat6_5 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 5 = f := rfl

private lemma S_pos : 0 < S_nat := by unfold S_nat; decide
private lemma S_posR : (0 : ℝ) < (S_nat : ℝ) := by unfold S_nat; norm_num

private lemma ndn_mul_le (a b : ℕ) : ((a / b * b : ℕ) : ℝ) ≤ (a : ℝ) := by
  exact_mod_cast Nat.div_mul_le_self a b

private lemma le_nup_mul (a b : ℕ) (hb : 0 < b) : (a : ℝ) ≤ (((a + b - 1) / b * b : ℕ) : ℝ) := by
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at hdiv
  have h : a ≤ (a + b - 1) / b * b := by omega
  exact_mod_cast h

private lemma nat_sub_cast_le {a b : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : (a : ℝ) - b ≤ x) :
    ((a - b : ℕ) : ℝ) ≤ x := by
  by_cases hba : b ≤ a
  · rw [Nat.cast_sub hba]; exact h
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hba), Nat.cast_zero]; exact hx

private lemma nmul_le {a b : ℕ} {x y : ℝ} (hx : (a : ℝ) ≤ S_nat * x) (hy : (b : ℝ) ≤ S_nat * y) :
    (nmul a b : ℝ) ≤ S_nat * (x * y) := by
  have hx0 : 0 ≤ (S_nat : ℝ) * x := le_trans (Nat.cast_nonneg a) hx
  have hmul : (a : ℝ) * b ≤ (S_nat * x) * (S_nat * y) := mul_le_mul hx hy (Nat.cast_nonneg b) hx0
  have hdiv := ndn_mul_le (a * b) S_nat
  push_cast at hdiv
  have hrw : (S_nat : ℝ) * x * (S_nat * y) = (S_nat * (x * y)) * S_nat := by ring
  rw [hrw] at hmul
  exact le_of_mul_le_mul_right (le_trans hdiv hmul) S_posR

private lemma le_nmulhi {a b : ℕ} {x y : ℝ} (ha0 : 0 ≤ x) (hx : S_nat * x ≤ (a : ℝ)) (hy : S_nat * y ≤ (b : ℝ)) :
    S_nat * (x * y) ≤ (nmulhi a b : ℝ) := by
  by_cases hy0 : 0 ≤ y
  · have h2 : 0 ≤ (S_nat : ℝ) * y := mul_nonneg S_posR.le hy0
    have hmul : (S_nat * x) * (S_nat * y) ≤ (a : ℝ) * b := mul_le_mul hx hy h2 (Nat.cast_nonneg a)
    have hdiv := le_nup_mul (a * b) S_nat S_pos
    have heq_nat : (a * b + S_nat - 1) / S_nat = nmulhi a b := by
      rw [nmulhi]; congr 1; have h := S_pos; omega
    rw [heq_nat] at hdiv
    push_cast at hdiv
    have hrw : (S_nat : ℝ) * x * (S_nat * y) = (S_nat * (x * y)) * S_nat := by ring
    rw [hrw] at hmul
    exact le_of_mul_le_mul_right (le_trans hmul hdiv) S_posR
  · have hy' : y ≤ 0 := le_of_not_ge hy0
    have hxy : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0 hy'
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos S_posR.le hxy) (Nat.cast_nonneg _)

private lemma rootLo_le_sqrt {A : ℕ} {w : ℝ} (hw : 0 ≤ w) (hA : (A : ℝ) ≤ S_nat * w) :
    (rootLo A : ℝ) ≤ S_nat * Real.sqrt w := by
  have hsq1 : (rootLo A : ℝ) ^ 2 ≤ (A : ℝ) * S_nat := by
    unfold rootLo; exact_mod_cast (by simpa [sq] using Nat.sqrt_le' (A * S_nat))
  have hsq2 : (rootLo A : ℝ) ^ 2 ≤ ((S_nat : ℝ) * Real.sqrt w) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hw]
    nlinarith [S_posR]
  exact (abs_le_of_sq_le_sq' hsq2 (by positivity)).2

private lemma le_rootHi_sqrt {A : ℕ} {w : ℝ} (hw : 0 ≤ w) (hA : S_nat * w ≤ (A : ℝ)) :
    S_nat * Real.sqrt w ≤ (rootHi A : ℝ) := by
  have hnat : A * S_nat ≤ rootHi A * rootHi A := by
    dsimp only [rootHi]
    split_ifs with h
    · have hlt := Nat.lt_succ_sqrt' (A * S_nat)
      rw [Nat.succ_eq_add_one, sq] at hlt
      exact le_of_lt hlt
    · exact Nat.le_of_not_lt h
  have hsq1 : (A : ℝ) * S_nat ≤ (rootHi A : ℝ) ^ 2 := by exact_mod_cast (by simpa [sq] using hnat)
  have hsq2 : ((S_nat : ℝ) * Real.sqrt w) ^ 2 ≤ (rootHi A : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hw]
    nlinarith [S_posR]
  exact (abs_le_of_sq_le_sq' hsq2 (Nat.cast_nonneg _)).2

private lemma sum6_fin (f : Fin 6 → ℝ) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_six]

private def weights : Fin 6 → ℝ := ![3, 3, 3, 3, 6, 3]

private lemma sumW_eq (v : V6N) :
    (v.sumW : ℝ) = ∑ i : Fin 6, weights i * (v.get i : ℝ) := by
  rw [sum6_fin]
  simp only [weights, V6N.get, V6N.sumW, mat6_0, mat6_1, mat6_2, mat6_3, mat6_4, mat6_5]
  push_cast; ring

private lemma V6N_mul_le {a b : V6N} {VR : Fin 6 → ℝ} {n : ℕ}
    (ha : ∀ i : Fin 6, (a.get i : ℝ) ≤ S_nat * VR i ^ n)
    (hb : ∀ i : Fin 6, (b.get i : ℝ) ≤ S_nat * VR i) :
    ∀ i : Fin 6, ((a.mul b).get i : ℝ) ≤ S_nat * VR i ^ (n + 1) := by
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [pow_succ]
  · rw [show ((a.mul b).get 0 : ℝ) = (nmul a.v0 b.v0 : ℝ) from rfl]; exact @nmul_le a.v0 b.v0 (VR 0 ^ n) (VR 0) (ha 0) (hb 0)
  · rw [show ((a.mul b).get 1 : ℝ) = (nmul a.v1 b.v1 : ℝ) from rfl]; exact @nmul_le a.v1 b.v1 (VR 1 ^ n) (VR 1) (ha 1) (hb 1)
  · rw [show ((a.mul b).get 2 : ℝ) = (nmul a.v2 b.v2 : ℝ) from rfl]; exact @nmul_le a.v2 b.v2 (VR 2 ^ n) (VR 2) (ha 2) (hb 2)
  · rw [show ((a.mul b).get 3 : ℝ) = (nmul a.v3 b.v3 : ℝ) from rfl]; exact @nmul_le a.v3 b.v3 (VR 3 ^ n) (VR 3) (ha 3) (hb 3)
  · rw [show ((a.mul b).get 4 : ℝ) = (nmul a.v4 b.v4 : ℝ) from rfl]; exact @nmul_le a.v4 b.v4 (VR 4 ^ n) (VR 4) (ha 4) (hb 4)
  · rw [show ((a.mul b).get 5 : ℝ) = (nmul a.v5 b.v5 : ℝ) from rfl]; exact @nmul_le a.v5 b.v5 (VR 5 ^ n) (VR 5) (ha 5) (hb 5)

private lemma V6N_mulHi_le {a b : V6N} {VR : Fin 6 → ℝ} {n : ℕ}
    (hVR : ∀ i : Fin 6, 0 ≤ VR i)
    (ha : ∀ i : Fin 6, S_nat * VR i ^ n ≤ (a.get i : ℝ))
    (hr : ∀ i : Fin 6, S_nat * VR i ≤ (b.get i : ℝ)) :
    ∀ i : Fin 6, S_nat * VR i ^ (n + 1) ≤ ((a.mulHi b).get i : ℝ) := by
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · rw [pow_succ]; have h := @le_nmulhi a.v0 b.v0 (VR 0 ^ n) (VR 0) (pow_nonneg (hVR 0) n) (ha 0) (hr 0); rw [nmulhi] at h; rw [V6N.get, V6N.mulHi]; exact h
  · rw [pow_succ]; have h := @le_nmulhi a.v1 b.v1 (VR 1 ^ n) (VR 1) (pow_nonneg (hVR 1) n) (ha 1) (hr 1); rw [nmulhi] at h; rw [V6N.get, V6N.mulHi]; exact h
  · rw [pow_succ]; have h := @le_nmulhi a.v2 b.v2 (VR 2 ^ n) (VR 2) (pow_nonneg (hVR 2) n) (ha 2) (hr 2); rw [nmulhi] at h; rw [V6N.get, V6N.mulHi]; exact h
  · rw [pow_succ]; have h := @le_nmulhi a.v3 b.v3 (VR 3 ^ n) (VR 3) (pow_nonneg (hVR 3) n) (ha 3) (hr 3); rw [nmulhi] at h; rw [V6N.get, V6N.mulHi]; exact h
  · rw [pow_succ]; have h := @le_nmulhi a.v4 b.v4 (VR 4 ^ n) (VR 4) (pow_nonneg (hVR 4) n) (ha 4) (hr 4); rw [nmulhi] at h; rw [V6N.get, V6N.mulHi]; exact h
  · rw [pow_succ]; have h := @le_nmulhi a.v5 b.v5 (VR 5 ^ n) (VR 5) (pow_nonneg (hVR 5) n) (ha 5) (hr 5); rw [nmulhi] at h; rw [V6N.get, V6N.mulHi]; exact h

private noncomputable def RE (a b : ℝ) (k : ℕ) : ℝ :=
  ringEnergy (fun t => (1 + t) ^ k) a b

private lemma RE_symm (a b : ℝ) (k : ℕ) : RE a b k = RE b a k := by
  unfold RE ringEnergy
  rw [show Real.sqrt (1 - b ^ 2) * Real.sqrt (1 - a ^ 2) =
    Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) by ring]
  ring

private noncomputable def VR (same : Bool) (x y : ℝ) : Fin 6 → ℝ :=
  let w := Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)
  let sg : ℝ := if same then 1 else -1
  ![if same then 1 - x else 1 + x, 1 - y, (1 + 3 * x ^ 2) / 2, (1 + 3 * y ^ 2) / 2,
    1 + sg * (x * y) + w / 2, 1 + sg * (x * y) - w]

private lemma VR_nonneg {same : Bool} {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    ∀ i : Fin 6, 0 ≤ VR same x y i := by
  have hw0 : 0 ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by positivity
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1y : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hw2 : (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 = (1 - x ^ 2) * (1 - y ^ 2) := by
    rw [mul_pow, Real.sq_sqrt h1x, Real.sq_sqrt h1y]
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [VR, mat6_0]; cases same <;> simp <;> linarith [hx.1, hx.2]
  · simp only [VR, mat6_1]; linarith [hy.1, hy.2]
  · simp only [VR, mat6_2]; positivity
  · simp only [VR, mat6_3]; positivity
  · simp only [VR, mat6_4]; cases same <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  · simp only [VR, mat6_5]; cases same <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
    · have h1m : 0 ≤ 1 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2]
      have hsq : (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 ≤ (1 - x * y) ^ 2 := by
        nlinarith [hw2, sq_nonneg (x - y)]
      linarith [(abs_le_of_sq_le_sq' hsq h1m).2]
    · have h1p : 0 ≤ 1 + x * y := by nlinarith [hx.1, hy.1]
      have hsq : (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 ≤ (1 + x * y) ^ 2 := by
        nlinarith [hw2, sq_nonneg (x + y)]
      linarith [(abs_le_of_sq_le_sq' hsq h1p).2]

private lemma RE_eq_VR (same : Bool) (x y : ℝ) (k : ℕ) :
    RE (if same then -x else x) (-y) k = ∑ i : Fin 6, weights i * VR same x y i ^ k := by
  rw [sum6_fin]
  simp only [weights, VR, mat6_0, mat6_1, mat6_2, mat6_3, mat6_4, mat6_5]
  cases same <;> simp only [RE, ringEnergy, Bool.false_eq_true, ↓reduceIte, neg_sq, mul_neg, neg_mul]
  · ring
  · ring

private lemma RE_same_lb {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (k : ℕ) :
    RE (-x) (-y) k ≤ RE x y k := by
  have hx1 : (1 + -x) ^ k ≤ (1 + x) ^ k := by
    rw [← sub_eq_add_neg]; exact pow_le_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1]) k
  have hy1 : (1 + -y) ^ k ≤ (1 + y) ^ k := by
    rw [← sub_eq_add_neg]; exact pow_le_pow_left₀ (by linarith [hy.2]) (by linarith [hy.1]) k
  simp only [RE, ringEnergy, neg_sq, neg_mul, mul_neg, neg_neg]
  nlinarith

private noncomputable def ring7x : ℝ := (-1 + Real.sqrt 7) / 6
private noncomputable def ring7y : ℝ := (-1 - Real.sqrt 7) / 6

private lemma ring7_mem_Icc : ring7x ∈ Set.Icc (-1 : ℝ) 1 ∧ ring7y ∈ Set.Icc (-1 : ℝ) 1 := by
  have h2 : (2 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 : Real.sqrt 7 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  dsimp only [Set.mem_Icc, ring7x, ring7y]
  constructor <;> constructor <;> linarith

private lemma ring7_k0 (a b : ℝ) : RE ring7x ring7y 0 = RE a b 0 := by
  simp only [RE, ringEnergy, pow_zero]

private lemma ring7_k1 (a b : ℝ) : RE ring7x ring7y 1 ≤ RE a b 1 := by
  have h1 : ∀ u v : ℝ, RE u v 1 = 35 / 2 + (3 * u + 3 * v + 1) ^ 2 / 2 := fun u v => by
    simp only [RE, ringEnergy, pow_one]; ring
  have h0 : 3 * ring7x + 3 * ring7y + 1 = 0 := by unfold ring7x ring7y; ring
  rw [h1 ring7x ring7y, h1 a b, h0]
  nlinarith [sq_nonneg (3 * a + 3 * b + 1)]

private lemma ring7_k2 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : RE ring7x ring7y 2 ≤ RE a b 2 := by
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hid : ∀ u v : ℝ, 0 ≤ 1 - u ^ 2 → 0 ≤ 1 - v ^ 2 →
      RE u v 2 = 56 / 3 + (3 * u + 3 * v + 1) ^ 2 + (9 * u ^ 2 + 9 * v ^ 2 - 4) ^ 2 / 12 := by
    intro u v hu hv
    simp only [RE, ringEnergy]
    have hw : (Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2)) ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    nlinarith [hw]
  have ha1 : 0 ≤ 1 - a ^ 2 := by have := abs_le.mp ha; nlinarith [this.1, this.2]
  have hb1 : 0 ≤ 1 - b ^ 2 := by have := abs_le.mp hb; nlinarith [this.1, this.2]
  have hr7x : 0 ≤ 1 - ring7x ^ 2 := by
    have h := ring7_mem_Icc.1; nlinarith [h.1, h.2]
  have hr7y : 0 ≤ 1 - ring7y ^ 2 := by
    have h := ring7_mem_Icc.2; nlinarith [h.1, h.2]
  have hz1 : 3 * ring7x + 3 * ring7y + 1 = 0 := by unfold ring7x ring7y; ring
  have hz2 : 9 * ring7x ^ 2 + 9 * ring7y ^ 2 - 4 = 0 := by
    unfold ring7x ring7y; nlinarith [hsq7]
  rw [hid ring7x ring7y hr7x hr7y, hid a b ha1 hb1, hz1, hz2]
  nlinarith [sq_nonneg (3 * a + 3 * b + 1), sq_nonneg (9 * a ^ 2 + 9 * b ^ 2 - 4)]

private noncomputable def refR : Fin 6 → ℝ :=
  ![1 + ring7x, 1 + ring7y, (1 + 3 * ring7x ^ 2) / 2, (1 + 3 * ring7y ^ 2) / 2,
    5 / 6 + Real.sqrt 21 / 12, 5 / 6 - Real.sqrt 21 / 6]

private lemma ring7_eq_refR (k : ℕ) : RE ring7x ring7y k = ∑ i : Fin 6, weights i * refR i ^ k := by
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hr7x : 0 ≤ 1 - ring7x ^ 2 := by have h := ring7_mem_Icc.1; nlinarith [h.1, h.2]
  have hprod : (1 - ring7x ^ 2) * (1 - ring7y ^ 2) = 21 / 36 := by
    unfold ring7x ring7y; nlinarith [hsq7]
  have hw : Real.sqrt (1 - ring7x ^ 2) * Real.sqrt (1 - ring7y ^ 2) = Real.sqrt 21 / 6 := by
    rw [← Real.sqrt_mul hr7x, hprod, Real.sqrt_div (by norm_num)]
    have h36 : Real.sqrt 36 = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h36]
  have hxy : ring7x * ring7y = -1 / 6 := by unfold ring7x ring7y; nlinarith [hsq7]
  rw [sum6_fin]
  simp only [RE, ringEnergy, weights, refR, mat6_0, mat6_1, mat6_2, mat6_3, mat6_4, mat6_5]
  rw [hw, hxy]
  ring

private lemma refR_bounds : (∀ i : Fin 6, 0 ≤ refR i ∧ (S_nat : ℝ) * refR i ≤ (refHi.get i : ℝ)) ∧
    (∀ i : Fin 6, refR i ≤ 1277 / 1000) := by
  rcases consts_p1 with ⟨hs7l_nat, hs7h_nat, hs21l_nat, hs21h_nat, _hxl_nat, hSs7l_nat, hxh_nat, hSs7h_nat⟩
  rcases consts_p2 with ⟨hyl_nat, hyh_nat, hv0_eq, hv1_eq, hylS_nat, hv2_nat, hv3_nat, hv4_nat, hv5_nat⟩
  rcases consts_p3 with ⟨hrc0, hrc1, hrc2, hrc3, hrc4, hrc5, hc1277_nat⟩
  have hs7l : (s7l : ℝ) ≤ S_nat * Real.sqrt 7 := by
    have h1nat : s7l * s7l ≤ S_nat * S_nat * 7 := by
      rw [show 7 * S_nat * S_nat = S_nat * S_nat * 7 by ring] at hs7l_nat
      exact hs7l_nat
    have h1 : (s7l : ℝ) ^ 2 ≤ ((S_nat : ℝ) * Real.sqrt 7) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact_mod_cast (by simpa [sq] using h1nat)
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  have hs7h : S_nat * Real.sqrt 7 ≤ (s7h : ℝ) := by
    have h1nat : S_nat * S_nat * 7 ≤ s7h * s7h := by
      rw [show 7 * S_nat * S_nat = S_nat * S_nat * 7 by ring] at hs7h_nat
      exact hs7h_nat
    have h1 : ((S_nat : ℝ) * Real.sqrt 7) ^ 2 ≤ (s7h : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact_mod_cast (by simpa [sq] using h1nat)
    exact (abs_le_of_sq_le_sq' h1 (Nat.cast_nonneg _)).2
  have hs21l : (s21l : ℝ) ≤ S_nat * Real.sqrt 21 := by
    have h1nat : s21l * s21l ≤ S_nat * S_nat * 21 := by
      rw [show 21 * S_nat * S_nat = S_nat * S_nat * 21 by ring] at hs21l_nat
      exact hs21l_nat
    have h1 : (s21l : ℝ) ^ 2 ≤ ((S_nat : ℝ) * Real.sqrt 21) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact_mod_cast (by simpa [sq] using h1nat)
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  have hs21h : S_nat * Real.sqrt 21 ≤ (s21h : ℝ) := by
    have h1nat : S_nat * S_nat * 21 ≤ s21h * s21h := by
      rw [show 21 * S_nat * S_nat = S_nat * S_nat * 21 by ring] at hs21h_nat
      exact hs21h_nat
    have h1 : ((S_nat : ℝ) * Real.sqrt 21) ^ 2 ≤ (s21h : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact_mod_cast (by simpa [sq] using h1nat)
    exact (abs_le_of_sq_le_sq' h1 (Nat.cast_nonneg _)).2
  have hx0 : 0 ≤ ring7x := by
    have : (S_nat : ℝ) ≤ s7l := by exact_mod_cast hSs7l_nat
    unfold ring7x; nlinarith [hs7l, S_posR]
  have hy0 : 0 ≤ -ring7y := by
    have h2 : (2 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold ring7y; linarith
  have hxh : S_nat * ring7x ≤ xh := by
    have h1R : (s7h : ℝ) - S_nat ≤ 6 * xh := by
      have hsub : ((s7h - S_nat : ℕ) : ℝ) ≤ ((6 * xh : ℕ) : ℝ) := by exact_mod_cast hxh_nat
      rw [Nat.cast_sub hSs7h_nat] at hsub
      push_cast at hsub; exact hsub
    unfold ring7x; linarith [hs7h]
  have hyl : (yl : ℝ) ≤ S_nat * (-ring7y) := by
    have h1 : (6 * yl : ℝ) ≤ s7l + S_nat := by exact_mod_cast hyl_nat
    unfold ring7y; linarith [hs7l]
  have hyh : S_nat * (-ring7y) ≤ yh := by
    have h1 : (s7h + S_nat : ℝ) ≤ 6 * yh := by exact_mod_cast hyh_nat
    unfold ring7y; linarith [hs7h]
  have h00 : (S_nat : ℝ) * refR 0 ≤ refHi.v0 := by
    simp only [refR, mat6_0]; rw [hv0_eq]; push_cast; linarith [hxh]
  have h01 : (S_nat : ℝ) * refR 1 ≤ refHi.v1 := by
    simp only [refR, mat6_1]; rw [hv1_eq, Nat.cast_sub hylS_nat]; linarith [hyl]
  have h02 : (S_nat : ℝ) * refR 2 ≤ refHi.v2 := by
    have hm : S_nat * (ring7x * ring7x) ≤ nmulhi xh xh := le_nmulhi hx0 hxh hxh
    have hi : (S_nat : ℝ) + 3 * nmulhi xh xh ≤ 2 * refHi.v2 := by exact_mod_cast hv2_nat
    simp only [refR, mat6_2]; linarith [show ring7x ^ 2 = ring7x * ring7x by ring]
  have h03 : (S_nat : ℝ) * refR 3 ≤ refHi.v3 := by
    have hm : S_nat * ((-ring7y) * (-ring7y)) ≤ nmulhi yh yh := le_nmulhi hy0 hyh hyh
    have hi : (S_nat : ℝ) + 3 * nmulhi yh yh ≤ 2 * refHi.v3 := by exact_mod_cast hv3_nat
    simp only [refR, mat6_3]; linarith [show ring7y ^ 2 = (-ring7y) * (-ring7y) by ring]
  have h04 : (S_nat : ℝ) * refR 4 ≤ refHi.v4 := by
    have hi : (5 * (S_nat : ℝ) + (((s21h + 1) / 2 : ℕ) : ℝ)) ≤ 6 * (refHi.v4 : ℝ) := by exact_mod_cast hv4_nat
    have hdiv : (s21h : ℝ) / 2 ≤ ((s21h + 1) / 2 : ℕ) := by
      have hnat2 : s21h ≤ 2 * ((s21h + 1) / 2) := by omega
      have hR2 : (s21h : ℝ) ≤ 2 * (((s21h + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat2
      linarith
    simp only [refR, mat6_4]; linarith [hs21h, hdiv]
  have h05 : (S_nat : ℝ) * refR 5 ≤ refHi.v5 := by
    have hi : (5 * S_nat : ℝ) ≤ 6 * refHi.v5 + s21l := by exact_mod_cast hv5_nat
    simp only [refR, mat6_5]; linarith [hs21l]
  have hall_le : ∀ i : Fin 6, (S_nat : ℝ) * refR i ≤ (refHi.get i : ℝ) :=
    forall_fin6 h00 h01 h02 h03 h04 h05
  have hall_nn : ∀ i : Fin 6, 0 ≤ refR i := by
    have h21 : Real.sqrt 21 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hm := ring7_mem_Icc
    refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [refR, mat6_0]; linarith [hm.1.1]
    · simp only [refR, mat6_1]; linarith [hm.2.1]
    · simp only [refR, mat6_2]; positivity
    · simp only [refR, mat6_3]; positivity
    · simp only [refR, mat6_4]; positivity
    · simp only [refR, mat6_5]; linarith [h21]
  have hc12 : (c1277_lo : ℝ) ≤ S_nat * (1277 / 1000) := by
    have hR : 1000 * (c1277_lo : ℝ) ≤ 1277 * S_nat := by exact_mod_cast hc1277_nat
    linarith
  have hall_c : ∀ i : Fin 6, (refHi.get i : ℝ) ≤ c1277_lo := by
    refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [V6N.get]
    · exact_mod_cast hrc0
    · exact_mod_cast hrc1
    · exact_mod_cast hrc2
    · exact_mod_cast hrc3
    · exact_mod_cast hrc4
    · exact_mod_cast hrc5
  refine ⟨fun i => ⟨hall_nn i, hall_le i⟩, fun i => ?_⟩
  have h1 : (S_nat : ℝ) * refR i ≤ S_nat * (1277 / 1000) := le_trans (hall_le i) (le_trans (hall_c i) hc12)
  exact le_of_mul_le_mul_left h1 S_posR

private lemma stepN_zero (r q : V6N) : stepN 0 r q = q := rfl
private lemma stepN_succ (k : ℕ) (r q : V6N) : stepN (k + 1) r q = stepN k r (q.mulHi r) := rfl

private lemma stepN_sound_gen_aux (r : V6N)
    (hr : ∀ i : Fin 6, (S_nat : ℝ) * refR i ≤ (r.get i : ℝ)) :
    ∀ (k m : ℕ) (q : V6N),
    (∀ i : Fin 6, (S_nat : ℝ) * refR i ^ m ≤ (q.get i : ℝ)) →
    ∀ i : Fin 6, (S_nat : ℝ) * refR i ^ (k + m) ≤ ((stepN k r q).get i : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro m q hq i
    rw [zero_add, stepN_zero]
    exact hq i
  | succ k ih =>
    intro m q hq i
    rw [show k + 1 + m = k + (m + 1) by omega, stepN_succ]
    exact ih (m + 1) (q.mulHi r) (V6N_mulHi_le (fun j => (refR_bounds.1 j).1) hq hr) i

private lemma stepN_sound_gen (k m : ℕ) (q : V6N)
    (hq : ∀ i : Fin 6, (S_nat : ℝ) * refR i ^ m ≤ (q.get i : ℝ)) :
    ∀ i : Fin 6, (S_nat : ℝ) * refR i ^ (k + m) ≤ ((stepN k refHi q).get i : ℝ) :=
  stepN_sound_gen_aux refHi (fun j => (refR_bounds.1 j).2) k m q hq

private lemma stepDnN_sound (k m : ℕ) (p : ℕ)
    (hp : (p : ℝ) ≤ (S_nat : ℝ) * (1277 / 1000 : ℝ) ^ m) :
    (stepDnN k c1277_lo p : ℝ) ≤ (S_nat : ℝ) * (1277 / 1000 : ℝ) ^ (k + m) := by
  have hc12 : (c1277_lo : ℝ) ≤ (S_nat : ℝ) * (1277 / 1000 : ℝ) := by
    have : (1000 : ℝ) * c1277_lo ≤ 1277 * S_nat := by
      exact_mod_cast consts_p3.2.2.2.2.2.2
    linarith
  induction k generalizing m p with
  | zero =>
    simpa [stepDnN] using hp
  | succ k ih =>
    rw [show k + 1 + m = k + (m + 1) by omega, stepDnN]
    refine ih (m + 1) (nmul p c1277_lo) ?_
    rw [pow_succ]
    exact nmul_le hp hc12

private lemma weights_nonneg : ∀ i : Fin 6, (0 : ℝ) ≤ weights i := by
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [weights, mat6_0]; norm_num
  · simp only [weights, mat6_1]; norm_num
  · simp only [weights, mat6_2]; norm_num
  · simp only [weights, mat6_3]; norm_num
  · simp only [weights, mat6_4]; norm_num
  · simp only [weights, mat6_5]; norm_num

private lemma weights_ge_three : ∀ i : Fin 6, (3 : ℝ) ≤ weights i := by
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [weights, mat6_0]; norm_num
  · simp only [weights, mat6_1]; norm_num
  · simp only [weights, mat6_2]; norm_num
  · simp only [weights, mat6_3]; norm_num
  · simp only [weights, mat6_4]; norm_num
  · simp only [weights, mat6_5]; norm_num

private lemma checkPowsAux_sound (N m : ℕ) (v p q : V6N) (uR : Fin 6 → ℝ)
    (_hu0 : ∀ i : Fin 6, 0 ≤ uR i)
    (hv : ∀ i : Fin 6, (v.get i : ℝ) ≤ (S_nat : ℝ) * uR i)
    (hp : ∀ i : Fin 6, (p.get i : ℝ) ≤ (S_nat : ℝ) * uR i ^ m)
    (hq : ∀ i : Fin 6, (S_nat : ℝ) * refR i ^ m ≤ (q.get i : ℝ))
    (hok : checkPowsAux v p (makeRefSeqAux N q) = true) :
    ∀ k : ℕ, m ≤ k → k < m + N →
      ∑ i : Fin 6, weights i * refR i ^ k < ∑ i : Fin 6, weights i * uR i ^ k := by
  induction N generalizing m p q with
  | zero =>
    intro k hk1 hk2
    omega
  | succ N ih =>
    simp only [makeRefSeqAux, checkPowsAux, Bool.and_eq_true, decide_eq_true_eq] at hok
    intro k hk1 hk2
    by_cases hkm : k = m
    · subst hkm
      have hltR : (q.sumW : ℝ) < (p.sumW : ℝ) := by exact_mod_cast hok.1
      rw [sumW_eq, sumW_eq] at hltR
      have hq_sum : (S_nat : ℝ) * ∑ i : Fin 6, weights i * refR i ^ k ≤
          ∑ i : Fin 6, weights i * (q.get i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hmul : weights i * ((S_nat : ℝ) * refR i ^ k) ≤ weights i * (q.get i : ℝ) :=
          mul_le_mul_of_nonneg_left (hq i) (weights_nonneg i)
        linarith
      have hp_sum : ∑ i : Fin 6, weights i * (p.get i : ℝ) ≤
          (S_nat : ℝ) * ∑ i : Fin 6, weights i * uR i ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hmul : weights i * (p.get i : ℝ) ≤ weights i * ((S_nat : ℝ) * uR i ^ k) :=
          mul_le_mul_of_nonneg_left (hp i) (weights_nonneg i)
        linarith
      have hmul_lt : (S_nat : ℝ) * ∑ i : Fin 6, weights i * refR i ^ k <
          (S_nat : ℝ) * ∑ i : Fin 6, weights i * uR i ^ k := lt_of_le_of_lt hq_sum (lt_of_lt_of_le hltR hp_sum)
      exact lt_of_mul_lt_mul_left hmul_lt S_posR.le
    · have hv' : ∀ i : Fin 6, ((p.mul v).get i : ℝ) ≤ (S_nat : ℝ) * uR i ^ (m + 1) := V6N_mul_le hp hv
      have hq' : ∀ i : Fin 6, (S_nat : ℝ) * refR i ^ (m + 1) ≤ ((q.mulHi refHi).get i : ℝ) :=
        V6N_mulHi_le (fun j => (refR_bounds.1 j).1) hq (fun j => (refR_bounds.1 j).2)
      exact ih (m + 1) (p.mul v) (q.mulHi refHi) hv' hq' hok.2 k (by omega) (by omega)

private lemma nat_div_two_cast_le (n : ℕ) : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
  have h : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have hR : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  linarith

private lemma lowerBox_sound (same : Bool) (al ah bl bh : ℕ) (x y : ℝ)
    (hbounds : al ≤ ah ∧ ah ≤ S_nat ∧ bl ≤ bh ∧ bh ≤ S_nat)
    (hx : (al : ℝ) ≤ S_nat * x ∧ S_nat * x ≤ ah)
    (hy : (bl : ℝ) ≤ S_nat * y ∧ S_nat * y ≤ bh) :
    ∀ i : Fin 6, ((lowerBox same al ah bl bh).get i : ℝ) ≤ S_nat * VR same x y i := by
  have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_right (le_trans (Nat.cast_nonneg al) hx.1) S_posR
  have hy0 : 0 ≤ y := nonneg_of_mul_nonneg_right (le_trans (Nat.cast_nonneg bl) hy.1) S_posR
  have hx1 : x ≤ 1 := by
    have : (S_nat : ℝ) * x ≤ S_nat * 1 := by
      have : (ah : ℝ) ≤ S_nat := by exact_mod_cast hbounds.2.1
      linarith [hx.2]
    exact le_of_mul_le_mul_left this S_posR
  have hy1 : y ≤ 1 := by
    have : (S_nat : ℝ) * y ≤ S_nat * 1 := by
      have : (bh : ℝ) ≤ S_nat := by exact_mod_cast hbounds.2.2.2
      linarith [hy.2]
    exact le_of_mul_le_mul_left this S_posR
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h1y : 0 ≤ 1 - y ^ 2 := by nlinarith
  have hw_eq : Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) = Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) :=
    Real.sqrt_mul h1x (1 - y ^ 2)
  have hrlo_bd : (rootLo (nmul (S_nat - nmulhi ah ah) (S_nat - nmulhi bh bh)) : ℝ) ≤
      S_nat * (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) := by
    rw [← hw_eq]
    refine rootLo_le_sqrt (mul_nonneg h1x h1y) (nmul_le ?_ ?_)
    · refine nat_sub_cast_le (mul_nonneg S_posR.le h1x) ?_
      have hsq : S_nat * (x * x) ≤ (nmulhi ah ah : ℝ) := le_nmulhi hx0 hx.2 hx.2
      linarith [show x ^ 2 = x * x by ring]
    · refine nat_sub_cast_le (mul_nonneg S_posR.le h1y) ?_
      have hsq : S_nat * (y * y) ≤ (nmulhi bh bh : ℝ) := le_nmulhi hy0 hy.2 hy.2
      linarith [show y ^ 2 = y * y by ring]
  have hal_le_S : nmul al al ≤ S_nat := by
    have hmul : (nmul al al : ℝ) ≤ S_nat * (x * x) := nmul_le hx.1 hx.1
    have hle1 : (nmul al al : ℝ) ≤ (S_nat : ℝ) := le_trans hmul (by nlinarith [S_posR.le])
    exact_mod_cast hle1
  have hbl_le_S : nmul bl bl ≤ S_nat := by
    have hmul : (nmul bl bl : ℝ) ≤ S_nat * (y * y) := nmul_le hy.1 hy.1
    have hle1 : (nmul bl bl : ℝ) ≤ (S_nat : ℝ) := le_trans hmul (by nlinarith [S_posR.le])
    exact_mod_cast hle1
  have hrhi_bd : S_nat * (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ≤
      (rootHi (nmulhi (S_nat - nmul al al) (S_nat - nmul bl bl)) : ℝ) := by
    rw [← hw_eq]
    refine le_rootHi_sqrt (mul_nonneg h1x h1y) (le_nmulhi h1x ?_ ?_)
    · rw [Nat.cast_sub hal_le_S]
      have hmul : (nmul al al : ℝ) ≤ S_nat * (x * x) := nmul_le hx.1 hx.1
      linarith [show x ^ 2 = x * x by ring]
    · rw [Nat.cast_sub hbl_le_S]
      have hmul : (nmul bl bl : ℝ) ≤ S_nat * (y * y) := nmul_le hy.1 hy.1
      linarith [show y ^ 2 = y * y by ring]
  have hablo : (nmul al bl : ℝ) ≤ S_nat * (x * y) := nmul_le hx.1 hy.1
  have habhi : S_nat * (x * y) ≤ (nmulhi ah bh : ℝ) := le_nmulhi hx0 hx.2 hy.2
  have ha2lo : (nmul al al : ℝ) ≤ S_nat * x ^ 2 := by
    simpa [sq] using nmul_le hx.1 hx.1
  have hb2lo : (nmul bl bl : ℝ) ≤ S_nat * y ^ 2 := by
    simpa [sq] using nmul_le hy.1 hy.1
  have hvr_nn := VR_nonneg (same := same) ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [lowerBox, V6N.get, VR, mat6_0]
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; linarith [hx.1]
    · simp only [↓reduceIte]
      exact nat_sub_cast_le (by nlinarith [S_posR.le, hx1]) (by linarith [hx.2])
  · simp only [lowerBox, V6N.get, VR, mat6_1]
    exact nat_sub_cast_le (by nlinarith [S_posR.le, hy1]) (by linarith [hy.2])
  · simp only [lowerBox, V6N.get, VR, mat6_2]
    have hd := nat_div_two_cast_le (S_nat + 3 * nmul al al)
    push_cast at hd; linarith
  · simp only [lowerBox, V6N.get, VR, mat6_3]
    have hd := nat_div_two_cast_le (S_nat + 3 * nmul bl bl)
    push_cast at hd; linarith
  · simp only [lowerBox, V6N.get, VR, mat6_4]
    have hr2 := nat_div_two_cast_le (rootLo (nmul (S_nat - nmulhi ah ah) (S_nat - nmulhi bh bh)))
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnn := hvr_nn 4
      simp only [VR, Bool.false_eq_true, ↓reduceIte, mat6_4] at hnn
      refine nat_sub_cast_le (mul_nonneg S_posR.le hnn) ?_
      push_cast; linarith
    · simp only [↓reduceIte]; push_cast; linarith
  · simp only [lowerBox, V6N.get, VR, mat6_5]
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnn := hvr_nn 5
      simp only [VR, Bool.false_eq_true, ↓reduceIte, mat6_5] at hnn
      refine nat_sub_cast_le (mul_nonneg S_posR.le hnn) ?_
      push_cast; linarith
    · simp only [↓reduceIte]
      have hnn := hvr_nn 5
      simp only [VR, ↓reduceIte, mat6_5] at hnn
      refine nat_sub_cast_le (mul_nonneg S_posR.le hnn) ?_
      push_cast; linarith

private lemma leafOK_sound (same : Bool) (al ah bl bh : ℕ) (x y : ℝ)
    (hok : leafOK same al ah bl bh = true)
    (hx : (al : ℝ) ≤ S_nat * x ∧ S_nat * x ≤ ah)
    (hy : (bl : ℝ) ≤ S_nat * y ∧ S_nat * y ≤ bh) :
    ∀ k : ℕ, 3 ≤ k → k < 60 → RE ring7x ring7y k < RE (if same then -x else x) (-y) k := by
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨hal, hah⟩, hbl⟩, hbh⟩, hchk⟩
  have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_right (le_trans (Nat.cast_nonneg al) hx.1) S_posR
  have hy0 : 0 ≤ y := nonneg_of_mul_nonneg_right (le_trans (Nat.cast_nonneg bl) hy.1) S_posR
  have hx1 : x ≤ 1 := le_of_mul_le_mul_left (le_trans hx.2 (by exact_mod_cast hah)) S_posR
  have hy1 : y ≤ 1 := le_of_mul_le_mul_left (le_trans hy.2 (by exact_mod_cast hbh)) S_posR
  let v := lowerBox same al ah bl bh
  let p3 := (v.mul v).mul v
  let q3 := (refHi.mulHi refHi).mulHi refHi
  have hv : ∀ i : Fin 6, (v.get i : ℝ) ≤ S_nat * VR same x y i :=
    lowerBox_sound same al ah bl bh x y ⟨hal, hah, hbl, hbh⟩ hx hy
  have hp1 : ∀ i : Fin 6, (v.get i : ℝ) ≤ S_nat * VR same x y i ^ 1 := fun i => by
    simpa [pow_one] using hv i
  have hp2 : ∀ i : Fin 6, ((v.mul v).get i : ℝ) ≤ S_nat * VR same x y i ^ 2 :=
    V6N_mul_le hp1 hv
  have hp3 : ∀ i : Fin 6, (p3.get i : ℝ) ≤ S_nat * VR same x y i ^ 3 :=
    V6N_mul_le hp2 hv
  have hq1 : ∀ i : Fin 6, (S_nat : ℝ) * refR i ^ 1 ≤ (refHi.get i : ℝ) := fun i => by
    simpa [pow_one] using (refR_bounds.1 i).2
  have hq2 : ∀ i : Fin 6, (S_nat : ℝ) * refR i ^ 2 ≤ ((refHi.mulHi refHi).get i : ℝ) :=
    V6N_mulHi_le (fun j => (refR_bounds.1 j).1) hq1 (fun j => (refR_bounds.1 j).2)
  have hq3 : ∀ i : Fin 6, (S_nat : ℝ) * refR i ^ 3 ≤ (q3.get i : ℝ) :=
    V6N_mulHi_le (fun j => (refR_bounds.1 j).1) hq2 (fun j => (refR_bounds.1 j).2)
  have hseq := consts_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  change checkPowsAux v p3 refSeq = true at hchk
  rw [← hseq] at hchk
  have hmain := checkPowsAux_sound 57 3 v p3 q3 (VR same x y)
    (VR_nonneg ⟨hx0, hx1⟩ ⟨hy0, hy1⟩) hv hp3 hq3 hchk
  intro k hk3 hk60
  rw [ring7_eq_refR k, RE_eq_VR same x y k]
  exact hmain k hk3 (by omega)

private lemma treeCheck_sound (t : BTree) (same : Bool) (al ah bl bh : ℕ) (x y : ℝ)
    (hok : treeCheck t same al ah bl bh = true)
    (hx : (al : ℝ) ≤ S_nat * x ∧ S_nat * x ≤ ah)
    (hy : (bl : ℝ) ≤ S_nat * y ∧ S_nat * y ≤ bh) :
    ∀ k : ℕ, 3 ≤ k → k < 60 → RE ring7x ring7y k < RE (if same then -x else x) (-y) k := by
  induction t generalizing al ah bl bh with
  | leaf =>
    exact leafOK_sound same al ah bl bh x y hok hx hy
  | splitA m l r ihl ihr =>
    simp only [treeCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases hm : (S_nat : ℝ) * x ≤ m
    · exact ihl al m bl bh hok.1.2 ⟨hx.1, hm⟩ hy
    · exact ihr m ah bl bh hok.2 ⟨by linarith, hx.2⟩ hy
  | splitB m l r ihl ihr =>
    simp only [treeCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases hm : (S_nat : ℝ) * y ≤ m
    · exact ihl al ah bl m hok.1.2 hx ⟨hy.1, hm⟩
    · exact ihr al ah m bh hok.2 hx ⟨by linarith, hy.2⟩

private lemma concavity_P_nonneg {x y : ℝ}
    (hx0 : 0 ≤ x) (hxM : x ≤ Real.sqrt 5 / 3)
    (hy0 : 0 ≤ y) (hyM : y ≤ Real.sqrt 5 / 3) :
    0 ≤ 5 / 9 - x ^ 2 - y ^ 2 + 8 / 3 * x * y - 3 * x ^ 2 * y ^ 2 := by
  let M : ℝ := Real.sqrt 5 / 3
  have hMpos : 0 < M := by positivity
  have hM2 : M ^ 2 = 5 / 9 := by
    dsimp [M]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hid : 5 / 9 - x ^ 2 - y ^ 2 + 8 / 3 * x * y - 3 * x ^ 2 * y ^ 2 =
      (1 + 3 * y ^ 2) * x * (M - x) + (1 - x / M) * (5 / 9 - y ^ 2) +
        (x / M) * (8 / 3) * y * (M - y) := by
    have hM0 : M ≠ 0 := hMpos.ne'
    have hxM_eq : x * M = (x / M) * (5 / 9) := by
      rw [← hM2]; field_simp [hM0]
    have h2 : (1 - x / M) * (5 / 9 - y ^ 2) + (x / M) * (8 / 3) * y * (M - y) =
        5 / 9 - (x / M) * (5 / 9) - y ^ 2 + (x / M) * y ^ 2 + 8 / 3 * x * y -
          (x / M) * (8 / 3) * y ^ 2 := by
      have hxm : (x / M) * (8 / 3) * y * M = 8 / 3 * x * y := by field_simp [hM0]
      linarith [hxm]
    nlinarith [hxM_eq, h2]
  rw [hid]
  have ht1 : 0 ≤ (1 + 3 * y ^ 2) * x * (M - x) := by
    exact mul_nonneg (mul_nonneg (by positivity) hx0) (sub_nonneg.mpr hxM)
  have hxdiv : x / M ≤ 1 := (div_le_one hMpos).mpr hxM
  have hy2 : y ^ 2 ≤ 5 / 9 := by
    have h := mul_self_le_mul_self hy0 hyM
    rw [← sq, ← sq, hM2] at h; exact h
  have ht2 : 0 ≤ (1 - x / M) * (5 / 9 - y ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hxdiv) (sub_nonneg.mpr hy2)
  have ht3 : 0 ≤ (x / M) * (8 / 3) * y * (M - y) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hx0 hMpos.le) (by norm_num)) hy0) ?_
    exact sub_nonneg.mpr hyM
  linarith

private lemma tail_VR_ge {same : Bool} {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hbox : same = false → ¬wideRingBox x y) :
    ∃ i : Fin 6, (1277 / 1000 : ℝ) ≤ VR same x y i := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1y : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hw_sq : (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 = (1 - x ^ 2) * (1 - y ^ 2) := by
    rw [mul_pow, Real.sq_sqrt h1x, Real.sq_sqrt h1y]
  cases same
  · simp only [forall_true_left] at hbox
    by_cases hx277 : (277 / 1000 : ℝ) ≤ x
    · refine ⟨0, ?_⟩
      simp only [VR, Bool.false_eq_true, ↓reduceIte, mat6_0]
      linarith
    · by_cases hy72 : (18 / 25 : ℝ) ≤ y
      · refine ⟨3, ?_⟩
        simp only [VR, mat6_3]
        have hysq : (18 / 25 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
        linarith
      · refine ⟨4, ?_⟩
        simp only [VR, Bool.false_eq_true, ↓reduceIte, mat6_4]
        have hnot : ¬((2 / 25 : ℝ) < x ∧ x < 9 / 25 ∧ (1 / 2 : ℝ) < y ∧ y < 18 / 25) := by
          intro ⟨h1, h2, h3, h4⟩
          exact hbox ⟨⟨by norm_num; exact h1, by norm_num; exact h2⟩,
            ⟨by norm_num; exact h3, by norm_num; exact h4⟩⟩
        by_cases hx08 : x ≤ 2 / 25
        · have hx2 : x ^ 2 ≤ (2 / 25 : ℝ) ^ 2 := by nlinarith [hx.1]
          have hy2 : y ^ 2 ≤ (18 / 25 : ℝ) ^ 2 := by nlinarith [hy.1, hy72]
          have hxy : x * y ≤ (2 / 25 : ℝ) * (18 / 25) := by
            exact mul_le_mul hx08 (le_of_lt (not_le.mp hy72)) hy.1 (by norm_num)
          have hw2 : (68 / 100 : ℝ) ^ 2 ≤ (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 := by
            rw [hw_sq]
            have ha : 1 - (2 / 25 : ℝ) ^ 2 ≤ 1 - x ^ 2 := by linarith
            have hb : 1 - (18 / 25 : ℝ) ^ 2 ≤ 1 - y ^ 2 := by linarith
            have hprod := mul_le_mul ha hb (by norm_num) (by linarith [h1x])
            linarith [show (68 / 100 : ℝ) ^ 2 ≤ (1 - (2 / 25 : ℝ) ^ 2) * (1 - (18 / 25 : ℝ) ^ 2) by norm_num]
          have hw : (68 / 100 : ℝ) ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) :=
            (abs_le_of_sq_le_sq' hw2 (by positivity)).2
          linarith
        · have hy50 : y ≤ 1 / 2 := by
            have hxlt : x < 9 / 25 := by linarith [not_le.mp hx277]
            have hylt : y < 18 / 25 := not_le.mp hy72
            by_contra hy50'
            exact hnot ⟨not_le.mp hx08, hxlt, not_le.mp hy50', hylt⟩
          have hx2 : x ^ 2 ≤ (277 / 1000 : ℝ) ^ 2 := by nlinarith [hx.1, not_le.mp hx277]
          have hy2 : y ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hy.1]
          have hxy : x * y ≤ (277 / 1000 : ℝ) * (1 / 2) := by
            exact mul_le_mul (le_of_lt (not_le.mp hx277)) hy50 hy.1 (by norm_num)
          have hw2 : (832 / 1000 : ℝ) ^ 2 ≤ (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 := by
            rw [hw_sq]
            have ha : 1 - (277 / 1000 : ℝ) ^ 2 ≤ 1 - x ^ 2 := by linarith
            have hb : 1 - (1 / 2 : ℝ) ^ 2 ≤ 1 - y ^ 2 := by linarith
            have hprod := mul_le_mul ha hb (by norm_num) (by linarith [h1x])
            linarith [show (832 / 1000 : ℝ) ^ 2 ≤ (1 - (277 / 1000 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 2) by norm_num]
          have hw : (832 / 1000 : ℝ) ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) :=
            (abs_le_of_sq_le_sq' hw2 (by positivity)).2
          linarith
  · by_cases hxM : Real.sqrt 5 / 3 ≤ x
    · refine ⟨2, ?_⟩
      simp only [VR, mat6_2]
      have hx2 : 5 / 9 ≤ x ^ 2 := by
        have h := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ Real.sqrt 5 / 3) hxM
        rw [← sq, ← sq, div_pow, Real.sq_sqrt (by norm_num)] at h
        linarith
      linarith
    · by_cases hyM : Real.sqrt 5 / 3 ≤ y
      · refine ⟨3, ?_⟩
        simp only [VR, mat6_3]
        have hy2 : 5 / 9 ≤ y ^ 2 := by
          have h := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ Real.sqrt 5 / 3) hyM
          rw [← sq, ← sq, div_pow, Real.sq_sqrt (by norm_num)] at h
          linarith
        linarith
      · refine ⟨4, ?_⟩
        simp only [VR, ↓reduceIte, mat6_4]
        by_cases hxy3 : (1 / 3 : ℝ) ≤ x * y
        · have hw0 : 0 ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by positivity
          linarith
        · have hP := concavity_P_nonneg hx.1 (le_of_lt (not_le.mp hxM)) hy.1 (le_of_lt (not_le.mp hyM))
          have hsub : 0 ≤ 2 / 3 - 2 * (x * y) := by linarith [not_le.mp hxy3]
          have hw2 : (2 / 3 - 2 * (x * y)) ^ 2 ≤ (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 := by
            rw [hw_sq]
            nlinarith
          have hw : 2 / 3 - 2 * (x * y) ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) :=
            (abs_le_of_sq_le_sq' hw2 (by positivity)).2
          linarith

private lemma ring7_h60 : (S_nat : ℝ) * RE ring7x ring7y 60 ≤ (T60_hi : ℝ) := by
  have hsum : (S_nat : ℝ) * RE ring7x ring7y 60 ≤ ((stepN 59 refHi refHi).sumW : ℝ) := by
    rw [ring7_eq_refR 60, sumW_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hstep := stepN_sound_gen 59 1 refHi (fun j => by simpa [pow_one] using (refR_bounds.1 j).2) i
    rw [show (59 : ℕ) + 1 = 60 from rfl] at hstep
    have hm := mul_le_mul_of_nonneg_left hstep (weights_nonneg i)
    linarith only [hm]
  have hT : ((stepN 59 refHi refHi).sumW : ℝ) = (T60_hi : ℝ) := by exact_mod_cast consts_h60
  exact hsum.trans_eq hT

private lemma ring7_hdn : (stepDnN 59 c1277_lo c1277_lo : ℝ) ≤ S_nat * (1277 / 1000 : ℝ) ^ 60 := by
  have hc12 : (c1277_lo : ℝ) ≤ (S_nat : ℝ) * (1277 / 1000 : ℝ) := by
    have : (1000 : ℝ) * c1277_lo ≤ 1277 * S_nat := by exact_mod_cast consts_p3.2.2.2.2.2.2
    linarith only [this]
  have h := stepDnN_sound 59 1 c1277_lo (by simpa [pow_one] using hc12)
  rw [show (59 : ℕ) + 1 = 60 from rfl] at h
  exact h

private lemma ring7_lt_of_h60 {A B : ℝ}
    (hA : (S_nat : ℝ) * A ≤ (T60_hi : ℝ))
    (hB : (stepDnN 59 c1277_lo c1277_lo : ℝ) ≤ S_nat * B) :
    A < 3 * B := by
  have hgap : (T60_hi : ℝ) < 3 * (stepDnN 59 c1277_lo c1277_lo : ℝ) := by
    exact_mod_cast consts_ht60
  have hdn3 : (3 : ℝ) * (stepDnN 59 c1277_lo c1277_lo : ℝ) ≤ S_nat * (3 * B) := by
    rw [mul_left_comm (S_nat : ℝ) 3 B]
    exact mul_le_mul_of_nonneg_left hB (by norm_num)
  have h1 : (S_nat : ℝ) * A < S_nat * (3 * B) :=
    lt_of_le_of_lt hA (lt_of_lt_of_le hgap hdn3)
  exact lt_of_mul_lt_mul_left h1 S_posR.le

private lemma tail_ge_N (N : ℕ) (hN_lt : RE ring7x ring7y N < 3 * (1277 / 1000 : ℝ) ^ N)
    {same : Bool} {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hbox : same = false → ¬wideRingBox x y) :
    ∀ k : ℕ, N ≤ k → RE ring7x ring7y k < RE (if same then -x else x) (-y) k := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have href_step : RE ring7x ring7y (m + N) ≤ (1277 / 1000 : ℝ) ^ m * RE ring7x ring7y N := by
    rw [ring7_eq_refR (m + N), ring7_eq_refR N, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpow : refR i ^ (m + N) ≤ (1277 / 1000 : ℝ) ^ m * refR i ^ N := by
      rw [pow_add]
      have hpm : refR i ^ m ≤ (1277 / 1000 : ℝ) ^ m :=
        pow_le_pow_left₀ (refR_bounds.1 i).1 (refR_bounds.2 i) m
      exact mul_le_mul_of_nonneg_right hpm (pow_nonneg (refR_bounds.1 i).1 N)
    have hm := mul_le_mul_of_nonneg_left hpow (weights_nonneg i)
    linarith only [hm]
  have href_lt : RE ring7x ring7y (m + N) < 3 * (1277 / 1000 : ℝ) ^ (m + N) := by
    have hm_pos : (0 : ℝ) < (1277 / 1000 : ℝ) ^ m := by positivity
    have hmul : (1277 / 1000 : ℝ) ^ m * RE ring7x ring7y N <
        (1277 / 1000 : ℝ) ^ m * (3 * (1277 / 1000 : ℝ) ^ N) :=
      mul_lt_mul_of_pos_left hN_lt hm_pos
    rw [show (1277 / 1000 : ℝ) ^ m * (3 * (1277 / 1000 : ℝ) ^ N) =
      3 * (1277 / 1000 : ℝ) ^ (m + N) by rw [pow_add]; ring] at hmul
    exact lt_of_le_of_lt href_step hmul
  obtain ⟨i, hi⟩ := tail_VR_ge hx hy hbox
  have hVR_lb : 3 * (1277 / 1000 : ℝ) ^ (m + N) ≤ RE (if same then -x else x) (-y) (m + N) := by
    rw [RE_eq_VR same x y (m + N)]
    have hpow : (1277 / 1000 : ℝ) ^ (m + N) ≤ VR same x y i ^ (m + N) :=
      pow_le_pow_left₀ (by norm_num) hi (m + N)
    have hterm : 3 * (1277 / 1000 : ℝ) ^ (m + N) ≤ weights i * VR same x y i ^ (m + N) := by
      have hw3 := weights_ge_three i
      have h0 : 0 ≤ (1277 / 1000 : ℝ) ^ (m + N) := by positivity
      exact mul_le_mul hw3 hpow h0 (by linarith only [hw3])
    have hle_sum : weights i * VR same x y i ^ (m + N) ≤
        ∑ j : Fin 6, weights j * VR same x y j ^ (m + N) :=
      Finset.single_le_sum (f := fun j : Fin 6 => weights j * VR same x y j ^ (m + N))
        (fun j _ => mul_nonneg (weights_nonneg j) (pow_nonneg (VR_nonneg hx hy j) (m + N)))
        (Finset.mem_univ i)
    exact le_trans hterm hle_sum
  exact lt_of_lt_of_le href_lt hVR_lb

private lemma tail_ge_of_bound (N : ℕ)
    (hA : (S_nat : ℝ) * RE ring7x ring7y N ≤ (T60_hi : ℝ))
    (hB : (stepDnN 59 c1277_lo c1277_lo : ℝ) ≤ S_nat * (1277 / 1000 : ℝ) ^ N)
    {same : Bool} {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hbox : same = false → ¬wideRingBox x y) :
    ∀ k : ℕ, N ≤ k → RE ring7x ring7y k < RE (if same then -x else x) (-y) k :=
  tail_ge_N N (ring7_lt_of_h60 hA hB) hx hy hbox

private lemma tail_ge60 {same : Bool} {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hbox : same = false → ¬wideRingBox x y) :
    ∀ k : ℕ, 60 ≤ k → RE ring7x ring7y k < RE (if same then -x else x) (-y) k :=
  tail_ge_of_bound 60 ring7_h60 ring7_hdn hx hy hbox

private lemma box_ge3 {same : Bool} {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hbox : same = false → ¬wideRingBox x y) :
    ∀ k : ℕ, 3 ≤ k → RE ring7x ring7y k < RE (if same then -x else x) (-y) k := by
  intro k hk3
  by_cases hk60 : 60 ≤ k
  · exact tail_ge60 hx hy hbox k hk60
  · have hklt : k < 60 := not_le.mp hk60
    cases same
    · have hc := consts_box
      have hbox' : ¬wideRingBox x y := hbox rfl
      by_cases hx08 : S_nat * x ≤ a08_hi
      · exact treeCheck_sound tA08 false 0 a08_hi 0 S_nat x y ok_tA08
          ⟨by exact_mod_cast mul_nonneg S_posR.le hx.1, hx08⟩
          ⟨by exact_mod_cast mul_nonneg S_posR.le hy.1, by linarith [hx.2, hy.2, S_posR.le, mul_le_mul_of_nonneg_left hy.2 S_posR.le]⟩
          k hk3 hklt
      · by_cases hx36 : (a36_lo : ℝ) ≤ S_nat * x
        · exact treeCheck_sound tA36 false a36_lo S_nat 0 S_nat x y ok_tA36
            ⟨hx36, by nlinarith [S_posR.le, hx.2]⟩
            ⟨by exact_mod_cast mul_nonneg S_posR.le hy.1, by nlinarith [S_posR.le, hy.2]⟩
            k hk3 hklt
        · by_cases hy50 : S_nat * y ≤ b50_hi
          · exact treeCheck_sound tB50 false 0 S_nat 0 b50_hi x y ok_tB50
              ⟨by exact_mod_cast mul_nonneg S_posR.le hx.1, by nlinarith [S_posR.le, hx.2]⟩
              ⟨by exact_mod_cast mul_nonneg S_posR.le hy.1, hy50⟩
              k hk3 hklt
          · have hy72 : (b72_lo : ℝ) ≤ S_nat * y := by
              have ha08 : (2 : ℝ) * S_nat ≤ 25 * a08_hi := by exact_mod_cast hc.1
              have ha36 : (25 : ℝ) * a36_lo ≤ 9 * S_nat := by exact_mod_cast hc.2.1
              have hb50 : (S_nat : ℝ) ≤ 2 * b50_hi := by exact_mod_cast hc.2.2.1
              have hb72 : (25 : ℝ) * b72_lo ≤ 18 * S_nat := by exact_mod_cast hc.2.2.2
              have hxgt : (2 / 25 : ℝ) < x := by
                have h1 : (a08_hi : ℝ) < S_nat * x := not_le.mp hx08
                nlinarith [S_posR]
              have hxlt : x < 9 / 25 := by
                have h1 : S_nat * x < a36_lo := not_le.mp hx36
                nlinarith [S_posR]
              have hygt : (1 / 2 : ℝ) < y := by
                have h1 : (b50_hi : ℝ) < S_nat * y := not_le.mp hy50
                nlinarith [S_posR]
              have hyge : (18 / 25 : ℝ) ≤ y := by
                by_contra hy_lt
                exact hbox' ⟨⟨by norm_num; exact hxgt, by norm_num; exact hxlt⟩,
                  ⟨by norm_num; exact hygt, by norm_num; linarith⟩⟩
              nlinarith [S_posR]
            exact treeCheck_sound tB72 false 0 S_nat b72_lo S_nat x y ok_tB72
              ⟨by exact_mod_cast mul_nonneg S_posR.le hx.1, by nlinarith [S_posR.le, hx.2]⟩
              ⟨hy72, by nlinarith [S_posR.le, hy.2]⟩
              k hk3 hklt
    · exact treeCheck_sound tSame true 0 S_nat 0 S_nat x y ok_tSame
        ⟨by exact_mod_cast mul_nonneg S_posR.le hx.1, by nlinarith [S_posR.le, hx.2]⟩
        ⟨by exact_mod_cast mul_nonneg S_posR.le hy.1, by nlinarith [S_posR.le, hy.2]⟩
        k hk3 hklt

private lemma RE_le_all {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (h1 : ¬wideRingBox a (-b)) (h2 : ¬wideRingBox b (-a)) :
    (∀ k : ℕ, RE ring7x ring7y k ≤ RE a b k) ∧
      (∀ k : ℕ, 3 ≤ k → RE ring7x ring7y k < RE a b k) := by
  have ha1 : |a| ≤ 1 := ha.le
  have hb1 : |b| ≤ 1 := hb.le
  have hab_Icc := abs_le.mp ha1
  have hba_Icc := abs_le.mp hb1
  have hge3 : ∀ k : ℕ, 3 ≤ k → RE ring7x ring7y k < RE a b k := by
    intro k hk3
    by_cases ha0 : a ≤ 0
    · by_cases hb0 : b ≤ 0
      · have hx : 0 ≤ -a ∧ -a ≤ 1 := ⟨by linarith, by linarith [hab_Icc.1]⟩
        have hy : 0 ≤ -b ∧ -b ≤ 1 := ⟨by linarith, by linarith [hba_Icc.1]⟩
        have hlt := box_ge3 (same := true) hx hy (by intro h; cases h) k hk3
        simpa using hlt
      · have hb0' : 0 ≤ b := le_of_lt (not_le.mp hb0)
        have hx : 0 ≤ b ∧ b ≤ 1 := ⟨hb0', hba_Icc.2⟩
        have hy : 0 ≤ -a ∧ -a ≤ 1 := ⟨by linarith, by linarith [hab_Icc.1]⟩
        have hlt := box_ge3 (same := false) hx hy (fun _ => h2) k hk3
        rw [RE_symm a b k]
        simpa using hlt
    · have ha0' : 0 ≤ a := le_of_lt (not_le.mp ha0)
      by_cases hb0 : b ≤ 0
      · have hx : 0 ≤ a ∧ a ≤ 1 := ⟨ha0', hab_Icc.2⟩
        have hy : 0 ≤ -b ∧ -b ≤ 1 := ⟨by linarith, by linarith [hba_Icc.1]⟩
        have hlt := box_ge3 (same := false) hx hy (fun _ => h1) k hk3
        simpa using hlt
      · have hb0' : 0 ≤ b := le_of_lt (not_le.mp hb0)
        have hx : 0 ≤ a ∧ a ≤ 1 := ⟨ha0', hab_Icc.2⟩
        have hy : 0 ≤ b ∧ b ≤ 1 := ⟨hb0', hba_Icc.2⟩
        have hlt := box_ge3 (same := true) hx hy (by intro h; cases h) k hk3
        have hle := RE_same_lb hx hy k
        exact lt_of_lt_of_le (by simpa using hlt) hle
  refine ⟨fun k => ?_, hge3⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (ring7_k0 a b).le
  rcases eq_or_ne k 1 with rfl | hk1
  · exact ring7_k1 a b
  rcases eq_or_ne k 2 with rfl | hk2
  · exact ring7_k2 ha1 hb1
  exact (hge3 k (by omega)).le

end M448Proof

theorem verifiedM448 (hM405 : M405) (_hM121 : M121) (_hM122 : M122) : M448 := by
  intro a b ha hb h1 h2
  have haIcc : a ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ha.le
  have hbIcc : b ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hb.le
  have hRE := M448Proof.RE_le_all ha hb h1 h2
  have hr7x := M448Proof.ring7_mem_Icc.1
  have hr7y := M448Proof.ring7_mem_Icc.2
  have htri : ∀ k : ℕ, shiftSum (triangles7 a b (Real.pi / 3)) k = M448Proof.RE a b k := fun k => by
    unfold shiftSum M448Proof.RE
    exact hM405.2.2.2.1 (fun t => (1 + t) ^ k) a b haIcc hbIcc
  have hr7 : ∀ k : ℕ, shiftSum ring7 k = M448Proof.RE M448Proof.ring7x M448Proof.ring7y k := fun k => by
    unfold shiftSum M448Proof.RE
    change Energy (dot (fun t => (1 + t) ^ k))
      (triangles7 M448Proof.ring7x M448Proof.ring7y (Real.pi / 3)) =
      ringEnergy (fun t => (1 + t) ^ k) M448Proof.ring7x M448Proof.ring7y
    exact hM405.2.2.2.1 (fun t => (1 + t) ^ k) M448Proof.ring7x M448Proof.ring7y hr7x hr7y
  refine ⟨fun k => ?_, ⟨3, by norm_num, ?_⟩⟩
  · rw [htri k, hr7 k]
    exact hRE.1 k
  · rw [htri 3, hr7 3]
    exact hRE.2 3 (by norm_num)

end Sphere.Proofs
