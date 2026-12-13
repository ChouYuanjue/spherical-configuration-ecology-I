import SphereTasks.Part8AB

namespace Sphere.Proofs
open Sphere Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M806Work

private def expSumZ : ℕ → ℤ → ℤ → ℤ
  | 0, _, _ => 1
  | n + 1, num, den => (n + 1 : ℤ) * den * expSumZ n num den + num ^ (n + 1)

private def expUpperZ (n : ℕ) (num den : ℤ) : ℤ :=
  expSumZ n num den * ((n + 1 : ℤ) * (n + 1) * den) + num ^ (n + 1) * (n + 2)

private lemma expSumZ_div_eq :
    ∀ (n : ℕ) (num : ℤ) {den : ℤ}, 0 < den →
      ((expSumZ n num den : ℤ) : ℝ) / ((Nat.factorial n : ℝ) * (den : ℝ) ^ n) =
        ∑ j ∈ Finset.range (n + 1), ((num : ℝ) / (den : ℝ)) ^ j / (Nat.factorial j : ℝ)
  | 0, num, den, _ => by simp [expSumZ]
  | n + 1, num, den, hden => by
      have ih := expSumZ_div_eq n num hden
      have hden' : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
      rw [Finset.sum_range_succ, ← ih, div_pow]
      simp only [expSumZ, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      field_simp

private lemma exp_neg_le_of_expSumZ (n : ℕ) {num den cNum cDen : ℤ}
    (hnum : 0 ≤ num) (hden : 0 < den) (hcNum : 0 < cNum) (hcDen : 0 < cDen)
    (hle : (Nat.factorial n : ℤ) * den ^ n * cDen ≤ cNum * expSumZ n num den) :
    Real.exp (-((num : ℝ) / (den : ℝ))) ≤ (cNum : ℝ) / (cDen : ℝ) := by
  have hy0 : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) :=
    div_nonneg (by exact_mod_cast hnum) (by exact_mod_cast hden.le)
  have hsum := Real.sum_le_exp_of_nonneg hy0 (n + 1)
  rw [← expSumZ_div_eq n num hden] at hsum
  have hden_r : (0 : ℝ) < den := by exact_mod_cast hden
  have hcNum_r : (0 : ℝ) < cNum := by exact_mod_cast hcNum
  have hcDen_r : (0 : ℝ) < cDen := by exact_mod_cast hcDen
  have hD0_pos : (0 : ℝ) < (Nat.factorial n : ℝ) * (den : ℝ) ^ n := by positivity
  have hle_r : (Nat.factorial n : ℝ) * (den : ℝ) ^ n * (cDen : ℝ) ≤
      (cNum : ℝ) * (expSumZ n num den : ℝ) := by
    exact_mod_cast hle
  have hmul : (1 : ℝ) ≤ ((cNum : ℝ) / (cDen : ℝ)) *
      ((expSumZ n num den : ℝ) / ((Nat.factorial n : ℝ) * (den : ℝ) ^ n)) := by
    calc (1 : ℝ) = ((Nat.factorial n : ℝ) * (den : ℝ) ^ n * (cDen : ℝ)) /
          ((Nat.factorial n : ℝ) * (den : ℝ) ^ n * (cDen : ℝ)) :=
          (div_self (mul_pos hD0_pos hcDen_r).ne').symm
      _ ≤ ((cNum : ℝ) * (expSumZ n num den : ℝ)) /
          ((Nat.factorial n : ℝ) * (den : ℝ) ^ n * (cDen : ℝ)) :=
          div_le_div_of_nonneg_right hle_r (mul_pos hD0_pos hcDen_r).le
      _ = ((cNum : ℝ) / (cDen : ℝ)) *
          ((expSumZ n num den : ℝ) / ((Nat.factorial n : ℝ) * (den : ℝ) ^ n)) := by ring
  have hmul2 : (1 : ℝ) ≤ ((cNum : ℝ) / (cDen : ℝ)) * Real.exp ((num : ℝ) / (den : ℝ)) :=
    hmul.trans (mul_le_mul_of_nonneg_left hsum (div_nonneg hcNum_r.le hcDen_r.le))
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hmul2]

private lemma le_exp_neg_of_expUpperZ (n : ℕ) {num den sNum sDen : ℤ}
    (hnum : 0 ≤ num) (hlen : num ≤ den) (hden : 0 < den) (hsNum : 0 ≤ sNum) (hsDen : 0 < sDen)
    (hle : sNum * expUpperZ n num den ≤
      sDen * ((Nat.factorial (n + 1) : ℤ) * (n + 1 : ℤ) * den ^ (n + 1))) :
    (sNum : ℝ) / (sDen : ℝ) ≤ Real.exp (-((num : ℝ) / (den : ℝ))) := by
  have hy0 : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) :=
    div_nonneg (by exact_mod_cast hnum) (by exact_mod_cast hden.le)
  have hy1 : (num : ℝ) / (den : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hden)]
    exact_mod_cast hlen
  have hub := Real.exp_bound' hy0 hy1 (n := n + 1) (Nat.succ_pos n)
  have hsum := expSumZ_div_eq n num hden
  have hden_r : (0 : ℝ) < den := by exact_mod_cast hden
  have hsDen_r : (0 : ℝ) < sDen := by exact_mod_cast hsDen
  have hsNum_r : (0 : ℝ) ≤ sNum := by exact_mod_cast hsNum
  have hD_pos : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * (den : ℝ) ^ (n + 1) := by
    positivity
  have hrhs_eq :
      (∑ j ∈ Finset.range (n + 1), ((num : ℝ) / (den : ℝ)) ^ j / (Nat.factorial j : ℝ)) +
        ((num : ℝ) / (den : ℝ)) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) + 1) /
          (((Nat.factorial (n + 1) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        (expUpperZ n num den : ℝ) /
          ((Nat.factorial (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * (den : ℝ) ^ (n + 1)) := by
    have hden_ne : (den : ℝ) ≠ 0 := hden_r.ne'
    rw [← hsum, div_pow]
    simp only [expUpperZ, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    field_simp
    ring
  have hle_r : (sNum : ℝ) * (expUpperZ n num den : ℝ) ≤
      (sDen : ℝ) * ((Nat.factorial (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * (den : ℝ) ^ (n + 1)) := by
    exact_mod_cast hle
  have hdiv_le : ((sNum : ℝ) / (sDen : ℝ)) *
        ((expUpperZ n num den : ℝ) /
          ((Nat.factorial (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * (den : ℝ) ^ (n + 1))) ≤ 1 := by
    have hp : (sNum : ℝ) * (expUpperZ n num den : ℝ) /
        ((sDen : ℝ) * ((Nat.factorial (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * (den : ℝ) ^ (n + 1))) ≤ 1 :=
      (div_le_one (mul_pos hsDen_r hD_pos)).mpr hle_r
    linarith only [hp, show (sNum : ℝ) * (expUpperZ n num den : ℝ) /
        ((sDen : ℝ) * ((Nat.factorial (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * (den : ℝ) ^ (n + 1))) =
      ((sNum : ℝ) / (sDen : ℝ)) *
        ((expUpperZ n num den : ℝ) /
          ((Nat.factorial (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * (den : ℝ) ^ (n + 1))) by ring]
  have hmul : ((sNum : ℝ) / (sDen : ℝ)) * Real.exp ((num : ℝ) / (den : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hub, hrhs_eq])
      (div_nonneg hsNum_r hsDen_r.le)).trans hdiv_le
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
  exact hmul

private def s2lN : ℤ := 47321
private def s2lD : ℤ := 33461
private def s2uN : ℤ := 114243
private def s2uD : ℤ := 80782
private def ulN : ℤ := 30553
private def ulD : ℤ := 43061
private def uuN : ℤ := 55886
private def uuD : ℤ := 78765

private def shN : ℤ := 33461
private def shD : ℤ := 128103
private def slN : ℤ := 40391
private def slD : ℤ := 154634

private def lev7N : Fin 6 → ℤ := ![21, -86, -8677, 6563, 20703791, -229840333]
private def lev7D : Fin 6 → ℤ := ![100, 125, 20000, 31250, 98456250, 269131250]

private def lev8N : Fin 3 → ℤ := ![33461, -61181, -121173]
private def lev8D : Fin 3 → ℤ := ![128103, 128103, 154634]

private def D806 : ℤ := 1000000000000
private def c7HZ : Fin 6 → ℤ := ![79659020286, 1, 1, 80010292207, 86133856102, 1]
private def c72HZ : Fin 6 → ℤ := ![6345559515, 1, 1, 6401646861, 7419041168, 1]
private def c7hZ : Fin 6 → ℤ :=
  ![995410563796, 635336817153, 721426339165, 995418527113, 995552007702, 584730529180]
private def s7NumZ : ℤ := 816621150292

private def c8HZ : Fin 3 → ℤ := ![62085565975, 1, 1]
private def c82HZ : Fin 3 → ℤ := ![3854617508, 1, 1]
private def c8hZ : Fin 3 → ℤ := ![990261665198, 684419582314, 587315096165]
private def s8NumZ : ℤ := 802790392492

private def m7 (i : Fin 7) : ℤ :=
  if i.val ≤ 3 then 2 * ((i.val : ℤ) - 1) else 2 * ((i.val : ℤ) - 1) + 1

private def cls7 (i j : Fin 7) : Fin 6 :=
  if i.val = 0 then (if j.val ≤ 3 then 0 else 1)
  else if j.val ≤ 3 then 2
  else if 4 ≤ i.val then 3
  else if (m7 i - m7 j) % 6 = 3 then 5 else 4

private def m8 (i : Fin 8) : ℤ :=
  if i.val < 4 then 2 * (i.val : ℤ) else 2 * ((i.val : ℤ) - 4) + 1

private def cls8 (i j : Fin 8) : Fin 3 :=
  if (i.val < 4 ∧ j.val < 4) ∨ (4 ≤ i.val ∧ 4 ≤ j.val) then
    (if (m8 i - m8 j) % 8 = 4 then 1 else 0)
  else
    (if (m8 i - m8 j) % 8 = 1 ∨ (m8 i - m8 j) % 8 = 7 then 0 else 2)

private lemma m806_rootsZ_ok :
    0 ≤ s2lN ∧ 0 < s2lD ∧ s2lN ^ 2 ≤ 2 * s2lD ^ 2 ∧
    0 ≤ s2uN ∧ 0 < s2uD ∧ 2 * s2uD ^ 2 ≤ s2uN ^ 2 ∧
    0 ≤ ulN ∧ 0 < ulD ∧ ulN ^ 2 * 156250000 ≤ 78661011 * ulD ^ 2 ∧
    0 ≤ uuN ∧ 0 < uuD ∧ 78661011 * uuD ^ 2 ≤ uuN ^ 2 * 156250000 ∧
    0 < shN ∧ 0 < shD ∧ shN * (2 * s2lN + s2lD) = s2lD * shD ∧
    0 < slN ∧ 0 < slD ∧ slN * (2 * s2uN + s2uD) = s2uD * slD := by decide

private lemma m806_lev_ok :
    (∀ k : Fin 6, 0 < lev7D k ∧ 10000 * lev7N k < 2192 * lev7D k ∧ 2192 * lev7D k < 10000 * lev7D k) ∧
    (∀ k : Fin 3, 0 < lev8D k ∧ 1000000 * lev8N k < 280776 * lev8D k ∧ 280776 * lev8D k < 1000000 * lev8D k) ∧
    (lev7N 0 * 100 = 21 * lev7D 0 ∧ lev7N 1 * 125 = (-86) * lev7D 1 ∧
     lev7N 2 * 20000 = (3 * 441 - 10000) * lev7D 2 ∧
     lev7N 3 * 31250 = (3 * 7396 - 15625) * lev7D 3 ∧
     (21 * (-86) * uuD + 6250 * uuN) * lev7D 4 = 12500 * uuD * lev7N 4 ∧
     (21 * (-86) * ulD - 12500 * ulN) * lev7D 5 = 12500 * ulD * lev7N 5) ∧
    (lev8N 0 * shD = shN * lev8D 0 ∧
     lev8N 1 * shD = (2 * shN - shD) * lev8D 1 ∧
     lev8N 2 * slD = (-3 * slN) * lev8D 2) := by decide

private lemma m806_exp7Z_ok :
    (∀ k : Fin 6, 0 < c7HZ k ∧
      (Nat.factorial 24 : ℤ) * (10000 * lev7D k) ^ 24 * D806 ≤
        c7HZ k * expSumZ 24 (275 * (2192 * lev7D k - 10000 * lev7N k)) (10000 * lev7D k)) ∧
    (∀ k : Fin 6, 0 < c72HZ k ∧
      (Nat.factorial 24 : ℤ) * (10000 * lev7D k) ^ 24 * D806 ≤
        c72HZ k * expSumZ 24 (550 * (2192 * lev7D k - 10000 * lev7N k)) (10000 * lev7D k)) ∧
    (∀ k : Fin 6, 0 < c7hZ k ∧
      (Nat.factorial 11 : ℤ) * (20000 * lev7D k) ^ 11 * D806 ≤
        c7hZ k * expSumZ 11 (2192 * lev7D k - 10000 * lev7N k) (20000 * lev7D k)) ∧
    (s7NumZ * expUpperZ 11 10129 50000 ≤ D806 * ((Nat.factorial 12 : ℤ) * 12 * 50000 ^ 12)) := by
  decide

private lemma m806_exp8Z_ok :
    (∀ k : Fin 3, 0 < c8HZ k ∧
      (Nat.factorial 24 : ℤ) * (1000000 * lev8D k) ^ 24 * D806 ≤
        c8HZ k * expSumZ 24 (142 * (280776 * lev8D k - 1000000 * lev8N k)) (1000000 * lev8D k)) ∧
    (∀ k : Fin 3, 0 < c82HZ k ∧
      (Nat.factorial 24 : ℤ) * (1000000 * lev8D k) ^ 24 * D806 ≤
        c82HZ k * expSumZ 24 (284 * (280776 * lev8D k - 1000000 * lev8N k)) (1000000 * lev8D k)) ∧
    (∀ k : Fin 3, 0 < c8hZ k ∧
      (Nat.factorial 11 : ℤ) * (2000000 * lev8D k) ^ 11 * D806 ≤
        c8hZ k * expSumZ 11 (280776 * lev8D k - 1000000 * lev8N k) (2000000 * lev8D k)) ∧
    (s8NumZ * expUpperZ 11 370679 1687500 ≤
      D806 * ((Nat.factorial 12 : ℤ) * 12 * 1687500 ^ 12)) := by
  decide

private lemma m806_sumsZ_ok :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), c7HZ (cls7 i j)) < 995812000000 ∧
    (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), c8HZ (cls8 i j)) < 993370000000 ∧
    2076469 * 20000 <
      3 * D806 + 40 * s7NumZ -
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (2 * c7hZ (cls7 i j) + c72HZ (cls7 i j)) ∧
    33328097 * 10000 <
      2 * D806 + 27 * s8NumZ -
        ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (c8hZ (cls8 i j) + c82HZ (cls8 i j)) := by decide

private lemma m806_cls7_mods :
    ∀ i j : Fin 7, i < j → ¬ i.val = 0 → ¬ j.val ≤ 3 → ¬ 4 ≤ i.val →
      (m7 i - m7 j) % 6 = 1 ∨ (m7 i - m7 j) % 6 = 3 ∨ (m7 i - m7 j) % 6 = 5 := by decide

private lemma m806_cls7_same :
    ∀ i j : Fin 7, i < j → ¬ i.val = 0 → (j.val ≤ 3 ∨ 4 ≤ i.val) →
      (m7 i - m7 j) % 6 = 2 ∨ (m7 i - m7 j) % 6 = 4 := by decide

private lemma m806_cls8_same :
    ∀ i j : Fin 8, i < j → (i.val < 4 ∧ j.val < 4) ∨ (4 ≤ i.val ∧ 4 ≤ j.val) →
      (m8 i - m8 j) % 8 = 2 ∨ (m8 i - m8 j) % 8 = 4 ∨ (m8 i - m8 j) % 8 = 6 := by decide

private lemma m806_cls8_cross :
    ∀ i j : Fin 8, i < j → i.val < 4 → 4 ≤ j.val →
      (m8 i - m8 j) % 8 = 1 ∨ (m8 i - m8 j) % 8 = 3 ∨
      (m8 i - m8 j) % 8 = 5 ∨ (m8 i - m8 j) % 8 = 7 := by decide

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma polar_norm {z a : ℝ} (hz : z ^ 2 ≤ 1) : ‖polar z a‖ = 1 := by
  have h1 : ⟪polar z a, polar z a⟫ = 1 := by
    rw [inner_fin3]
    simp only [polar, xyz0, xyz1, xyz2]
    have hs : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hz)
    have hcs := Real.cos_sq_add_sin_sq a
    calc Real.sqrt (1 - z ^ 2) * Real.cos a * (Real.sqrt (1 - z ^ 2) * Real.cos a) +
          Real.sqrt (1 - z ^ 2) * Real.sin a * (Real.sqrt (1 - z ^ 2) * Real.sin a) + z * z
        = Real.sqrt (1 - z ^ 2) ^ 2 * (Real.cos a ^ 2 + Real.sin a ^ 2) + z ^ 2 := by ring
      _ = (1 - z ^ 2) * 1 + z ^ 2 := by rw [hs, hcs]
      _ = 1 := by ring
  rw [real_inner_self_eq_norm_sq] at h1
  nlinarith only [h1, norm_nonneg (polar z a)]

private lemma polar_inner (z₁ z₂ a b : ℝ) :
    ⟪polar z₁ a, polar z₂ b⟫ =
      Real.sqrt (1 - z₁ ^ 2) * Real.sqrt (1 - z₂ ^ 2) * Real.cos (a - b) + z₁ * z₂ := by
  rw [inner_fin3]
  simp only [polar, xyz0, xyz1, xyz2]
  rw [Real.cos_sub]
  ring

private lemma xyz001_polar_inner (z a : ℝ) : ⟪xyz 0 0 1, polar z a⟫ = z := by
  rw [inner_fin3]
  simp only [polar, xyz0, xyz1, xyz2]
  ring

private lemma cos_pi3_red (z r : ℤ) (hr : z % 6 = r) :
    Real.cos ((z : ℝ) * (Real.pi / 3)) = Real.cos ((r : ℝ) * (Real.pi / 3)) := by
  have hdiv : z = r + 6 * (z / 6) := by
    rw [← hr]
    exact (Int.emod_add_mul_ediv z 6).symm
  have hsplit : (z : ℝ) * (Real.pi / 3) =
      (r : ℝ) * (Real.pi / 3) + ((z / 6 : ℤ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [hdiv]
    push_cast
    ring
  rw [hsplit]
  exact Real.cos_periodic.int_mul (z / 6) ((r : ℝ) * (Real.pi / 3))

private lemma cos_pi3_mod_1_5 {z : ℤ} (hz : z % 6 = 1 ∨ z % 6 = 5) :
    Real.cos ((z : ℝ) * (Real.pi / 3)) = 1 / 2 := by
  rcases hz with hm | hm
  · rw [cos_pi3_red z 1 hm, Int.cast_one, one_mul, Real.cos_pi_div_three]
  · rw [cos_pi3_red z 5 hm]
    push_cast
    rw [show (5 : ℝ) * (Real.pi / 3) = -(Real.pi / 3) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_three]

private lemma cos_pi3_mod_2_4 {z : ℤ} (hz : z % 6 = 2 ∨ z % 6 = 4) :
    Real.cos ((z : ℝ) * (Real.pi / 3)) = -(1 / 2) := by
  rcases hz with hm | hm
  · rw [cos_pi3_red z 2 hm]
    push_cast
    rw [show (2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  · rw [cos_pi3_red z 4 hm]
    push_cast
    rw [show (4 : ℝ) * (Real.pi / 3) = Real.pi - (-(Real.pi / 3)) by ring,
      Real.cos_pi_sub, Real.cos_neg, Real.cos_pi_div_three]

private lemma cos_pi3_mod_3 {z : ℤ} (hz : z % 6 = 3) :
    Real.cos ((z : ℝ) * (Real.pi / 3)) = -1 := by
  rw [cos_pi3_red z 3 hz]
  push_cast
  rw [show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring, Real.cos_pi]

private lemma cos_pi4_red (z r : ℤ) (hr : z % 8 = r) :
    Real.cos ((z : ℝ) * (Real.pi / 4)) = Real.cos ((r : ℝ) * (Real.pi / 4)) := by
  have hdiv : z = r + 8 * (z / 8) := by
    rw [← hr]
    exact (Int.emod_add_mul_ediv z 8).symm
  have hsplit : (z : ℝ) * (Real.pi / 4) =
      (r : ℝ) * (Real.pi / 4) + ((z / 8 : ℤ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [hdiv]
    push_cast
    ring
  rw [hsplit]
  exact Real.cos_periodic.int_mul (z / 8) ((r : ℝ) * (Real.pi / 4))

private lemma cos_pi4_mod_1_7 {z : ℤ} (hz : z % 8 = 1 ∨ z % 8 = 7) :
    Real.cos ((z : ℝ) * (Real.pi / 4)) = Real.sqrt 2 / 2 := by
  rcases hz with hm | hm
  · rw [cos_pi4_red z 1 hm, Int.cast_one, one_mul, Real.cos_pi_div_four]
  · rw [cos_pi4_red z 7 hm]
    push_cast
    rw [show (7 : ℝ) * (Real.pi / 4) = -(Real.pi / 4) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_four]

private lemma cos_pi4_mod_2_6 {z : ℤ} (hz : z % 8 = 2 ∨ z % 8 = 6) :
    Real.cos ((z : ℝ) * (Real.pi / 4)) = 0 := by
  rcases hz with hm | hm
  · rw [cos_pi4_red z 2 hm]
    push_cast
    rw [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  · rw [cos_pi4_red z 6 hm]
    push_cast
    rw [show (6 : ℝ) * (Real.pi / 4) = -(Real.pi / 2) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_two]

private lemma cos_pi4_mod_3_5 {z : ℤ} (hz : z % 8 = 3 ∨ z % 8 = 5) :
    Real.cos ((z : ℝ) * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
  rcases hz with hm | hm
  · rw [cos_pi4_red z 3 hm]
    push_cast
    rw [show (3 : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  · rw [cos_pi4_red z 5 hm]
    push_cast
    rw [show (5 : ℝ) * (Real.pi / 4) = Real.pi - (-(Real.pi / 4)) by ring,
      Real.cos_pi_sub, Real.cos_neg, Real.cos_pi_div_four]

private lemma cos_pi4_mod_4 {z : ℤ} (hz : z % 8 = 4) :
    Real.cos ((z : ℝ) * (Real.pi / 4)) = -1 := by
  rw [cos_pi4_red z 4 hz]
  push_cast
  rw [show (4 : ℝ) * (Real.pi / 4) = Real.pi by ring, Real.cos_pi]

private lemma refA7_eq_polar {i : Fin 7} (hi : i.val ≠ 0) :
    refA7 i = polar (if i.val ≤ 3 then (21 : ℝ) / 100 else -86 / 125)
      ((m7 i : ℝ) * (Real.pi / 3)) := by
  dsimp [refA7]
  rw [ite_eq_right hi]
  congr 1
  dsimp [m7]
  have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi
  split_ifs <;> (push_cast [Nat.cast_sub hi1]; ring)

private lemma refA7_norm (i : Fin 7) : ‖refA7 i‖ = 1 := by
  by_cases h0 : i.val = 0
  · dsimp [refA7]
    rw [ite_eq_left h0]
    have h1 : ⟪xyz 0 0 (1 : ℝ), xyz 0 0 (1 : ℝ)⟫ = 1 := by
      rw [inner_fin3]; simp only [xyz0, xyz1, xyz2]; ring
    rw [real_inner_self_eq_norm_sq] at h1
    nlinarith only [h1, norm_nonneg (xyz 0 0 (1 : ℝ))]
  · rw [refA7_eq_polar h0]
    apply polar_norm
    split_ifs <;> norm_num

private lemma lev7_eq_num_div {k : Fin 6} :
    (lev7N k : ℝ) / (lev7D k : ℝ) = match k with
      | 0 => 21 / 100
      | 1 => -86 / 125
      | 2 => (3 * (21 / 100 : ℝ) ^ 2 - 1) / 2
      | 3 => (3 * (-86 / 125 : ℝ) ^ 2 - 1) / 2
      | 4 => (21 / 100 : ℝ) * (-86 / 125) + ((uuN : ℝ) / (uuD : ℝ)) / 2
      | 5 => (21 / 100 : ℝ) * (-86 / 125) - (ulN : ℝ) / (ulD : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, hulD_z, _, _, huuD_z, _⟩ := m806_rootsZ_ok
  have huu : (uuD : ℝ) ≠ 0 := by exact_mod_cast huuD_z.ne'
  have hul : (ulD : ℝ) ≠ 0 := by exact_mod_cast hulD_z.ne'
  fin_cases k
  · change (lev7N 0 : ℝ) / (lev7D 0 : ℝ) = 21 / 100
    have hd : (lev7D 0 : ℝ) ≠ 0 := by exact_mod_cast (m806_lev_ok.1 0).1.ne'
    have hq : (lev7N 0 : ℝ) * 100 = 21 * (lev7D 0 : ℝ) := by exact_mod_cast m806_lev_ok.2.2.1.1
    rw [div_eq_div_iff hd (by norm_num)]; exact hq
  · change (lev7N 1 : ℝ) / (lev7D 1 : ℝ) = -86 / 125
    have hd : (lev7D 1 : ℝ) ≠ 0 := by exact_mod_cast (m806_lev_ok.1 1).1.ne'
    have hq : (lev7N 1 : ℝ) * 125 = (-86) * (lev7D 1 : ℝ) := by exact_mod_cast m806_lev_ok.2.2.1.2.1
    rw [div_eq_div_iff hd (by norm_num)]; exact hq
  · change (lev7N 2 : ℝ) / (lev7D 2 : ℝ) = (3 * (21 / 100 : ℝ) ^ 2 - 1) / 2
    have hd : (lev7D 2 : ℝ) ≠ 0 := by exact_mod_cast (m806_lev_ok.1 2).1.ne'
    have hq : (lev7N 2 : ℝ) * 20000 = (3 * 441 - 10000) * (lev7D 2 : ℝ) := by
      exact_mod_cast m806_lev_ok.2.2.1.2.2.1
    calc (lev7N 2 : ℝ) / (lev7D 2 : ℝ) = ((3 * 441 - 10000 : ℝ) / 20000) := by
          rw [div_eq_div_iff hd (by norm_num)]; exact hq
      _ = (3 * (21 / 100 : ℝ) ^ 2 - 1) / 2 := by norm_num
  · change (lev7N 3 : ℝ) / (lev7D 3 : ℝ) = (3 * (-86 / 125 : ℝ) ^ 2 - 1) / 2
    have hd : (lev7D 3 : ℝ) ≠ 0 := by exact_mod_cast (m806_lev_ok.1 3).1.ne'
    have hq : (lev7N 3 : ℝ) * 31250 = (3 * 7396 - 15625) * (lev7D 3 : ℝ) := by
      exact_mod_cast m806_lev_ok.2.2.1.2.2.2.1
    calc (lev7N 3 : ℝ) / (lev7D 3 : ℝ) = ((3 * 7396 - 15625 : ℝ) / 31250) := by
          rw [div_eq_div_iff hd (by norm_num)]; exact hq
      _ = (3 * (-86 / 125 : ℝ) ^ 2 - 1) / 2 := by norm_num
  · change (lev7N 4 : ℝ) / (lev7D 4 : ℝ) = (21 / 100 : ℝ) * (-86 / 125) + ((uuN : ℝ) / (uuD : ℝ)) / 2
    have hd : (lev7D 4 : ℝ) ≠ 0 := by exact_mod_cast (m806_lev_ok.1 4).1.ne'
    have hq : (21 * (-86) * (uuD : ℝ) + 6250 * (uuN : ℝ)) * (lev7D 4 : ℝ) =
        12500 * (uuD : ℝ) * (lev7N 4 : ℝ) := by
      exact_mod_cast m806_lev_ok.2.2.1.2.2.2.2.1
    rw [show (21 / 100 : ℝ) * (-86 / 125) + ((uuN : ℝ) / (uuD : ℝ)) / 2 =
        (21 * (-86) * (uuD : ℝ) + 6250 * (uuN : ℝ)) / (12500 * (uuD : ℝ)) by
      field_simp [huu]; ring]
    rw [div_eq_div_iff hd (mul_ne_zero (by norm_num) huu)]
    linarith only [hq]
  · change (lev7N 5 : ℝ) / (lev7D 5 : ℝ) = (21 / 100 : ℝ) * (-86 / 125) - (ulN : ℝ) / (ulD : ℝ)
    have hd : (lev7D 5 : ℝ) ≠ 0 := by exact_mod_cast (m806_lev_ok.1 5).1.ne'
    have hq : (21 * (-86) * (ulD : ℝ) - 12500 * (ulN : ℝ)) * (lev7D 5 : ℝ) =
        12500 * (ulD : ℝ) * (lev7N 5 : ℝ) := by
      exact_mod_cast m806_lev_ok.2.2.1.2.2.2.2.2
    rw [show (21 / 100 : ℝ) * (-86 / 125) - (ulN : ℝ) / (ulD : ℝ) =
        (21 * (-86) * (ulD : ℝ) - 12500 * (ulN : ℝ)) / (12500 * (ulD : ℝ)) by
      field_simp [hul]; ring]
    rw [div_eq_div_iff hd (mul_ne_zero (by norm_num) hul)]
    linarith only [hq]

private lemma refA7_inner_le {i j : Fin 7} (hij : i < j) :
    ⟪refA7 i, refA7 j⟫ ≤ (lev7N (cls7 i j) : ℝ) / (lev7D (cls7 i j) : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, hulD_z, hul_sq_z, huu0_z, huuD_z, huu_sq_z, _⟩ := m806_rootsZ_ok
  have hul_r : (ulN : ℝ) / (ulD : ℝ) ≤
      Real.sqrt ((1 - (21 / 100 : ℝ) ^ 2) * (1 - (-86 / 125 : ℝ) ^ 2)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hulD : (0 : ℝ) < ulD := by exact_mod_cast hulD_z
    rw [div_pow (ulN : ℝ) (ulD : ℝ), div_le_iff₀ (sq_pos_of_pos hulD)]
    have hq : (ulN : ℝ) ^ 2 * 156250000 ≤ 78661011 * (ulD : ℝ) ^ 2 := by
      exact_mod_cast hul_sq_z
    linarith only [hq, show (1 - (21 / 100 : ℝ) ^ 2) * (1 - (-86 / 125 : ℝ) ^ 2) * (ulD : ℝ) ^ 2 =
      (78661011 * (ulD : ℝ) ^ 2) / 156250000 by ring]
  have huu_r : Real.sqrt ((1 - (21 / 100 : ℝ) ^ 2) * (1 - (-86 / 125 : ℝ) ^ 2)) ≤
      (uuN : ℝ) / (uuD : ℝ) := by
    have huuD : (0 : ℝ) < uuD := by exact_mod_cast huuD_z
    have huuN : (0 : ℝ) ≤ uuN := by exact_mod_cast huu0_z
    refine Real.sqrt_le_iff.mpr ⟨div_nonneg huuN huuD.le, ?_⟩
    rw [div_pow (uuN : ℝ) (uuD : ℝ), le_div_iff₀ (sq_pos_of_pos huuD)]
    have hq : 78661011 * (uuD : ℝ) ^ 2 ≤ (uuN : ℝ) ^ 2 * 156250000 := by
      exact_mod_cast huu_sq_z
    linarith only [hq, show (1 - (21 / 100 : ℝ) ^ 2) * (1 - (-86 / 125 : ℝ) ^ 2) * (uuD : ℝ) ^ 2 =
      (78661011 * (uuD : ℝ) ^ 2) / 156250000 by ring]
  by_cases hi0 : i.val = 0
  · have hj0 : j.val ≠ 0 := by omega
    rw [show refA7 i = xyz 0 0 1 by dsimp [refA7]; rw [ite_eq_left hi0],
      refA7_eq_polar hj0, xyz001_polar_inner]
    by_cases hj3 : j.val ≤ 3
    · have hc : cls7 i j = 0 := by dsimp [cls7]; rw [ite_eq_left hi0, ite_eq_left hj3]
      rw [ite_eq_left hj3, hc, lev7_eq_num_div]
    · have hc : cls7 i j = 1 := by dsimp [cls7]; rw [ite_eq_left hi0, ite_eq_right hj3]
      rw [ite_eq_right hj3, hc, lev7_eq_num_div]
  · have hj0 : j.val ≠ 0 := by omega
    rw [refA7_eq_polar hi0, refA7_eq_polar hj0, polar_inner,
      show (m7 i : ℝ) * (Real.pi / 3) - (m7 j : ℝ) * (Real.pi / 3) =
        ((m7 i - m7 j : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]
    by_cases hj3 : j.val ≤ 3
    · have hi3 : i.val ≤ 3 := by omega
      have hmod := m806_cls7_same i j hij hi0 (Or.inl hj3)
      have hc : cls7 i j = 2 := by dsimp [cls7]; rw [ite_eq_right hi0, ite_eq_left hj3]
      rw [ite_eq_left hi3, ite_eq_left hj3, cos_pi3_mod_2_4 hmod,
        Real.mul_self_sqrt (by norm_num), hc, lev7_eq_num_div]
      ring_nf; rfl
    · by_cases hi4 : 4 ≤ i.val
      · have hi3 : ¬ i.val ≤ 3 := by omega
        have hmod := m806_cls7_same i j hij hi0 (Or.inr hi4)
        have hc : cls7 i j = 3 := by
          dsimp [cls7]; rw [ite_eq_right hi0, ite_eq_right hj3, ite_eq_left hi4]
        rw [ite_eq_right hi3, ite_eq_right hj3, cos_pi3_mod_2_4 hmod,
          Real.mul_self_sqrt (by norm_num), hc, lev7_eq_num_div]
        ring_nf; rfl
      · have hi3 : i.val ≤ 3 := by omega
        have hmod := m806_cls7_mods i j hij hi0 hj3 hi4
        rw [ite_eq_left hi3, ite_eq_right hj3, ← Real.sqrt_mul (by norm_num)]
        rcases hmod with hm | hm | hm
        · have hc : cls7 i j = 4 := by
            dsimp [cls7]
            rw [ite_eq_right hi0, ite_eq_right hj3, ite_eq_right hi4,
              ite_eq_right (by omega)]
          rw [cos_pi3_mod_1_5 (Or.inl hm), hc, lev7_eq_num_div]
          linarith only [huu_r]
        · have hc : cls7 i j = 5 := by
            dsimp [cls7]
            rw [ite_eq_right hi0, ite_eq_right hj3, ite_eq_right hi4, ite_eq_left hm]
          rw [cos_pi3_mod_3 hm, hc, lev7_eq_num_div]
          linarith only [hul_r]
        · have hc : cls7 i j = 4 := by
            dsimp [cls7]
            rw [ite_eq_right hi0, ite_eq_right hj3, ite_eq_right hi4,
              ite_eq_right (by omega)]
          rw [cos_pi3_mod_1_5 (Or.inr hm), hc, lev7_eq_num_div]
          linarith only [huu_r]

private lemma sqMin_bounds :
    (slN : ℝ) / (slD : ℝ) ≤ sqMin ∧ sqMin ≤ (shN : ℝ) / (shD : ℝ) ∧ 0 < sqMin ∧ sqMin < 1 := by
  obtain ⟨hs2l0_z, hs2lD_z, hs2l_sq_z, hs2u0_z, hs2uD_z, hs2u_sq_z, _, _, _, _, _, _,
    _, hshD_z, hsh_id_z, _, hslD_z, hsl_id_z⟩ := m806_rootsZ_ok
  have hs2l0 : (0 : ℝ) ≤ s2lN := by exact_mod_cast hs2l0_z
  have hs2lD : (0 : ℝ) < s2lD := by exact_mod_cast hs2lD_z
  have hs2u0 : (0 : ℝ) ≤ s2uN := by exact_mod_cast hs2u0_z
  have hs2uD : (0 : ℝ) < s2uD := by exact_mod_cast hs2uD_z
  have hs2_lo : (s2lN : ℝ) / (s2lD : ℝ) ≤ Real.sqrt 2 := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hs2lD)]
    exact_mod_cast hs2l_sq_z
  have hs2_hi : Real.sqrt 2 ≤ (s2uN : ℝ) / (s2uD : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨div_nonneg hs2u0 hs2uD.le, ?_⟩
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hs2uD)]
    exact_mod_cast hs2u_sq_z
  have hsh_eq : (shN : ℝ) / (shD : ℝ) = 1 / (1 + 2 * ((s2lN : ℝ) / (s2lD : ℝ))) := by
    have hshD : (shD : ℝ) ≠ 0 := by exact_mod_cast hshD_z.ne'
    have hq : (shN : ℝ) * (2 * (s2lN : ℝ) + (s2lD : ℝ)) = (s2lD : ℝ) * (shD : ℝ) := by
      exact_mod_cast hsh_id_z
    rw [show 1 / (1 + 2 * ((s2lN : ℝ) / (s2lD : ℝ))) = (s2lD : ℝ) / (2 * (s2lN : ℝ) + (s2lD : ℝ)) by
      field_simp [hs2lD.ne']; ring]
    rw [div_eq_div_iff hshD (by positivity)]
    exact hq
  have hsl_eq : (slN : ℝ) / (slD : ℝ) = 1 / (1 + 2 * ((s2uN : ℝ) / (s2uD : ℝ))) := by
    have hslD : (slD : ℝ) ≠ 0 := by exact_mod_cast hslD_z.ne'
    have hq : (slN : ℝ) * (2 * (s2uN : ℝ) + (s2uD : ℝ)) = (s2uD : ℝ) * (slD : ℝ) := by
      exact_mod_cast hsl_id_z
    rw [show 1 / (1 + 2 * ((s2uN : ℝ) / (s2uD : ℝ))) = (s2uD : ℝ) / (2 * (s2uN : ℝ) + (s2uD : ℝ)) by
      field_simp [hs2uD.ne']; ring]
    rw [div_eq_div_iff hslD (by positivity)]
    exact hq
  have hpos_lo : 0 < 1 + 2 * ((s2lN : ℝ) / (s2lD : ℝ)) := by positivity
  have hpos_mid : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  have hsl : (slN : ℝ) / (slD : ℝ) ≤ sqMin := by
    rw [hsl_eq]; dsimp [sqMin]
    exact one_div_le_one_div_of_le hpos_mid (by linarith only [hs2_hi])
  have hsh : sqMin ≤ (shN : ℝ) / (shD : ℝ) := by
    rw [hsh_eq]; dsimp [sqMin]
    exact one_div_le_one_div_of_le hpos_lo (by linarith only [hs2_lo])
  have hpos_sl : (0 : ℝ) < (slN : ℝ) / (slD : ℝ) := by dsimp [slN, slD]; norm_num
  have hsh_lt1 : (shN : ℝ) / (shD : ℝ) < 1 := by dsimp [shN, shD]; norm_num
  exact ⟨hsl, hsh, lt_of_lt_of_le hpos_sl hsl, lt_of_le_of_lt hsh hsh_lt1⟩

private lemma lev8_eq_num_div {k : Fin 3} :
    (lev8N k : ℝ) / (lev8D k : ℝ) = match k with
      | 0 => (shN : ℝ) / (shD : ℝ)
      | 1 => 2 * ((shN : ℝ) / (shD : ℝ)) - 1
      | 2 => -3 * ((slN : ℝ) / (slD : ℝ)) := by
  have hd : (lev8D k : ℝ) ≠ 0 := by exact_mod_cast (m806_lev_ok.2.1 k).1.ne'
  have hshD : (shD : ℝ) ≠ 0 := by dsimp [shD]; norm_num
  have hslD : (slD : ℝ) ≠ 0 := by dsimp [slD]; norm_num
  fin_cases k
  · have hq : (lev8N 0 : ℝ) * (shD : ℝ) = (shN : ℝ) * (lev8D 0 : ℝ) := by
      exact_mod_cast m806_lev_ok.2.2.2.1
    rw [div_eq_div_iff hd hshD]; exact hq
  · have hq : (lev8N 1 : ℝ) * (shD : ℝ) = (2 * (shN : ℝ) - (shD : ℝ)) * (lev8D 1 : ℝ) := by
      exact_mod_cast m806_lev_ok.2.2.2.2.1
    rw [show 2 * ((shN : ℝ) / (shD : ℝ)) - 1 = (2 * (shN : ℝ) - (shD : ℝ)) / (shD : ℝ) by
      field_simp [hshD]]
    rw [div_eq_div_iff hd hshD]; exact hq
  · have hq : (lev8N 2 : ℝ) * (slD : ℝ) = (-3 * (slN : ℝ)) * (lev8D 2 : ℝ) := by
      exact_mod_cast m806_lev_ok.2.2.2.2.2
    rw [show -3 * ((slN : ℝ) / (slD : ℝ)) = (-3 * (slN : ℝ)) / (slD : ℝ) by ring]
    rw [div_eq_div_iff hd hslD]; exact hq

private lemma antiprism_eq_polar (i : Fin 8) :
    antiprism sqMin i =
      polar (if i.val < 4 then Real.sqrt sqMin else -Real.sqrt sqMin) ((m8 i : ℝ) * (Real.pi / 4)) := by
  dsimp [antiprism, m8]
  split_ifs with hlt
  · congr 1; push_cast; ring
  · have hi4 : 4 ≤ i.val := Nat.le_of_not_lt hlt
    congr 1; push_cast [Nat.cast_sub hi4]; ring

private lemma antiprism_norm (i : Fin 8) : ‖antiprism sqMin i‖ = 1 := by
  have hb := sqMin_bounds
  rw [antiprism_eq_polar]
  apply polar_norm
  split_ifs <;> simp [Real.sq_sqrt hb.2.2.1.le, hb.2.2.2.le]

private lemma sqMin_cross_pos_id : (1 - sqMin) * (Real.sqrt 2 / 2) - sqMin = sqMin := by
  dsimp [sqMin]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : 1 + 2 * Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  rw [show Real.sqrt 2 * (1 + 2 * Real.sqrt 2 - 1) - 2 = 2 * Real.sqrt 2 ^ 2 - 2 by ring, hs2]
  ring

private lemma sqMin_cross_neg_id : (1 - sqMin) * -(Real.sqrt 2 / 2) - sqMin = -3 * sqMin := by
  dsimp [sqMin]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : 1 + 2 * Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  rw [show -(Real.sqrt 2 * (1 + 2 * Real.sqrt 2 - 1)) - 2 = -(2 * Real.sqrt 2 ^ 2 + 2) by ring, hs2]
  ring

private lemma antiprism_inner_le {i j : Fin 8} (hij : i < j) :
    ⟪antiprism sqMin i, antiprism sqMin j⟫ ≤ (lev8N (cls8 i j) : ℝ) / (lev8D (cls8 i j) : ℝ) := by
  have hb := sqMin_bounds
  have h1sq : Real.sqrt (1 - Real.sqrt sqMin ^ 2) = Real.sqrt (1 - sqMin) := by
    rw [Real.sq_sqrt hb.2.2.1.le]
  have h1nsq : Real.sqrt (1 - (-Real.sqrt sqMin) ^ 2) = Real.sqrt (1 - sqMin) := by
    rw [neg_sq, Real.sq_sqrt hb.2.2.1.le]
  have hrr : Real.sqrt (1 - sqMin) * Real.sqrt (1 - sqMin) = 1 - sqMin :=
    Real.mul_self_sqrt (by linarith only [hb.2.2.2])
  rw [antiprism_eq_polar i, antiprism_eq_polar j, polar_inner,
    show (m8 i : ℝ) * (Real.pi / 4) - (m8 j : ℝ) * (Real.pi / 4) =
      ((m8 i - m8 j : ℤ) : ℝ) * (Real.pi / 4) by push_cast; ring]
  by_cases hj4 : j.val < 4
  · have hi4 : i.val < 4 := by omega
    have hmod := m806_cls8_same i j hij (Or.inl ⟨hi4, hj4⟩)
    rw [ite_eq_left hi4, ite_eq_left hj4, h1sq, hrr]
    rcases hmod with hm | hm | hm
    · have hc : cls8 i j = 0 := by
        dsimp [cls8]; rw [ite_eq_left (Or.inl ⟨hi4, hj4⟩), ite_eq_right (by omega)]
      rw [cos_pi4_mod_2_6 (Or.inl hm), mul_zero, zero_add, Real.mul_self_sqrt hb.2.2.1.le,
        hc, lev8_eq_num_div]
      exact hb.2.1
    · have hc : cls8 i j = 1 := by
        dsimp [cls8]; rw [ite_eq_left (Or.inl ⟨hi4, hj4⟩), ite_eq_left hm]
      rw [cos_pi4_mod_4 hm, Real.mul_self_sqrt hb.2.2.1.le, hc, lev8_eq_num_div]
      linarith only [hb.2.1]
    · have hc : cls8 i j = 0 := by
        dsimp [cls8]; rw [ite_eq_left (Or.inl ⟨hi4, hj4⟩), ite_eq_right (by omega)]
      rw [cos_pi4_mod_2_6 (Or.inr hm), mul_zero, zero_add, Real.mul_self_sqrt hb.2.2.1.le,
        hc, lev8_eq_num_div]
      exact hb.2.1
  · by_cases hi4 : i.val < 4
    · have hjge : 4 ≤ j.val := Nat.le_of_not_lt hj4
      have hmod := m806_cls8_cross i j hij hi4 hjge
      have hss : Real.sqrt sqMin * -Real.sqrt sqMin = -sqMin := by
        rw [mul_neg, Real.mul_self_sqrt hb.2.2.1.le]
      rw [ite_eq_left hi4, ite_eq_right hj4, h1sq, h1nsq, hrr]
      rcases hmod with hm | hm | hm | hm
      · have hc : cls8 i j = 0 := by
          dsimp [cls8]; rw [ite_eq_right (by omega), ite_eq_left (Or.inl hm)]
        rw [cos_pi4_mod_1_7 (Or.inl hm), hss, ← sub_eq_add_neg, sqMin_cross_pos_id, hc, lev8_eq_num_div]
        exact hb.2.1
      · have hc : cls8 i j = 2 := by
          dsimp [cls8]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [cos_pi4_mod_3_5 (Or.inl hm), hss, ← sub_eq_add_neg, sqMin_cross_neg_id, hc, lev8_eq_num_div]
        linarith only [hb.1]
      · have hc : cls8 i j = 2 := by
          dsimp [cls8]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [cos_pi4_mod_3_5 (Or.inr hm), hss, ← sub_eq_add_neg, sqMin_cross_neg_id, hc, lev8_eq_num_div]
        linarith only [hb.1]
      · have hc : cls8 i j = 0 := by
          dsimp [cls8]; rw [ite_eq_right (by omega), ite_eq_left (Or.inr hm)]
        rw [cos_pi4_mod_1_7 (Or.inr hm), hss, ← sub_eq_add_neg, sqMin_cross_pos_id, hc, lev8_eq_num_div]
        exact hb.2.1
    · have hige : 4 ≤ i.val := Nat.le_of_not_lt hi4
      have hjge : 4 ≤ j.val := Nat.le_of_not_lt hj4
      have hmod := m806_cls8_same i j hij (Or.inr ⟨hige, hjge⟩)
      rw [ite_eq_right hi4, ite_eq_right hj4, h1nsq, hrr]
      rcases hmod with hm | hm | hm
      · have hc : cls8 i j = 0 := by
          dsimp [cls8]; rw [ite_eq_left (Or.inr ⟨hige, hjge⟩), ite_eq_right (by omega)]
        rw [cos_pi4_mod_2_6 (Or.inl hm), mul_zero, zero_add, neg_mul_neg,
          Real.mul_self_sqrt hb.2.2.1.le, hc, lev8_eq_num_div]
        exact hb.2.1
      · have hc : cls8 i j = 1 := by
          dsimp [cls8]; rw [ite_eq_left (Or.inr ⟨hige, hjge⟩), ite_eq_left hm]
        rw [cos_pi4_mod_4 hm, neg_mul_neg, Real.mul_self_sqrt hb.2.2.1.le, hc, lev8_eq_num_div]
        linarith only [hb.2.1]
      · have hc : cls8 i j = 0 := by
          dsimp [cls8]; rw [ite_eq_left (Or.inr ⟨hige, hjge⟩), ite_eq_right (by omega)]
        rw [cos_pi4_mod_2_6 (Or.inr hm), mul_zero, zero_add, neg_mul_neg,
          Real.mul_self_sqrt hb.2.2.1.le, hc, lev8_eq_num_div]
        exact hb.2.1

private lemma ne_of_inner_lt_one {n : ℕ} {X : Points n} (hUnit : ∀ i, ‖X i‖ = 1)
    (hMax : ∀ i j : Fin n, i < j → ⟪X i, X j⟫ < 1) :
    Function.Injective X := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hMax i j hlt
    rw [hij, real_inner_self_eq_norm_sq, hUnit j, one_pow] at h1
    linarith only [h1]
  · have h1 := hMax j i hgt
    rw [← hij, real_inner_self_eq_norm_sq, hUnit i, one_pow] at h1
    linarith only [h1]

end M806Work
open M806Work

theorem verifiedM806 : M806 := by
  have hmax7 : MaxLt refA7 ((2192 : ℝ) / 10000) := fun i j hij => by
    have h1 := refA7_inner_le hij
    have hl := m806_lev_ok.1 (cls7 i j)
    have hD : (0 : ℝ) < lev7D (cls7 i j) := by exact_mod_cast hl.1
    have hq : 10000 * (lev7N (cls7 i j) : ℝ) < 2192 * (lev7D (cls7 i j) : ℝ) := by
      exact_mod_cast hl.2.1
    have hlt : (lev7N (cls7 i j) : ℝ) / (lev7D (cls7 i j) : ℝ) < 2192 / 10000 :=
      (div_lt_div_iff₀ hD (by norm_num)).mpr (by linarith only [hq])
    exact lt_of_le_of_lt h1 hlt
  have hmax8 : MaxLt (antiprism sqMin) ((280776 : ℝ) / 1000000) := fun i j hij => by
    have h1 := antiprism_inner_le hij
    have hl := m806_lev_ok.2.1 (cls8 i j)
    have hD : (0 : ℝ) < lev8D (cls8 i j) := by exact_mod_cast hl.1
    have hq : 1000000 * (lev8N (cls8 i j) : ℝ) < 280776 * (lev8D (cls8 i j) : ℝ) := by
      exact_mod_cast hl.2.1
    have hlt : (lev8N (cls8 i j) : ℝ) / (lev8D (cls8 i j) : ℝ) < 280776 / 1000000 :=
      (div_lt_div_iff₀ hD (by norm_num)).mpr (by linarith only [hq])
    exact lt_of_le_of_lt h1 hlt
  have hcfg7 : Configuration refA7 := ⟨ne_of_inner_lt_one refA7_norm fun i j hij =>
    lt_trans (hmax7 i j hij) (by norm_num), refA7_norm⟩
  have hcfg8 : Configuration (antiprism sqMin) := ⟨ne_of_inner_lt_one antiprism_norm fun i j hij =>
    lt_trans (hmax8 i j hij) (by norm_num), antiprism_norm⟩
  have hD806_pos : (0 : ℤ) < D806 := by decide
  have hD806_r : (0 : ℝ) < D806 := by dsimp [D806]; norm_num
  have hE7 : Energy (dot (fun t => expPot 275 (t - 2192 / 10000))) refA7 < 995812 / 1000000 := by
    have hterm : ∀ i j : Fin 7, i < j →
        dot (fun t => expPot 275 (t - 2192 / 10000)) (refA7 i) (refA7 j) ≤
          (c7HZ (cls7 i j) : ℝ) / (D806 : ℝ) := by
      intro i j hij
      dsimp [dot, expPot]
      have h1 := refA7_inner_le hij
      have hl := m806_lev_ok.1 (cls7 i j)
      have he := m806_exp7Z_ok.1 (cls7 i j)
      have hD_pos : (0 : ℤ) < 10000 * lev7D (cls7 i j) := by linarith only [hl.1]
      have hnum_nn : (0 : ℤ) ≤ 275 * (2192 * lev7D (cls7 i j) - 10000 * lev7N (cls7 i j)) := by
        linarith only [hl.2.1]
      have hexp : Real.exp (275 * (⟪refA7 i, refA7 j⟫ - 2192 / 10000)) ≤
          Real.exp (-((275 * (2192 * lev7D (cls7 i j) - 10000 * lev7N (cls7 i j)) : ℤ) : ℝ) /
            ((10000 * lev7D (cls7 i j) : ℤ) : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hd_ne : (lev7D (cls7 i j) : ℝ) ≠ 0 := by exact_mod_cast hl.1.ne'
        push_cast
        have hstep : -((275 : ℝ) * (2192 * (lev7D (cls7 i j) : ℝ) -
              10000 * (lev7N (cls7 i j) : ℝ))) / (10000 * (lev7D (cls7 i j) : ℝ)) =
            275 * ((lev7N (cls7 i j) : ℝ) / (lev7D (cls7 i j) : ℝ) - 2192 / 10000) := by
          field_simp [hd_ne]; ring
        rw [hstep]
        linarith only [h1]
      rw [neg_div] at hexp
      exact hexp.trans (exp_neg_le_of_expSumZ 24 hnum_nn hD_pos he.1 hD806_pos he.2)
    have hsum : Energy (dot (fun t => expPot 275 (t - 2192 / 10000))) refA7 ≤
        ((∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          c7HZ (cls7 i j) : ℤ) : ℝ) / (D806 : ℝ) := by
      simp only [Int.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
        hterm i j (Finset.mem_filter.mp hj).2
    have hq : ((∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        c7HZ (cls7 i j) : ℤ) : ℝ) < 995812000000 := by
      exact_mod_cast m806_sumsZ_ok.1
    have hlt : ((∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        c7HZ (cls7 i j) : ℤ) : ℝ) / (D806 : ℝ) < 995812 / 1000000 := by
      rw [show (995812 / 1000000 : ℝ) = 995812000000 / (D806 : ℝ) by dsimp [D806]; norm_num]
      exact div_lt_div_of_pos_right hq hD806_r
    exact lt_of_le_of_lt hsum hlt
  have hE8 : Energy (dot (fun t => expPot 142 (t - 280776 / 1000000))) (antiprism sqMin) <
      993370 / 1000000 := by
    have hterm : ∀ i j : Fin 8, i < j →
        dot (fun t => expPot 142 (t - 280776 / 1000000)) (antiprism sqMin i) (antiprism sqMin j) ≤
          (c8HZ (cls8 i j) : ℝ) / (D806 : ℝ) := by
      intro i j hij
      dsimp [dot, expPot]
      have h1 := antiprism_inner_le hij
      have hl := m806_lev_ok.2.1 (cls8 i j)
      have he := m806_exp8Z_ok.1 (cls8 i j)
      have hD_pos : (0 : ℤ) < 1000000 * lev8D (cls8 i j) := by linarith only [hl.1]
      have hnum_nn : (0 : ℤ) ≤ 142 * (280776 * lev8D (cls8 i j) - 1000000 * lev8N (cls8 i j)) := by
        linarith only [hl.2.1]
      have hexp : Real.exp (142 * (⟪antiprism sqMin i, antiprism sqMin j⟫ - 280776 / 1000000)) ≤
          Real.exp (-((142 * (280776 * lev8D (cls8 i j) - 1000000 * lev8N (cls8 i j)) : ℤ) : ℝ) /
            ((1000000 * lev8D (cls8 i j) : ℤ) : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hd_ne : (lev8D (cls8 i j) : ℝ) ≠ 0 := by exact_mod_cast hl.1.ne'
        push_cast
        have hstep : -((142 : ℝ) * (280776 * (lev8D (cls8 i j) : ℝ) -
              1000000 * (lev8N (cls8 i j) : ℝ))) / (1000000 * (lev8D (cls8 i j) : ℝ)) =
            142 * ((lev8N (cls8 i j) : ℝ) / (lev8D (cls8 i j) : ℝ) - 280776 / 1000000) := by
          field_simp [hd_ne]; ring
        rw [hstep]
        linarith only [h1]
      rw [neg_div] at hexp
      exact hexp.trans (exp_neg_le_of_expSumZ 24 hnum_nn hD_pos he.1 hD806_pos he.2)
    have hsum : Energy (dot (fun t => expPot 142 (t - 280776 / 1000000))) (antiprism sqMin) ≤
        ((∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          c8HZ (cls8 i j) : ℤ) : ℝ) / (D806 : ℝ) := by
      simp only [Int.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
        hterm i j (Finset.mem_filter.mp hj).2
    have hq : ((∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        c8HZ (cls8 i j) : ℤ) : ℝ) < 993370000000 := by
      exact_mod_cast m806_sumsZ_ok.2.1
    have hlt : ((∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        c8HZ (cls8 i j) : ℤ) : ℝ) / (D806 : ℝ) < 993370 / 1000000 := by
      rw [show (993370 / 1000000 : ℝ) = 993370000000 / (D806 : ℝ) by dsimp [D806]; norm_num]
      exact div_lt_div_of_pos_right hq hD806_r
    exact lt_of_le_of_lt hsum hlt
  have hM7 : 2076469 / 100000000 <
      marginA refA7 (2192 / 10000) (mixedA (2192 / 10000) (1 / 2) 275) := by
    dsimp [marginA]
    have hp7 : ((Nat.choose 7 2 : ℕ) : ℝ) = 21 := by
      exact_mod_cast (by decide : Nat.choose 7 2 = 21)
    rw [hp7]
    have hfr : mixedA (2192 / 10000) (1 / 2) 275 (2192 / 10000) = 3 / 2 := by
      dsimp [mixedA]; simp [Real.exp_zero]; norm_num
    have hsoft : (s7NumZ : ℝ) / (D806 : ℝ) ≤
        mixedA (2192 / 10000) (1 / 2) 275 (((-(7 : ℝ) / 2 - 2192 / 10000) / (21 - 1))) := by
      dsimp [mixedA]
      have harg : (((-(7 : ℝ) / 2 - 2192 / 10000) / (21 - 1)) - 2192 / 10000) / 2 =
          -((10129 : ℤ) : ℝ) / ((50000 : ℤ) : ℝ) := by norm_num
      have hs1 : (s7NumZ : ℝ) / (D806 : ℝ) ≤
          Real.exp ((((-(7 : ℝ) / 2 - 2192 / 10000) / (21 - 1)) - 2192 / 10000) / 2) := by
        rw [harg, neg_div]
        exact le_exp_neg_of_expUpperZ 11 (by decide) (by decide) (by decide) (by decide) hD806_pos
          m806_exp7Z_ok.2.2.2
      linarith only [hs1, show 0 < 1 / 2 * Real.exp (2 * 275 *
          (((-(7 : ℝ) / 2 - 2192 / 10000) / (21 - 1)) - 2192 / 10000)) by positivity]
    have hE_ub : Energy (dot (mixedA (2192 / 10000) (1 / 2) 275)) refA7 ≤
        ((∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (2 * c7hZ (cls7 i j) + c72HZ (cls7 i j)) : ℤ) : ℝ) / (2 * (D806 : ℝ)) := by
      simp only [Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
      dsimp [dot, mixedA]
      have h1 := refA7_inner_le (Finset.mem_filter.mp hj).2
      have hl := m806_lev_ok.1 (cls7 i j)
      have hd_ne : (lev7D (cls7 i j) : ℝ) ≠ 0 := by exact_mod_cast hl.1.ne'
      have ha : Real.exp ((⟪refA7 i, refA7 j⟫ - 2192 / 10000) / 2) ≤
          (c7hZ (cls7 i j) : ℝ) / (D806 : ℝ) := by
        have hD_pos : (0 : ℤ) < 20000 * lev7D (cls7 i j) := by linarith only [hl.1]
        have hnum_nn : (0 : ℤ) ≤ 2192 * lev7D (cls7 i j) - 10000 * lev7N (cls7 i j) := by
          linarith only [hl.2.1]
        have hx : Real.exp ((⟪refA7 i, refA7 j⟫ - 2192 / 10000) / 2) ≤
            Real.exp (-(((2192 * lev7D (cls7 i j) - 10000 * lev7N (cls7 i j) : ℤ) : ℝ) /
              ((20000 * lev7D (cls7 i j) : ℤ) : ℝ))) := by
          apply Real.exp_le_exp.mpr
          push_cast
          have hstep : -((2192 * (lev7D (cls7 i j) : ℝ) - 10000 * (lev7N (cls7 i j) : ℝ)) /
                (20000 * (lev7D (cls7 i j) : ℝ))) =
              ((lev7N (cls7 i j) : ℝ) / (lev7D (cls7 i j) : ℝ) - 2192 / 10000) / 2 := by
            field_simp [hd_ne]; ring
          rw [hstep]
          linarith only [h1]
        exact hx.trans (exp_neg_le_of_expSumZ 11 hnum_nn hD_pos (m806_exp7Z_ok.2.2.1 _).1
          hD806_pos (m806_exp7Z_ok.2.2.1 _).2)
      have hb : Real.exp (2 * 275 * (⟪refA7 i, refA7 j⟫ - 2192 / 10000)) ≤
          (c72HZ (cls7 i j) : ℝ) / (D806 : ℝ) := by
        have hD_pos : (0 : ℤ) < 10000 * lev7D (cls7 i j) := by linarith only [hl.1]
        have hnum_nn : (0 : ℤ) ≤ 550 * (2192 * lev7D (cls7 i j) - 10000 * lev7N (cls7 i j)) := by
          linarith only [hl.2.1]
        have hx : Real.exp (2 * 275 * (⟪refA7 i, refA7 j⟫ - 2192 / 10000)) ≤
            Real.exp (-(((550 * (2192 * lev7D (cls7 i j) - 10000 * lev7N (cls7 i j)) : ℤ) : ℝ) /
              ((10000 * lev7D (cls7 i j) : ℤ) : ℝ))) := by
          apply Real.exp_le_exp.mpr
          push_cast
          have hstep : -((550 * (2192 * (lev7D (cls7 i j) : ℝ) - 10000 * (lev7N (cls7 i j) : ℝ))) /
                (10000 * (lev7D (cls7 i j) : ℝ))) =
              2 * 275 * ((lev7N (cls7 i j) : ℝ) / (lev7D (cls7 i j) : ℝ) - 2192 / 10000) := by
            field_simp [hd_ne]; ring
          rw [hstep]
          linarith only [h1]
        exact hx.trans (exp_neg_le_of_expSumZ 24 hnum_nn hD_pos (m806_exp7Z_ok.2.1 _).1
          hD806_pos (m806_exp7Z_ok.2.1 _).2)
      have heq_t : ((2 * (c7hZ (cls7 i j) : ℝ) + (c72HZ (cls7 i j) : ℝ)) / (2 * (D806 : ℝ))) =
          (c7hZ (cls7 i j) : ℝ) / (D806 : ℝ) + 1 / 2 * ((c72HZ (cls7 i j) : ℝ) / (D806 : ℝ)) := by
        ring
      linarith only [ha, hb, heq_t]
    have hq_z : (2076469 : ℝ) * 20000 <
        3 * (D806 : ℝ) + 40 * (s7NumZ : ℝ) -
          ((∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (2 * c7hZ (cls7 i j) + c72HZ (cls7 i j)) : ℤ) : ℝ) := by
      exact_mod_cast m806_sumsZ_ok.2.2.1
    rw [hfr]
    have h_scaled : (2076469 : ℝ) / 100000000 <
        3 / 2 + 20 * ((s7NumZ : ℝ) / (D806 : ℝ)) -
          ((∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (2 * c7hZ (cls7 i j) + c72HZ (cls7 i j)) : ℤ) : ℝ) / (2 * (D806 : ℝ)) := by
      have hid1 : (2076469 : ℝ) / 100000000 = ((2076469 : ℝ) * 20000) / (2 * (D806 : ℝ)) := by
        dsimp [D806]; norm_num
      have hid2 : 3 / 2 + 20 * ((s7NumZ : ℝ) / (D806 : ℝ)) -
            ((∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (2 * c7hZ (cls7 i j) + c72HZ (cls7 i j)) : ℤ) : ℝ) / (2 * (D806 : ℝ)) =
          (3 * (D806 : ℝ) + 40 * (s7NumZ : ℝ) -
            ((∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (2 * c7hZ (cls7 i j) + c72HZ (cls7 i j)) : ℤ) : ℝ)) / (2 * (D806 : ℝ)) := by
        field_simp [hD806_r.ne']; ring
      rw [hid1, hid2]
      exact div_lt_div_of_pos_right hq_z (by positivity)
    linarith only [h_scaled, hsoft, hE_ub]
  have hM8 : 33328097 / 100000000 <
      marginA (antiprism sqMin) (280776 / 1000000) (mixedA (280776 / 1000000) 1 142) := by
    dsimp [marginA]
    have hp8 : ((Nat.choose 8 2 : ℕ) : ℝ) = 28 := by
      exact_mod_cast (by decide : Nat.choose 8 2 = 28)
    rw [hp8]
    have hfr : mixedA (280776 / 1000000) 1 142 (280776 / 1000000) = 2 := by
      dsimp [mixedA]; simp [Real.exp_zero]; norm_num
    have hsoft : (s8NumZ : ℝ) / (D806 : ℝ) ≤
        mixedA (280776 / 1000000) 1 142 (((-(8 : ℝ) / 2 - 280776 / 1000000) / (28 - 1))) := by
      dsimp [mixedA]
      have harg : (((-(8 : ℝ) / 2 - 280776 / 1000000) / (28 - 1)) - 280776 / 1000000) / 2 =
          -((370679 : ℤ) : ℝ) / ((1687500 : ℤ) : ℝ) := by norm_num
      have hs1 : (s8NumZ : ℝ) / (D806 : ℝ) ≤
          Real.exp ((((-(8 : ℝ) / 2 - 280776 / 1000000) / (28 - 1)) - 280776 / 1000000) / 2) := by
        rw [harg, neg_div]
        exact le_exp_neg_of_expUpperZ 11 (by decide) (by decide) (by decide) (by decide) hD806_pos
          m806_exp8Z_ok.2.2.2
      linarith only [hs1, show 0 < 1 * Real.exp (2 * 142 *
          (((-(8 : ℝ) / 2 - 280776 / 1000000) / (28 - 1)) - 280776 / 1000000)) by positivity]
    have hE_ub : Energy (dot (mixedA (280776 / 1000000) 1 142)) (antiprism sqMin) ≤
        ((∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (c8hZ (cls8 i j) + c82HZ (cls8 i j)) : ℤ) : ℝ) / (D806 : ℝ) := by
      simp only [Int.cast_sum, Int.cast_add, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
      dsimp [dot, mixedA]
      have h1 := antiprism_inner_le (Finset.mem_filter.mp hj).2
      have hl := m806_lev_ok.2.1 (cls8 i j)
      have hd_ne : (lev8D (cls8 i j) : ℝ) ≠ 0 := by exact_mod_cast hl.1.ne'
      have ha : Real.exp ((⟪antiprism sqMin i, antiprism sqMin j⟫ - 280776 / 1000000) / 2) ≤
          (c8hZ (cls8 i j) : ℝ) / (D806 : ℝ) := by
        have hD_pos : (0 : ℤ) < 2000000 * lev8D (cls8 i j) := by linarith only [hl.1]
        have hnum_nn : (0 : ℤ) ≤ 280776 * lev8D (cls8 i j) - 1000000 * lev8N (cls8 i j) := by
          linarith only [hl.2.1]
        have hx : Real.exp ((⟪antiprism sqMin i, antiprism sqMin j⟫ - 280776 / 1000000) / 2) ≤
            Real.exp (-(((280776 * lev8D (cls8 i j) - 1000000 * lev8N (cls8 i j) : ℤ) : ℝ) /
              ((2000000 * lev8D (cls8 i j) : ℤ) : ℝ))) := by
          apply Real.exp_le_exp.mpr
          push_cast
          have hstep : -((280776 * (lev8D (cls8 i j) : ℝ) - 1000000 * (lev8N (cls8 i j) : ℝ)) /
                (2000000 * (lev8D (cls8 i j) : ℝ))) =
              ((lev8N (cls8 i j) : ℝ) / (lev8D (cls8 i j) : ℝ) - 280776 / 1000000) / 2 := by
            field_simp [hd_ne]; ring
          rw [hstep]
          linarith only [h1]
        exact hx.trans (exp_neg_le_of_expSumZ 11 hnum_nn hD_pos (m806_exp8Z_ok.2.2.1 _).1
          hD806_pos (m806_exp8Z_ok.2.2.1 _).2)
      have hb : Real.exp (2 * 142 * (⟪antiprism sqMin i, antiprism sqMin j⟫ - 280776 / 1000000)) ≤
          (c82HZ (cls8 i j) : ℝ) / (D806 : ℝ) := by
        have hD_pos : (0 : ℤ) < 1000000 * lev8D (cls8 i j) := by linarith only [hl.1]
        have hnum_nn : (0 : ℤ) ≤ 284 * (280776 * lev8D (cls8 i j) - 1000000 * lev8N (cls8 i j)) := by
          linarith only [hl.2.1]
        have hx : Real.exp (2 * 142 * (⟪antiprism sqMin i, antiprism sqMin j⟫ - 280776 / 1000000)) ≤
            Real.exp (-(((284 * (280776 * lev8D (cls8 i j) - 1000000 * lev8N (cls8 i j)) : ℤ) : ℝ) /
              ((1000000 * lev8D (cls8 i j) : ℤ) : ℝ))) := by
          apply Real.exp_le_exp.mpr
          push_cast
          have hstep : -((284 * (280776 * (lev8D (cls8 i j) : ℝ) -
                1000000 * (lev8N (cls8 i j) : ℝ))) / (1000000 * (lev8D (cls8 i j) : ℝ))) =
              2 * 142 * ((lev8N (cls8 i j) : ℝ) / (lev8D (cls8 i j) : ℝ) - 280776 / 1000000) := by
            field_simp [hd_ne]; ring
          rw [hstep]
          linarith only [h1]
        exact hx.trans (exp_neg_le_of_expSumZ 24 hnum_nn hD_pos (m806_exp8Z_ok.2.1 _).1
          hD806_pos (m806_exp8Z_ok.2.1 _).2)
      have heq_t : ((c8hZ (cls8 i j) : ℝ) + (c82HZ (cls8 i j) : ℝ)) / (D806 : ℝ) =
          (c8hZ (cls8 i j) : ℝ) / (D806 : ℝ) + 1 * ((c82HZ (cls8 i j) : ℝ) / (D806 : ℝ)) := by
        ring
      linarith only [ha, hb, heq_t]
    have hq_z : (33328097 : ℝ) * 10000 <
        2 * (D806 : ℝ) + 27 * (s8NumZ : ℝ) -
          ((∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (c8hZ (cls8 i j) + c82HZ (cls8 i j)) : ℤ) : ℝ) := by
      exact_mod_cast m806_sumsZ_ok.2.2.2
    rw [hfr]
    have h_scaled : (33328097 : ℝ) / 100000000 <
        2 + 27 * ((s8NumZ : ℝ) / (D806 : ℝ)) -
          ((∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (c8hZ (cls8 i j) + c82HZ (cls8 i j)) : ℤ) : ℝ) / (D806 : ℝ) := by
      have hid1 : (33328097 : ℝ) / 100000000 = ((33328097 : ℝ) * 10000) / (D806 : ℝ) := by
        dsimp [D806]; norm_num
      have hid2 : 2 + 27 * ((s8NumZ : ℝ) / (D806 : ℝ)) -
            ((∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (c8hZ (cls8 i j) + c82HZ (cls8 i j)) : ℤ) : ℝ) / (D806 : ℝ) =
          (2 * (D806 : ℝ) + 27 * (s8NumZ : ℝ) -
            ((∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (c8hZ (cls8 i j) + c82HZ (cls8 i j)) : ℤ) : ℝ)) / (D806 : ℝ) := by
        field_simp [hD806_r.ne']
      rw [hid1, hid2]
      exact div_lt_div_of_pos_right hq_z hD806_r
    linarith only [h_scaled, hsoft, hE_ub]
  exact ⟨hcfg7, hcfg8, hmax7, hmax8, hE7, hE8, hM7, hM8⟩

end Sphere.Proofs
