import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private lemma sqMin_pos : 0 < sqMin := by
  unfold sqMin
  positivity

private lemma jointQ_lt_third : jointQ < 1 / 3 := by
  unfold jointQ
  have h17 : Real.sqrt 17 < 13 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma jointQ_poly (q : ℝ) (hq1 : sqMin ≤ q) (hq2 : q ≤ jointQ) :
    2 * q ^ 2 + 3 * q - 1 ≤ 0 := by
  have hq0 : 0 < q := lt_of_lt_of_le sqMin_pos hq1
  have h1 : 4 * q + 3 ≤ Real.sqrt 17 := by
    unfold jointQ at hq2
    linarith
  have h2 : (4 * q + 3) ^ 2 ≤ (Real.sqrt 17) ^ 2 := by
    nlinarith
  rw [Real.sq_sqrt (by norm_num)] at h2
  nlinarith

private lemma sqMin_poly (q : ℝ) (hq1 : sqMin ≤ q) :
    0 ≤ 7 * q ^ 2 + 2 * q - 1 := by
  have h0 : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  have h1 : 1 ≤ q * (1 + 2 * Real.sqrt 2) := by
    unfold sqMin at hq1
    exact (div_le_iff₀ h0).mp hq1
  have h2 : 2 * Real.sqrt 2 ≤ 7 * q + 1 := by
    have : 2 * Real.sqrt 2 - 1 ≤ 7 * q := by
      have hsq : (1 + 2 * Real.sqrt 2) * (2 * Real.sqrt 2 - 1) = 7 := by
        ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
      nlinarith
    linarith
  have h3 : (2 * Real.sqrt 2) ^ 2 ≤ (7 * q + 1) ^ 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [hsq] at h3
  linarith

private def stdSign1 : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

private def stdSignM1 : Fin 4 → Fin 3 → ℝ
  | 0 => ![-1, 1, 1]
  | 1 => ![1, -1, 1]
  | 2 => ![1, 1, -1]
  | 3 => ![-1, -1, -1]

private lemma stdSign1_sign (k : Fin 4) (j : Fin 3) : Sign (stdSign1 k j) := by
  fin_cases k <;> fin_cases j <;> simp [stdSign1, Sign]

private lemma stdSignM1_sign (k : Fin 4) (j : Fin 3) : Sign (stdSignM1 k j) := by
  fin_cases k <;> fin_cases j <;> simp [stdSignM1, Sign]

private lemma stdSign1_prod (k : Fin 4) : (∏ j : Fin 3, stdSign1 k j) = 1 := by
  fin_cases k <;> simp [stdSign1, Fin.prod_univ_three]

private lemma stdSignM1_prod (k : Fin 4) : (∏ j : Fin 3, stdSignM1 k j) = -1 := by
  fin_cases k <;> simp [stdSignM1, Fin.prod_univ_three]

private lemma signedGroup_eq_range (a b : Fin 3 → ℝ) :
    signedGroup a 1 ∪ signedGroup b (-1) =
      Set.range (fun i : Fin 8 =>
        if h : i.1 < 4 then
          (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSign1 ⟨i.1, h⟩ j * Real.sqrt (a j))
        else
          (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSignM1 ⟨i.1 - 4, by omega⟩ j * Real.sqrt (b j))) := by
  ext p
  constructor
  · rintro (⟨ε, hε, hprod, hp⟩ | ⟨ε, hε, hprod, hp⟩)
    · have h0 := hε 0; have h1 := hε 1; have h2 := hε 2
      simp only [Sign] at h0 h1 h2
      rw [Fin.prod_univ_three] at hprod
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [stdSign1, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [stdSign1, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [stdSign1, hp, h0, h1, h2]
      · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp [stdSign1, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
    · have h0 := hε 0; have h1 := hε 1; have h2 := hε 2
      simp only [Sign] at h0 h1 h2
      rw [Fin.prod_univ_three] at hprod
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨6, ?_⟩; ext j; fin_cases j <;> simp [stdSignM1, hp, h0, h1, h2]
      · refine ⟨5, ?_⟩; ext j; fin_cases j <;> simp [stdSignM1, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨4, ?_⟩; ext j; fin_cases j <;> simp [stdSignM1, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨7, ?_⟩; ext j; fin_cases j <;> simp [stdSignM1, hp, h0, h1, h2]
  · rintro ⟨i, rfl⟩
    by_cases h : i.1 < 4
    · left; refine ⟨stdSign1 ⟨i.1, h⟩, stdSign1_sign _, stdSign1_prod _, ?_⟩
      intro j; dsimp; simp only [h, ↓reduceDIte]
    · right; refine ⟨stdSignM1 ⟨i.1 - 4, by omega⟩, stdSignM1_sign _, stdSignM1_prod _, ?_⟩
      intro j; dsimp; simp only [h, ↓reduceDIte]

private lemma signedGroup_inj (a b : Fin 3 → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    Function.Injective (fun i : Fin 8 =>
      if h : i.1 < 4 then
        fun j => stdSign1 ⟨i.1, h⟩ j * Real.sqrt (a j)
      else
        fun j => stdSignM1 ⟨i.1 - 4, by omega⟩ j * Real.sqrt (b j)) := by
  have ha_sq : ∀ j, 0 < Real.sqrt (a j) := fun j => Real.sqrt_pos.mpr (ha j)
  have hb_sq : ∀ j, 0 < Real.sqrt (b j) := fun j => Real.sqrt_pos.mpr (hb j)
  intro i1 i2 h_eq
  by_cases h1 : i1.1 < 4 <;> by_cases h2 : i2.1 < 4
  · simp only [h1, h2, ↓reduceDIte] at h_eq
    have hs : ∀ j, stdSign1 ⟨i1.1, h1⟩ j = stdSign1 ⟨i2.1, h2⟩ j := by
      intro j
      have := congr_fun h_eq j
      exact mul_right_cancel₀ (ha_sq j).ne' this
    fin_cases i1 <;> fin_cases i2 <;> simp at h1 h2 ⊢
    all_goals (exfalso; have h0 := hs 0; have h1' := hs 1; have h2' := hs 2; simp [stdSign1] at h0 h1' h2'; linarith)
  · exfalso
    simp only [h1, h2, ↓reduceDIte] at h_eq
    have hs : ∀ j, stdSign1 ⟨i1.1, h1⟩ j = stdSignM1 ⟨i2.1 - 4, by omega⟩ j := by
      intro j
      have hj := congr_fun h_eq j
      rcases stdSign1_sign ⟨i1.1, h1⟩ j with h_s1 | h_s1 <;>
        rcases stdSignM1_sign ⟨i2.1 - 4, by omega⟩ j with h_s2 | h_s2
      · rw [h_s1, h_s2]
      · exfalso; rw [h_s1, h_s2] at hj; linarith [ha_sq j, hb_sq j]
      · exfalso; rw [h_s1, h_s2] at hj; linarith [ha_sq j, hb_sq j]
      · rw [h_s1, h_s2]
    have hp1 := stdSign1_prod ⟨i1.1, h1⟩
    have hp2 := stdSignM1_prod ⟨i2.1 - 4, by omega⟩
    have hpeq : (∏ j : Fin 3, stdSign1 ⟨i1.1, h1⟩ j) = ∏ j : Fin 3, stdSignM1 ⟨i2.1 - 4, by omega⟩ j :=
      Finset.prod_congr rfl fun j _ => hs j
    linarith
  · exfalso
    simp only [h1, h2, ↓reduceDIte] at h_eq
    have hs : ∀ j, stdSign1 ⟨i2.1, h2⟩ j = stdSignM1 ⟨i1.1 - 4, by omega⟩ j := by
      intro j
      have hj := (congr_fun h_eq j).symm
      rcases stdSign1_sign ⟨i2.1, h2⟩ j with h_s1 | h_s1 <;>
        rcases stdSignM1_sign ⟨i1.1 - 4, by omega⟩ j with h_s2 | h_s2
      · rw [h_s1, h_s2]
      · exfalso; rw [h_s1, h_s2] at hj; linarith [ha_sq j, hb_sq j]
      · exfalso; rw [h_s1, h_s2] at hj; linarith [ha_sq j, hb_sq j]
      · rw [h_s1, h_s2]
    have hp1 := stdSign1_prod ⟨i2.1, h2⟩
    have hp2 := stdSignM1_prod ⟨i1.1 - 4, by omega⟩
    have hpeq : (∏ j : Fin 3, stdSign1 ⟨i2.1, h2⟩ j) = ∏ j : Fin 3, stdSignM1 ⟨i1.1 - 4, by omega⟩ j :=
      Finset.prod_congr rfl fun j _ => hs j
    linarith
  · simp only [h1, h2, ↓reduceDIte] at h_eq
    have hs : ∀ j, stdSignM1 ⟨i1.1 - 4, by omega⟩ j = stdSignM1 ⟨i2.1 - 4, by omega⟩ j := by
      intro j
      have := congr_fun h_eq j
      exact mul_right_cancel₀ (hb_sq j).ne' this
    fin_cases i1 <;> fin_cases i2 <;> simp at h1 h2 ⊢
    all_goals (exfalso; have h0 := hs 0; have h1' := hs 1; have h2' := hs 2; simp [stdSignM1] at h0 h1' h2'; linarith)

private lemma frameError_eq_sum_inner (X : Points 8) (hU : UnitPoints X) :
    frameError X = (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫ ^ 2) - 64 / 3 := by
  unfold frameError
  simp only [Nat.cast_ofNat]
  have h1 : ∀ a b : Fin 3,
      ((∑ i : Fin 8, X i a * X i b) - if a = b then (8 : ℝ) / 3 else 0) ^ 2 =
        (∑ i : Fin 8, X i a * X i b) ^ 2 -
          2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b) +
          (if a = b then ((8 : ℝ) / 3) ^ 2 else 0) := by
    intro a b; split_ifs <;> ring
  have hsplit : (∑ a : Fin 3, ∑ b : Fin 3,
      ((∑ i : Fin 8, X i a * X i b) - if a = b then (8 : ℝ) / 3 else 0) ^ 2) =
      (∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2) -
      (∑ a : Fin 3, ∑ b : Fin 3,
        2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b)) +
      (∑ a : Fin 3, ∑ b : Fin 3, if a = b then ((8 : ℝ) / 3) ^ 2 else 0) := by
    have hsub : ∀ a : Fin 3, (∑ b : Fin 3,
        ((∑ i : Fin 8, X i a * X i b) ^ 2 -
          2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b) +
          (if a = b then ((8 : ℝ) / 3) ^ 2 else 0))) =
        (∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2) -
        (∑ b : Fin 3, 2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b)) +
        (∑ b : Fin 3, if a = b then ((8 : ℝ) / 3) ^ 2 else 0) := by
      intro a
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [h1, hsub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit]
  have hs1 : (∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2) =
      ∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫ ^ 2 := by
    have h_inner : ∀ i j : Fin 8, ⟪X i, X j⟫ ^ 2 =
        ∑ a : Fin 3, ∑ b : Fin 3, (X i a * X i b) * (X j a * X j b) := by
      intro i j
      simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h_inner, sq, Finset.sum_mul, Finset.mul_sum]
    simp only [Fin.sum_univ_three]
    simp only [Finset.sum_add_distrib]
  have hs2 : (∑ a : Fin 3, ∑ b : Fin 3,
      2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b)) = 128 / 3 := by
    have hnorm : ∀ i : Fin 8, (∑ a : Fin 3, X i a * X i a) = 1 := by
      intro i
      have hi := hU i
      have hi2 : ‖X i‖ ^ 2 = 1 := by rw [hi]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hi2
      simpa [Real.norm_eq_abs, sq_abs, sq] using hi2
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    calc (∑ a : Fin 3, 2 * ((8 : ℝ) / 3) * ∑ i : Fin 8, X i a * X i a)
        = 2 * ((8 : ℝ) / 3) * ∑ a : Fin 3, ∑ i : Fin 8, X i a * X i a := by
          rw [Finset.mul_sum]
      _ = 2 * ((8 : ℝ) / 3) * ∑ i : Fin 8, ∑ a : Fin 3, X i a * X i a := by
          rw [Finset.sum_comm]
      _ = 2 * ((8 : ℝ) / 3) * ∑ _i : Fin 8, (1 : ℝ) := by
          congr 1; exact Finset.sum_congr rfl fun i _ => hnorm i
      _ = 128 / 3 := by norm_num
  have hs3 : (∑ a : Fin 3, ∑ b : Fin 3, if a = b then ((8 : ℝ) / 3) ^ 2 else 0) = 64 / 3 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hs1, hs2, hs3]
  ring

private lemma sum4_sq_stdSign1 (a : Fin 3 → ℝ) :
    (∑ k1 : Fin 4, ∑ k2 : Fin 4, (∑ j : Fin 3, stdSign1 k1 j * stdSign1 k2 j * a j) ^ 2) =
      4 * ((a 0 + a 1 + a 2) ^ 2 + (a 0 - a 1 - a 2) ^ 2 +
        (-a 0 + a 1 - a 2) ^ 2 + (-a 0 - a 1 + a 2) ^ 2) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, stdSign1, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead]
  ring

private lemma sum4_sq_stdSignM1 (b : Fin 3 → ℝ) :
    (∑ k1 : Fin 4, ∑ k2 : Fin 4, (∑ j : Fin 3, stdSignM1 k1 j * stdSignM1 k2 j * b j) ^ 2) =
      4 * ((b 0 + b 1 + b 2) ^ 2 + (b 0 - b 1 - b 2) ^ 2 +
        (-b 0 + b 1 - b 2) ^ 2 + (-b 0 - b 1 + b 2) ^ 2) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, stdSignM1, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead]
  ring

private lemma sum4_sq_stdSign1_M1 (q : ℝ) :
    (∑ k1 : Fin 4, ∑ k2 : Fin 4, (q * ∑ j : Fin 3, stdSign1 k1 j * stdSignM1 k2 j) ^ 2) =
      48 * q ^ 2 := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, stdSign1, stdSignM1, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead]
  ring

private lemma sum_fin8_split (f : Fin 8 → ℝ) :
    (∑ k : Fin 8, f k) =
      (∑ k : Fin 4, f ⟨k.1, by omega⟩) + (∑ k : Fin 4, f ⟨k.1 + 4, by omega⟩) := by
  simp [Fin.sum_univ_eight, Fin.sum_univ_four]
  ring

private lemma asD_exists (q : ℝ) (hq1 : sqMin ≤ q) (hq2 : q ≤ jointQ) : ∃ X, AsD X q := by
  let s := (1 - q) / 2
  let Δ := -(3 * q + 1) * (2 * q ^ 2 + 3 * q - 1) / (4 * (1 + 2 * q))
  have hΔ : 0 ≤ Δ := by
    have hq0 : 0 < q := lt_of_lt_of_le sqMin_pos hq1
    have hp := jointQ_poly q hq1 hq2
    have hnum : 0 ≤ -(3 * q + 1) * (2 * q ^ 2 + 3 * q - 1) := by nlinarith
    exact div_nonneg hnum (by linarith)
  let a : Fin 3 → ℝ := ![(1 + q) / 2, (s + Real.sqrt Δ) / 2, (s - Real.sqrt Δ) / 2]
  let X : Points 8 := fun i =>
    if h : i.1 < 4 then
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSign1 ⟨i.1, h⟩ j * Real.sqrt (a j))
    else
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (fun j => stdSignM1 ⟨i.1 - 4, by omega⟩ j * Real.sqrt (q ^ 2 / a j))
  refine ⟨X, 1, a, rfl, ?_, ?_, ?_, ?_⟩
  · simp [a, s]; ring
  · simp [a]; linarith [Real.sqrt_nonneg Δ]
  · simp [a]
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
    have hq0 : 0 < q := lt_of_lt_of_le sqMin_pos hq1
    have h12q : 0 < 1 + 2 * q := by linarith
    calc ((s + Real.sqrt Δ) / 2) * ((s - Real.sqrt Δ) / 2)
        = (s ^ 2 - Real.sqrt Δ ^ 2) / 4 := by ring
      _ = (s ^ 2 - Δ) / 4 := by rw [hsq]
      _ = (1 + q) * q ^ 2 / (2 * (1 + 2 * q)) := by
          dsimp [s, Δ]; field_simp; ring
  · exact (signedGroup_eq_range a (fun j => q ^ 2 / a j)).symm

private lemma asD_bound_calc (q : ℝ) (hq1 : sqMin ≤ q) (_hq2 : q ≤ jointQ)
    (a b : Fin 3 → ℝ) (ha0 : a 0 = (1 + q) / 2) (ha12 : a 1 + a 2 = 1 - a 0)
    (ha_mul : a 1 * a 2 = (1 + q) * q ^ 2 / (2 * (1 + 2 * q)))
    (hb : b = fun j => q ^ 2 / a j)
    (ha1_pos : 0 < a 1) (ha2_pos : 0 < a 2) :
    (8 + 4 * ((2 * a 0 - 1) ^ 2 + (2 * a 1 - 1) ^ 2 + (2 * a 2 - 1) ^ 2) +
      4 * ((2 * b 0 - 1) ^ 2 + (2 * b 1 - 1) ^ 2 + (2 * b 2 - 1) ^ 2) + 96 * q ^ 2 - 64 / 3) / 2 =
      boundD q := by
  have hq0 : 0 < q := lt_of_lt_of_le sqMin_pos hq1
  have h12q : 0 < 1 + 2 * q := by linarith
  have h1q : 0 < 1 + q := by linarith
  unfold boundD
  have hb0 : b 0 = 2 * q ^ 2 / (1 + q) := by rw [hb]; dsimp; rw [ha0]; field_simp
  have hb12_sum : b 1 + b 2 = (1 - q) * (1 + 2 * q) / (1 + q) := by
    rw [hb]; dsimp
    have ha1_ne : a 1 ≠ 0 := ha1_pos.ne'
    have ha2_ne : a 2 ≠ 0 := ha2_pos.ne'
    calc q ^ 2 / a 1 + q ^ 2 / a 2
        = q ^ 2 * (a 1 + a 2) / (a 1 * a 2) := by field_simp; ring
      _ = q ^ 2 * (1 - (1 + q) / 2) / ((1 + q) * q ^ 2 / (2 * (1 + 2 * q))) := by
          rw [ha12, ha0, ha_mul]
      _ = (1 - q) * (1 + 2 * q) / (1 + q) := by field_simp; ring
  have hb12_mul : b 1 * b 2 = 2 * q ^ 2 * (1 + 2 * q) / (1 + q) := by
    rw [hb]; dsimp
    calc (q ^ 2 / a 1) * (q ^ 2 / a 2)
        = q ^ 4 / (a 1 * a 2) := by ring
      _ = q ^ 4 / ((1 + q) * q ^ 2 / (2 * (1 + 2 * q))) := by rw [ha_mul]
      _ = 2 * q ^ 2 * (1 + 2 * q) / (1 + q) := by field_simp
  have ha_sq_sum : a 1 ^ 2 + a 2 ^ 2 = (a 1 + a 2) ^ 2 - 2 * (a 1 * a 2) := by ring
  have hb_sq_sum : b 1 ^ 2 + b 2 ^ 2 = (b 1 + b 2) ^ 2 - 2 * (b 1 * b 2) := by ring
  have h_alg : ((2 * a 0 - 1) ^ 2 + (2 * a 1 - 1) ^ 2 + (2 * a 2 - 1) ^ 2) =
      4 * (a 0 ^ 2 + (a 1 ^ 2 + a 2 ^ 2)) - 4 * (a 0 + (a 1 + a 2)) + 3 := by ring
  have h_alg2 : ((2 * b 0 - 1) ^ 2 + (2 * b 1 - 1) ^ 2 + (2 * b 2 - 1) ^ 2) =
      4 * (b 0 ^ 2 + (b 1 ^ 2 + b 2 ^ 2)) - 4 * (b 0 + (b 1 + b 2)) + 3 := by ring
  rw [h_alg, h_alg2, ha_sq_sum, hb_sq_sum, ha12, ha0, ha_mul, hb0, hb12_sum, hb12_mul]
  field_simp
  ring

private noncomputable def stdPtsD (a b : Fin 3 → ℝ) : Fin 8 → E := fun i =>
  if h : i.1 < 4 then
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSign1 ⟨i.1, h⟩ j * Real.sqrt (a j))
  else
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSignM1 ⟨i.1 - 4, by omega⟩ j * Real.sqrt (b j))

private lemma stdPtsD_dot11 (a b : Fin 3 → ℝ) (ha_pos : ∀ j, 0 < a j) (k1 k2 : Fin 4) :
    ⟪stdPtsD a b ⟨k1.1, by omega⟩, stdPtsD a b ⟨k2.1, by omega⟩⟫ =
      ∑ j : Fin 3, stdSign1 k1 j * stdSign1 k2 j * a j := by
  have h1 : ∀ k : Fin 4, stdPtsD a b ⟨k.1, by omega⟩ =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSign1 k j * Real.sqrt (a j)) := fun k => by
    dsimp [stdPtsD]; split_ifs with h; rfl; exact absurd k.isLt h
  rw [h1, h1, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, WithLp.equiv_symm_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc (stdSign1 k2 j * Real.sqrt (a j)) * (stdSign1 k1 j * Real.sqrt (a j))
      = stdSign1 k1 j * stdSign1 k2 j * (Real.sqrt (a j) * Real.sqrt (a j)) := by ring
    _ = stdSign1 k1 j * stdSign1 k2 j * a j := by rw [Real.mul_self_sqrt (ha_pos j).le]

private lemma stdPtsD_dot22 (a b : Fin 3 → ℝ) (hb_pos : ∀ j, 0 < b j) (k1 k2 : Fin 4) :
    ⟪stdPtsD a b ⟨k1.1 + 4, by omega⟩, stdPtsD a b ⟨k2.1 + 4, by omega⟩⟫ =
      ∑ j : Fin 3, stdSignM1 k1 j * stdSignM1 k2 j * b j := by
  have h2 : ∀ k : Fin 4, stdPtsD a b ⟨k.1 + 4, by omega⟩ =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSignM1 k j * Real.sqrt (b j)) := fun k => by
    dsimp [stdPtsD]; simp
  rw [h2, h2, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, WithLp.equiv_symm_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc (stdSignM1 k2 j * Real.sqrt (b j)) * (stdSignM1 k1 j * Real.sqrt (b j))
      = stdSignM1 k1 j * stdSignM1 k2 j * (Real.sqrt (b j) * Real.sqrt (b j)) := by ring
    _ = stdSignM1 k1 j * stdSignM1 k2 j * b j := by rw [Real.mul_self_sqrt (hb_pos j).le]

private lemma stdPtsD_dot12 (q : ℝ) (a b : Fin 3 → ℝ)
    (hab : ∀ j, Real.sqrt (a j) * Real.sqrt (b j) = q) (k1 k2 : Fin 4) :
    ⟪stdPtsD a b ⟨k1.1, by omega⟩, stdPtsD a b ⟨k2.1 + 4, by omega⟩⟫ =
      q * ∑ j : Fin 3, stdSign1 k1 j * stdSignM1 k2 j := by
  have h1 : stdPtsD a b ⟨k1.1, by omega⟩ =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSign1 k1 j * Real.sqrt (a j)) := by
    dsimp [stdPtsD]; split_ifs with h; rfl; exact absurd k1.isLt h
  have h2 : stdPtsD a b ⟨k2.1 + 4, by omega⟩ =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSignM1 k2 j * Real.sqrt (b j)) := by
    dsimp [stdPtsD]; simp
  rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, WithLp.equiv_symm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc (stdSignM1 k2 j * Real.sqrt (b j)) * (stdSign1 k1 j * Real.sqrt (a j))
      = (Real.sqrt (a j) * Real.sqrt (b j)) * (stdSign1 k1 j * stdSignM1 k2 j) := by ring
    _ = q * (stdSign1 k1 j * stdSignM1 k2 j) := by rw [hab j]

private lemma stdPtsD_inner_le (q : ℝ) (hq0 : 0 ≤ q) (a b : Fin 3 → ℝ)
    (ha_pos : ∀ j, 0 < a j) (hb_pos : ∀ j, 0 < b j)
    (hab : ∀ j, Real.sqrt (a j) * Real.sqrt (b j) = q)
    (ha_sum : (∑ j : Fin 3, a j) = 1) (hb_sum : (∑ j : Fin 3, b j) = 1)
    (ha_ub : ∀ j : Fin 3, a j ≤ (1 + q) / 2) (hb_ub : ∀ j : Fin 3, b j ≤ (1 + q) / 2) :
    (∀ k1 k2 : Fin 8, k1 ≠ k2 → ⟪stdPtsD a b k1, stdPtsD a b k2⟫ ≤ q) ∧
      ⟪stdPtsD a b 0, stdPtsD a b 4⟫ = q := by
  have hg_11 : ∀ k1 k2 : Fin 4, k1 ≠ k2 →
      ⟪stdPtsD a b ⟨k1.1, by omega⟩, stdPtsD a b ⟨k2.1, by omega⟩⟫ ≤ q := by
    intro k1 k2 hne
    rw [stdPtsD_dot11 a b ha_pos]
    fin_cases k1 <;> fin_cases k2 <;> try exact absurd rfl hne
    all_goals
      simp [stdSign1, Fin.sum_univ_three]
      linarith [ha_sum, ha_ub 0, ha_ub 1, ha_ub 2,
        show (∑ j : Fin 3, a j) = a 0 + a 1 + a 2 from Fin.sum_univ_three a]
  have hg_22 : ∀ k1 k2 : Fin 4, k1 ≠ k2 →
      ⟪stdPtsD a b ⟨k1.1 + 4, by omega⟩, stdPtsD a b ⟨k2.1 + 4, by omega⟩⟫ ≤ q := by
    intro k1 k2 hne
    rw [stdPtsD_dot22 a b hb_pos]
    fin_cases k1 <;> fin_cases k2 <;> try exact absurd rfl hne
    all_goals
      simp [stdSignM1, Fin.sum_univ_three]
      linarith [hb_sum, hb_ub 0, hb_ub 1, hb_ub 2,
        show (∑ j : Fin 3, b j) = b 0 + b 1 + b 2 from Fin.sum_univ_three b]
  have hg_12 : ∀ k1 k2 : Fin 4,
      ⟪stdPtsD a b ⟨k1.1, by omega⟩, stdPtsD a b ⟨k2.1 + 4, by omega⟩⟫ ≤ q := by
    intro k1 k2
    rw [stdPtsD_dot12 q a b hab]
    let s : Fin 3 → ℝ := fun j => stdSign1 k1 j * stdSignM1 k2 j
    have hs : ∀ j, s j = 1 ∨ s j = -1 := fun j => by
      rcases stdSign1_sign k1 j with h1 | h1 <;> rcases stdSignM1_sign k2 j with h2 | h2 <;>
        simp [s, h1, h2]
    have hprod : s 0 * s 1 * s 2 = -1 := by
      have hp : (∏ j : Fin 3, s j) = -1 := by
        dsimp [s]; rw [Finset.prod_mul_distrib, stdSign1_prod, stdSignM1_prod]; ring
      simpa [Fin.prod_univ_three] using hp
    have hsum_le : (∑ j : Fin 3, stdSign1 k1 j * stdSignM1 k2 j) ≤ 1 := by
      rw [Fin.sum_univ_three]
      change s 0 + s 1 + s 2 ≤ 1
      rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
    calc q * ∑ j : Fin 3, stdSign1 k1 j * stdSignM1 k2 j
        ≤ q * 1 := mul_le_mul_of_nonneg_left hsum_le hq0
      _ = q := mul_one q
  refine ⟨?_, ?_⟩
  · intro k1 k2 hne
    by_cases h1 : k1.1 < 4 <;> by_cases h2 : k2.1 < 4
    · exact hg_11 ⟨k1.1, h1⟩ ⟨k2.1, h2⟩ (fun h => hne (Fin.ext (by simpa using congr_arg Fin.val h)))
    · have hk2 : k2 = ⟨(k2.1 - 4) + 4, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk2]
      exact hg_12 ⟨k1.1, h1⟩ ⟨k2.1 - 4, by omega⟩
    · have hk1 : k1 = ⟨(k1.1 - 4) + 4, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [real_inner_comm, hk1]
      exact hg_12 ⟨k2.1, h2⟩ ⟨k1.1 - 4, by omega⟩
    · have hk1 : k1 = ⟨(k1.1 - 4) + 4, by omega⟩ := Fin.ext (by dsimp; omega)
      have hk2 : k2 = ⟨(k2.1 - 4) + 4, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk1, hk2]
      exact hg_22 ⟨k1.1 - 4, by omega⟩ ⟨k2.1 - 4, by omega⟩
        (fun h => hne (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)))
  · change ⟪stdPtsD a b ⟨(0 : Fin 4).1, by omega⟩, stdPtsD a b ⟨(0 : Fin 4).1 + 4, by omega⟩⟫ = q
    rw [stdPtsD_dot12 q a b hab 0 0]
    simp [stdSign1, stdSignM1, Fin.sum_univ_three]

private lemma stdPtsD_sum_sq (q : ℝ) (a b : Fin 3 → ℝ)
    (ha_pos : ∀ j, 0 < a j) (hb_pos : ∀ j, 0 < b j)
    (hab : ∀ j, Real.sqrt (a j) * Real.sqrt (b j) = q)
    (ha_sum : (∑ j : Fin 3, a j) = 1) (hb_sum : (∑ j : Fin 3, b j) = 1) :
    (∑ k1 : Fin 8, ∑ k2 : Fin 8, ⟪stdPtsD a b k1, stdPtsD a b k2⟫ ^ 2) =
      8 + 4 * ((2 * a 0 - 1) ^ 2 + (2 * a 1 - 1) ^ 2 + (2 * a 2 - 1) ^ 2) +
        4 * ((2 * b 0 - 1) ^ 2 + (2 * b 1 - 1) ^ 2 + (2 * b 2 - 1) ^ 2) + 96 * q ^ 2 := by
  have h_s11 : (∑ k1 : Fin 4, ∑ k2 : Fin 4,
      ⟪stdPtsD a b ⟨k1.1, by omega⟩, stdPtsD a b ⟨k2.1, by omega⟩⟫ ^ 2) =
      4 + 4 * ((2 * a 0 - 1) ^ 2 + (2 * a 1 - 1) ^ 2 + (2 * a 2 - 1) ^ 2) := by
    simp_rw [stdPtsD_dot11 a b ha_pos]
    rw [sum4_sq_stdSign1]
    have hs : a 0 + a 1 + a 2 = 1 := by rw [← Fin.sum_univ_three]; exact ha_sum
    have h_alg : 4 * ((a 0 + a 1 + a 2) ^ 2 + (a 0 - a 1 - a 2) ^ 2 +
        (-a 0 + a 1 - a 2) ^ 2 + (-a 0 - a 1 + a 2) ^ 2) =
        4 * (a 0 + a 1 + a 2) ^ 2 + 4 * ((2 * a 0 - (a 0 + a 1 + a 2)) ^ 2 +
          (2 * a 1 - (a 0 + a 1 + a 2)) ^ 2 + (2 * a 2 - (a 0 + a 1 + a 2)) ^ 2) := by ring
    rw [h_alg, hs]; ring
  have h_s22 : (∑ k1 : Fin 4, ∑ k2 : Fin 4,
      ⟪stdPtsD a b ⟨k1.1 + 4, by omega⟩, stdPtsD a b ⟨k2.1 + 4, by omega⟩⟫ ^ 2) =
      4 + 4 * ((2 * b 0 - 1) ^ 2 + (2 * b 1 - 1) ^ 2 + (2 * b 2 - 1) ^ 2) := by
    simp_rw [stdPtsD_dot22 a b hb_pos]
    rw [sum4_sq_stdSignM1]
    have hs : b 0 + b 1 + b 2 = 1 := by rw [← Fin.sum_univ_three]; exact hb_sum
    have h_alg : 4 * ((b 0 + b 1 + b 2) ^ 2 + (b 0 - b 1 - b 2) ^ 2 +
        (-b 0 + b 1 - b 2) ^ 2 + (-b 0 - b 1 + b 2) ^ 2) =
        4 * (b 0 + b 1 + b 2) ^ 2 + 4 * ((2 * b 0 - (b 0 + b 1 + b 2)) ^ 2 +
          (2 * b 1 - (b 0 + b 1 + b 2)) ^ 2 + (2 * b 2 - (b 0 + b 1 + b 2)) ^ 2) := by ring
    rw [h_alg, hs]; ring
  have h_s12 : (∑ k1 : Fin 4, ∑ k2 : Fin 4,
      ⟪stdPtsD a b ⟨k1.1, by omega⟩, stdPtsD a b ⟨k2.1 + 4, by omega⟩⟫ ^ 2) = 48 * q ^ 2 := by
    simp_rw [stdPtsD_dot12 q a b hab]
    exact sum4_sq_stdSign1_M1 q
  have h_s21 : (∑ k1 : Fin 4, ∑ k2 : Fin 4,
      ⟪stdPtsD a b ⟨k1.1 + 4, by omega⟩, stdPtsD a b ⟨k2.1, by omega⟩⟫ ^ 2) = 48 * q ^ 2 := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun k1 _ =>
      by rw [real_inner_comm]).trans h_s12
  rw [sum_fin8_split]
  simp_rw [sum_fin8_split, Finset.sum_add_distrib]
  rw [h_s11, h_s12, h_s21, h_s22]
  ring

private lemma asD_props (q : ℝ) (hq1 : sqMin ≤ q) (hq2 : q ≤ jointQ)
    (X : Points 8) (hX : AsD X q) :
    blockDomain X q ∧ MaxEq X q ∧ frameError X / 2 = boundD q := by
    have hq0 : 0 < q := lt_of_lt_of_le sqMin_pos hq1
    have hq3 : q < 1 / 3 := lt_of_le_of_lt hq2 jointQ_lt_third
    have h12q : 0 < 1 + 2 * q := by linarith
    have h1q : 0 < 1 + q := by linarith
    rcases hX with ⟨Q, a, ha0, ha12, ha_le, ha_mul, hrange⟩
    have ha12_pos : 0 < a 1 + a 2 := by linarith
    have ha_mul_pos : 0 < a 1 * a 2 := by rw [ha_mul]; positivity
    have ha2_pos : 0 < a 2 := by
      by_contra h
      push Not at h
      have ha1_pos : 0 < a 1 := by linarith
      nlinarith
    have ha1_pos : 0 < a 1 := lt_of_lt_of_le ha2_pos ha_le
    have ha0_pos : 0 < a 0 := by linarith
    have ha_pos : ∀ j : Fin 3, 0 < a j := fun j => by fin_cases j <;> assumption
    let b : Fin 3 → ℝ := fun j => q ^ 2 / a j
    have hb_pos : ∀ j : Fin 3, 0 < b j := fun j => div_pos (sq_pos_of_pos hq0) (ha_pos j)
    have ha_sum : (∑ j : Fin 3, a j) = 1 := by
      rw [Fin.sum_univ_three]; linarith
    have hb_sum : (∑ j : Fin 3, b j) = 1 := by
      rw [Fin.sum_univ_three]
      dsimp [b]
      have ha0_ne : a 0 ≠ 0 := ha0_pos.ne'
      have ha1_ne : a 1 ≠ 0 := ha1_pos.ne'
      have ha2_ne : a 2 ≠ 0 := ha2_pos.ne'
      calc q ^ 2 / a 0 + q ^ 2 / a 1 + q ^ 2 / a 2
          = q ^ 2 / ((1 + q) / 2) + q ^ 2 * (a 1 + a 2) / (a 1 * a 2) := by
            rw [ha0]; field_simp; ring
        _ = q ^ 2 / ((1 + q) / 2) + q ^ 2 * (1 - (1 + q) / 2) / ((1 + q) * q ^ 2 / (2 * (1 + 2 * q))) := by
            rw [ha12, ha0, ha_mul]
        _ = 1 := by field_simp; ring
    have ha_ub : ∀ j : Fin 3, a j ≤ (1 + q) / 2 := by
      intro j; fin_cases j
      · exact ha0.le
      · dsimp; linarith
      · dsimp; linarith
    have hb_ub : ∀ j : Fin 3, b j ≤ (1 + q) / 2 := by
      have hb12_sum : b 1 + b 2 = (1 - q) * (1 + 2 * q) / (1 + q) := by
        dsimp [b]
        have ha1_ne : a 1 ≠ 0 := ha1_pos.ne'
        have ha2_ne : a 2 ≠ 0 := ha2_pos.ne'
        calc q ^ 2 / a 1 + q ^ 2 / a 2
            = q ^ 2 * (a 1 + a 2) / (a 1 * a 2) := by field_simp; ring
          _ = q ^ 2 * (1 - (1 + q) / 2) / ((1 + q) * q ^ 2 / (2 * (1 + 2 * q))) := by
              rw [ha12, ha0, ha_mul]
          _ = (1 - q) * (1 + 2 * q) / (1 + q) := by field_simp; ring
      have hb12_mul : b 1 * b 2 = 2 * q ^ 2 * (1 + 2 * q) / (1 + q) := by
        dsimp [b]
        calc (q ^ 2 / a 1) * (q ^ 2 / a 2)
            = q ^ 4 / (a 1 * a 2) := by ring
          _ = q ^ 4 / ((1 + q) * q ^ 2 / (2 * (1 + 2 * q))) := by rw [ha_mul]
          _ = 2 * q ^ 2 * (1 + 2 * q) / (1 + q) := by field_simp
      let t := (1 + q) / 2
      have hpoly : 0 ≤ (t - b 1) * (t - b 2) := by
        have h7 := sqMin_poly q hq1
        have h_id : (t - b 1) * (t - b 2) = (3 * q + 1) * (7 * q ^ 2 + 2 * q - 1) / (4 * (1 + q)) := by
          calc (t - b 1) * (t - b 2)
              = t ^ 2 - (b 1 + b 2) * t + b 1 * b 2 := by ring
            _ = (3 * q + 1) * (7 * q ^ 2 + 2 * q - 1) / (4 * (1 + q)) := by
                dsimp [t]; rw [hb12_sum, hb12_mul]; field_simp; ring
        rw [h_id]
        exact div_nonneg (mul_nonneg (by linarith) h7) (by linarith)
      have hmid : 0 ≤ (t - b 1) + (t - b 2) := by
        have : b 1 + b 2 ≤ 2 * t := by
          rw [hb12_sum]; dsimp [t]
          rw [div_le_iff₀ h1q]; nlinarith
        linarith
      have hb1_ub : b 1 ≤ t := by nlinarith
      have hb2_ub : b 2 ≤ t := by nlinarith
      intro j; fin_cases j
      · dsimp [b]; rw [ha0, div_le_iff₀ (by linarith)]; nlinarith
      · exact hb1_ub
      · exact hb2_ub
    -- Now use the 8-point bijection
    let g : Fin 8 → E := stdPtsD a b
    have hg_range : Set.range (fun i => Q (X i)) = Set.range g := by
      rw [hrange, signedGroup_eq_range a b]; rfl
    have hg_inj : Function.Injective g := by
      intro i1 i2 h_eq
      apply signedGroup_inj a b ha_pos hb_pos
      ext j
      have hj := congr_fun (congr_arg (fun x : E => (x : Fin 3 → ℝ)) h_eq) j
      by_cases h1 : i1.1 < 4 <;> by_cases h2 : i2.1 < 4
      · simpa [g, stdPtsD, h1, h2] using hj
      · simpa [g, stdPtsD, h1, h2] using hj
      · simpa [g, stdPtsD, h1, h2] using hj
      · simpa [g, stdPtsD, h1, h2] using hj
    have hbij : ∃ e : Fin 8 ≃ Fin 8, ∀ k, Q (X (e k)) = g k := by
      have hsurj : ∀ k : Fin 8, ∃ i : Fin 8, Q (X i) = g k := by
        intro k
        have hk : g k ∈ Set.range (fun i => Q (X i)) := by rw [hg_range]; exact ⟨k, rfl⟩
        exact hk
      choose σ hσ using hsurj
      have hσ_inj : Function.Injective σ := by
        intro k1 k2 h_eq
        apply hg_inj
        rw [← hσ k1, ← hσ k2, h_eq]
      have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
      exact ⟨Equiv.ofBijective σ hσ_bij, hσ⟩
    rcases hbij with ⟨e, he⟩
    have hX_inj : Function.Injective X := by
      intro i1 i2 h_eq
      have h1 : Q (X (e (e.symm i1))) = Q (X (e (e.symm i2))) := by
        simp [h_eq]
      rw [he, he] at h1
      exact e.symm.injective (hg_inj h1)
    have hU : UnitPoints X := by
      intro i
      have hi : Q (X i) = g (e.symm i) := by rw [← he, e.apply_symm_apply]
      have hnorm : ‖Q (X i)‖ = ‖X i‖ := Q.norm_map (X i)
      rw [← hnorm, hi]
      have hsq1 : ‖g (e.symm i)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        by_cases hk : (e.symm i).1 < 4
        · simp only [g, stdPtsD, hk, ↓reduceDIte, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, mul_pow]
          have hsq : ∀ j, stdSign1 ⟨(e.symm i).1, hk⟩ j ^ 2 * Real.sqrt (a j) ^ 2 = a j := by
            intro j
            rcases stdSign1_sign ⟨(e.symm i).1, hk⟩ j with hs | hs <;>
              simp [hs, Real.sq_sqrt (ha_pos j).le]
          simp_rw [hsq]
          exact ha_sum
        · simp only [g, stdPtsD, hk, ↓reduceDIte, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, mul_pow]
          have hsq : ∀ j, stdSignM1 ⟨(e.symm i).1 - 4, by omega⟩ j ^ 2 * Real.sqrt (b j) ^ 2 = b j := by
            intro j
            rcases stdSignM1_sign ⟨(e.symm i).1 - 4, by omega⟩ j with hs | hs <;>
              simp [hs, Real.sq_sqrt (hb_pos j).le]
          simp_rw [hsq]
          exact hb_sum
      nlinarith [norm_nonneg (g (e.symm i))]
    have hsum1 : (∑ k : Fin 4, g ⟨k.1, by omega⟩) = 0 := by
      ext j
      fin_cases j <;> simp [g, stdPtsD, stdSign1, Fin.sum_univ_four]
    have hsum2 : (∑ k : Fin 4, g ⟨k.1 + 4, by omega⟩) = 0 := by
      ext j
      fin_cases j <;> simp [g, stdPtsD, stdSignM1, Fin.sum_univ_four]
    have hCent : Centered X := by
      unfold Centered
      apply Q.injective
      rw [map_sum, map_zero, ← e.sum_comp]
      simp_rw [he]
      rw [Fin.sum_univ_eight]
      have h1 : g 0 + g 1 + g 2 + g 3 = 0 := by simpa [Fin.sum_univ_four] using hsum1
      have h2 : g 4 + g 5 + g 6 + g 7 = 0 := by simpa [Fin.sum_univ_four] using hsum2
      calc g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7
          = (g 0 + g 1 + g 2 + g 3) + (g 4 + g 5 + g 6 + g 7) := by abel
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := add_zero 0
    have hZero : zeroBlock X := by
      let I : Finset (Fin 8) := Finset.univ.image (fun k : Fin 4 => e ⟨k.1, by omega⟩)
      refine ⟨I, ?_, ?_⟩
      · rw [fourSubsets, Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_image_of_injective _ (fun k1 k2 h => by
          have := e.injective h; exact Fin.ext (by simpa using congr_arg Fin.val this))]
        simp
      · apply Q.injective
        rw [map_sum, map_zero, Finset.sum_image (fun k1 _ k2 _ h => by
          have := e.injective h; exact Fin.ext (by simpa using congr_arg Fin.val this))]
        simp_rw [he]
        exact hsum1
    have hab : ∀ j, Real.sqrt (a j) * Real.sqrt (b j) = q := by
      intro j; dsimp [b]
      rw [← Real.sqrt_mul (ha_pos j).le, mul_div_cancel₀ _ (ha_pos j).ne', Real.sqrt_sq hq0.le]
    obtain ⟨hg_inner, hg_04⟩ :=
      stdPtsD_inner_le q hq0.le a b ha_pos hb_pos hab ha_sum hb_sum ha_ub hb_ub
    have hMaxLe : MaxLe X q := by
      intro i j hij
      rw [← Q.inner_map_map, ← e.apply_symm_apply i, ← e.apply_symm_apply j, he, he]
      exact hg_inner _ _ (fun h => hij.ne (e.symm.injective h))
    have hMaxIn : q ∈ InnerValues X := by
      have hne04 : e 0 ≠ e 4 := fun h => by have := e.injective h; simp at this
      have hval : ⟪X (e 0), X (e 4)⟫ = q := by
        rw [← Q.inner_map_map, he, he]
        exact hg_04
      rcases lt_or_gt_of_ne hne04 with hlt | hgt
      · exact ⟨e 0, e 4, hlt, hval.symm⟩
      · exact ⟨e 4, e 0, hgt, by rw [real_inner_comm]; exact hval.symm⟩
    refine ⟨⟨⟨hX_inj, hU⟩, hCent, hMaxLe, hZero⟩, ⟨hMaxLe, hMaxIn⟩, ?_⟩
    rw [frameError_eq_sum_inner X hU]
    have hsum_inner : (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫ ^ 2) =
        ∑ k1 : Fin 8, ∑ k2 : Fin 8, ⟪g k1, g k2⟫ ^ 2 := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [← Q.inner_map_map, he, he]
    rw [hsum_inner, stdPtsD_sum_sq q a b ha_pos hb_pos hab ha_sum hb_sum]
    exact asD_bound_calc q hq1 hq2 a b ha0 ha12 ha_mul rfl ha1_pos ha2_pos

theorem verifiedM350 : M350 := by
  intro q hq1 hq2
  exact ⟨asD_exists q hq1 hq2, asD_props q hq1 hq2⟩

end Sphere.Proofs
