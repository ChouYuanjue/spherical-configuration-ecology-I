import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private lemma jointQ_pos : 0 < jointQ := by
  unfold jointQ
  have h17 : 3 < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private lemma jointQ_sq_eq : 2 * jointQ ^ 2 + 3 * jointQ - 1 = 0 := by
  unfold jointQ
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  linarith [show (4 * ((Real.sqrt 17 - 3) / 4) + 3) ^ 2 = Real.sqrt 17 ^ 2 by ring]

private lemma jointQ_poly_ge (q : ℝ) (hq1 : jointQ ≤ q) :
    0 ≤ 2 * q ^ 2 + 3 * q - 1 := by
  have hq0 : 0 < q := lt_of_lt_of_le jointQ_pos hq1
  have h1 : Real.sqrt 17 ≤ 4 * q + 3 := by
    unfold jointQ at hq1
    linarith
  have h2 : Real.sqrt 17 ^ 2 ≤ (4 * q + 3) ^ 2 := by
    nlinarith [Real.sqrt_nonneg 17]
  rw [Real.sq_sqrt (by norm_num)] at h2
  nlinarith

private def stdSign1Z : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

private def stdSignM1Z : Fin 4 → Fin 3 → ℝ
  | 0 => ![-1, 1, 1]
  | 1 => ![1, -1, 1]
  | 2 => ![1, 1, -1]
  | 3 => ![-1, -1, -1]

private lemma stdSign1Z_sign (k : Fin 4) (j : Fin 3) : Sign (stdSign1Z k j) := by
  fin_cases k <;> fin_cases j <;> simp [stdSign1Z, Sign]

private lemma stdSignM1Z_sign (k : Fin 4) (j : Fin 3) : Sign (stdSignM1Z k j) := by
  fin_cases k <;> fin_cases j <;> simp [stdSignM1Z, Sign]

private lemma stdSign1Z_prod (k : Fin 4) : (∏ j : Fin 3, stdSign1Z k j) = 1 := by
  fin_cases k <;> simp [stdSign1Z, Fin.prod_univ_three]

private lemma stdSignM1Z_prod (k : Fin 4) : (∏ j : Fin 3, stdSignM1Z k j) = -1 := by
  fin_cases k <;> simp [stdSignM1Z, Fin.prod_univ_three]

private lemma signedGroup_eq_rangeZ (a b : Fin 3 → ℝ) :
    signedGroup a 1 ∪ signedGroup b (-1) =
      Set.range (fun i : Fin 8 =>
        if h : i.1 < 4 then
          (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSign1Z ⟨i.1, h⟩ j * Real.sqrt (a j))
        else
          (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSignM1Z ⟨i.1 - 4, by omega⟩ j * Real.sqrt (b j))) := by
  ext p
  constructor
  · rintro (⟨ε, hε, hprod, hp⟩ | ⟨ε, hε, hprod, hp⟩)
    · have h0 := hε 0; have h1 := hε 1; have h2 := hε 2
      simp only [Sign] at h0 h1 h2
      rw [Fin.prod_univ_three] at hprod
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [stdSign1Z, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [stdSign1Z, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [stdSign1Z, hp, h0, h1, h2]
      · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp [stdSign1Z, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
    · have h0 := hε 0; have h1 := hε 1; have h2 := hε 2
      simp only [Sign] at h0 h1 h2
      rw [Fin.prod_univ_three] at hprod
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨6, ?_⟩; ext j; fin_cases j <;> simp [stdSignM1Z, hp, h0, h1, h2]
      · refine ⟨5, ?_⟩; ext j; fin_cases j <;> simp [stdSignM1Z, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨4, ?_⟩; ext j; fin_cases j <;> simp [stdSignM1Z, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨7, ?_⟩; ext j; fin_cases j <;> simp [stdSignM1Z, hp, h0, h1, h2]
  · rintro ⟨i, rfl⟩
    by_cases h : i.1 < 4
    · left; refine ⟨stdSign1Z ⟨i.1, h⟩, stdSign1Z_sign _, stdSign1Z_prod _, ?_⟩
      intro j; dsimp; simp only [h, ↓reduceDIte]
    · right; refine ⟨stdSignM1Z ⟨i.1 - 4, by omega⟩, stdSignM1Z_sign _, stdSignM1Z_prod _, ?_⟩
      intro j; dsimp; simp only [h, ↓reduceDIte]

private lemma signedGroup_injZ (a b : Fin 3 → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    Function.Injective (fun i : Fin 8 =>
      if h : i.1 < 4 then
        fun j => stdSign1Z ⟨i.1, h⟩ j * Real.sqrt (a j)
      else
        fun j => stdSignM1Z ⟨i.1 - 4, by omega⟩ j * Real.sqrt (b j)) := by
  have ha_sq : ∀ j, 0 < Real.sqrt (a j) := fun j => Real.sqrt_pos.mpr (ha j)
  have hb_sq : ∀ j, 0 < Real.sqrt (b j) := fun j => Real.sqrt_pos.mpr (hb j)
  intro i1 i2 h_eq
  by_cases h1 : i1.1 < 4 <;> by_cases h2 : i2.1 < 4
  · simp only [h1, h2, ↓reduceDIte] at h_eq
    have hs : ∀ j, stdSign1Z ⟨i1.1, h1⟩ j = stdSign1Z ⟨i2.1, h2⟩ j := by
      intro j
      exact mul_right_cancel₀ (ha_sq j).ne' (congr_fun h_eq j)
    fin_cases i1 <;> fin_cases i2 <;> simp at h1 h2 ⊢
    all_goals (exfalso; have h0 := hs 0; have h1' := hs 1; have h2' := hs 2; simp [stdSign1Z] at h0 h1' h2'; linarith)
  · exfalso
    simp only [h1, h2, ↓reduceDIte] at h_eq
    have hs : ∀ j, stdSign1Z ⟨i1.1, h1⟩ j = stdSignM1Z ⟨i2.1 - 4, by omega⟩ j := by
      intro j
      have hj := congr_fun h_eq j
      rcases stdSign1Z_sign ⟨i1.1, h1⟩ j with h_s1 | h_s1 <;>
        rcases stdSignM1Z_sign ⟨i2.1 - 4, by omega⟩ j with h_s2 | h_s2
      · rw [h_s1, h_s2]
      · exfalso; rw [h_s1, h_s2] at hj; linarith [ha_sq j, hb_sq j]
      · exfalso; rw [h_s1, h_s2] at hj; linarith [ha_sq j, hb_sq j]
      · rw [h_s1, h_s2]
    have hp1 := stdSign1Z_prod ⟨i1.1, h1⟩
    have hp2 := stdSignM1Z_prod ⟨i2.1 - 4, by omega⟩
    have hpeq : (∏ j : Fin 3, stdSign1Z ⟨i1.1, h1⟩ j) = ∏ j : Fin 3, stdSignM1Z ⟨i2.1 - 4, by omega⟩ j :=
      Finset.prod_congr rfl fun j _ => hs j
    linarith
  · exfalso
    simp only [h1, h2, ↓reduceDIte] at h_eq
    have hs : ∀ j, stdSign1Z ⟨i2.1, h2⟩ j = stdSignM1Z ⟨i1.1 - 4, by omega⟩ j := by
      intro j
      have hj := (congr_fun h_eq j).symm
      rcases stdSign1Z_sign ⟨i2.1, h2⟩ j with h_s1 | h_s1 <;>
        rcases stdSignM1Z_sign ⟨i1.1 - 4, by omega⟩ j with h_s2 | h_s2
      · rw [h_s1, h_s2]
      · exfalso; rw [h_s1, h_s2] at hj; linarith [ha_sq j, hb_sq j]
      · exfalso; rw [h_s1, h_s2] at hj; linarith [ha_sq j, hb_sq j]
      · rw [h_s1, h_s2]
    have hp1 := stdSign1Z_prod ⟨i2.1, h2⟩
    have hp2 := stdSignM1Z_prod ⟨i1.1 - 4, by omega⟩
    have hpeq : (∏ j : Fin 3, stdSign1Z ⟨i2.1, h2⟩ j) = ∏ j : Fin 3, stdSignM1Z ⟨i1.1 - 4, by omega⟩ j :=
      Finset.prod_congr rfl fun j _ => hs j
    linarith
  · simp only [h1, h2, ↓reduceDIte] at h_eq
    have hs : ∀ j, stdSignM1Z ⟨i1.1 - 4, by omega⟩ j = stdSignM1Z ⟨i2.1 - 4, by omega⟩ j := by
      intro j
      exact mul_right_cancel₀ (hb_sq j).ne' (congr_fun h_eq j)
    fin_cases i1 <;> fin_cases i2 <;> simp at h1 h2 ⊢
    all_goals (exfalso; have h0 := hs 0; have h1' := hs 1; have h2' := hs 2; simp [stdSignM1Z] at h0 h1' h2'; linarith)

private lemma frameError_eq_sum_innerZ (X : Points 8) (hU : UnitPoints X) :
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

private lemma sum4_sq_stdSign1Z (u : Fin 3 → ℝ) :
    (∑ k1 : Fin 4, ∑ k2 : Fin 4, (∑ j : Fin 3, stdSign1Z k1 j * stdSign1Z k2 j * u j) ^ 2) =
      4 * ((u 0 + u 1 + u 2) ^ 2 + (u 0 - u 1 - u 2) ^ 2 +
        (-u 0 + u 1 - u 2) ^ 2 + (-u 0 - u 1 + u 2) ^ 2) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, stdSign1Z, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead]
  ring

private lemma sum4_sq_stdSignM1Z (v : Fin 3 → ℝ) :
    (∑ k1 : Fin 4, ∑ k2 : Fin 4, (∑ j : Fin 3, stdSignM1Z k1 j * stdSignM1Z k2 j * v j) ^ 2) =
      4 * ((v 0 + v 1 + v 2) ^ 2 + (v 0 - v 1 - v 2) ^ 2 +
        (-v 0 + v 1 - v 2) ^ 2 + (-v 0 - v 1 + v 2) ^ 2) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, stdSignM1Z, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead]
  ring

private lemma sum4_sq_stdSign1Z_M1Z (q : ℝ) :
    (∑ k1 : Fin 4, ∑ k2 : Fin 4, (q * ∑ j : Fin 3, stdSign1Z k1 j * stdSignM1Z k2 j) ^ 2) =
      48 * q ^ 2 := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, stdSign1Z, stdSignM1Z, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead]
  ring

private lemma sum_fin8_splitZ (f : Fin 8 → ℝ) :
    (∑ k : Fin 8, f k) =
      (∑ k : Fin 4, f ⟨k.1, by omega⟩) + (∑ k : Fin 4, f ⟨k.1 + 4, by omega⟩) := by
  simp [Fin.sum_univ_eight, Fin.sum_univ_four]
  ring

private lemma asZ_exists (q : ℝ) (hq1 : jointQ ≤ q) (hq2 : q ≤ 1 / 3) : ∃ X, AsZ X q := by
  have hq0 : 0 < q := lt_of_lt_of_le jointQ_pos hq1
  have h1m : 0 ≤ 1 - 3 * q ^ 2 - 2 * q := by nlinarith
  have h1p : 0 ≤ 1 - 3 * q ^ 2 + 2 * q := by nlinarith
  let s := Real.sqrt (1 - 3 * q ^ 2 + 2 * q)
  let d := Real.sqrt (1 - 3 * q ^ 2 - 2 * q)
  let a := (s + d) / 2
  let b := (s - d) / 2
  let u : Fin 3 → ℝ := ![(1 - a ^ 2) / 2, (1 - a ^ 2) / 2, a ^ 2]
  let v : Fin 3 → ℝ := ![(1 - b ^ 2) / 2, (1 - b ^ 2) / 2, b ^ 2]
  let X : Points 8 := fun i =>
    if h : i.1 < 4 then
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSign1Z ⟨i.1, h⟩ j * Real.sqrt (u j))
    else
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (fun j => stdSignM1Z ⟨i.1 - 4, by omega⟩ j * Real.sqrt (v j))
  have hab_mul : a * b = q := by
    dsimp [a, b, s, d]
    have hs2 : Real.sqrt (1 - 3 * q ^ 2 + 2 * q) ^ 2 = 1 - 3 * q ^ 2 + 2 * q :=
      Real.sq_sqrt h1p
    have hd2 : Real.sqrt (1 - 3 * q ^ 2 - 2 * q) ^ 2 = 1 - 3 * q ^ 2 - 2 * q :=
      Real.sq_sqrt h1m
    nlinarith
  have hab_sq : a ^ 2 + b ^ 2 = 1 - 3 * q ^ 2 := by
    dsimp [a, b, s, d]
    have hs2 : Real.sqrt (1 - 3 * q ^ 2 + 2 * q) ^ 2 = 1 - 3 * q ^ 2 + 2 * q :=
      Real.sq_sqrt h1p
    have hd2 : Real.sqrt (1 - 3 * q ^ 2 - 2 * q) ^ 2 = 1 - 3 * q ^ 2 - 2 * q :=
      Real.sq_sqrt h1m
    nlinarith
  have hb_pos : 0 < b := by
    have hs_pos : 0 < s := by
      dsimp [s]; exact Real.sqrt_pos.mpr (by nlinarith)
    have ha_pos : 0 < a := by
      dsimp [a]; linarith [Real.sqrt_nonneg (1 - 3 * q ^ 2 - 2 * q)]
    nlinarith
  refine ⟨X, 1, a, b, by dsimp [a, b]; linarith [Real.sqrt_nonneg (1 - 3 * q ^ 2 - 2 * q)],
    hb_pos, hab_mul, hab_sq, (signedGroup_eq_rangeZ u v).symm⟩

private lemma asZ_bound_calc (q a b : ℝ) (hab_mul : a * b = q)
    (hab_sq : a ^ 2 + b ^ 2 = 1 - 3 * q ^ 2) :
    (8 + 4 * ((2 * ((1 - a ^ 2) / 2) - 1) ^ 2 + (2 * ((1 - a ^ 2) / 2) - 1) ^ 2 +
      (2 * a ^ 2 - 1) ^ 2) +
      4 * ((2 * ((1 - b ^ 2) / 2) - 1) ^ 2 + (2 * ((1 - b ^ 2) / 2) - 1) ^ 2 +
      (2 * b ^ 2 - 1) ^ 2) + 96 * q ^ 2 - 64 / 3) / 2 = boundZ q := by
  unfold boundZ
  have h_alg : ((2 * ((1 - a ^ 2) / 2) - 1) ^ 2 + (2 * ((1 - a ^ 2) / 2) - 1) ^ 2 +
      (2 * a ^ 2 - 1) ^ 2) +
      ((2 * ((1 - b ^ 2) / 2) - 1) ^ 2 + (2 * ((1 - b ^ 2) / 2) - 1) ^ 2 +
      (2 * b ^ 2 - 1) ^ 2) =
      6 * (a ^ 2 + b ^ 2) ^ 2 - 12 * (a * b) ^ 2 - 4 * (a ^ 2 + b ^ 2) + 2 := by ring
  rw [hab_sq, hab_mul] at h_alg
  linarith [h_alg]

private noncomputable def stdPtsZ (u v : Fin 3 → ℝ) : Fin 8 → E := fun i =>
  if h : i.1 < 4 then
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSign1Z ⟨i.1, h⟩ j * Real.sqrt (u j))
  else
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSignM1Z ⟨i.1 - 4, by omega⟩ j * Real.sqrt (v j))

private lemma stdPtsZ_dot11 (u v : Fin 3 → ℝ) (hu_pos : ∀ j, 0 < u j) (k1 k2 : Fin 4) :
    ⟪stdPtsZ u v ⟨k1.1, by omega⟩, stdPtsZ u v ⟨k2.1, by omega⟩⟫ =
      ∑ j : Fin 3, stdSign1Z k1 j * stdSign1Z k2 j * u j := by
  have h1 : ∀ k : Fin 4, stdPtsZ u v ⟨k.1, by omega⟩ =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSign1Z k j * Real.sqrt (u j)) := fun k => by
    dsimp [stdPtsZ]; split_ifs with h; rfl; exact absurd k.isLt h
  rw [h1, h1, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, WithLp.equiv_symm_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc (stdSign1Z k2 j * Real.sqrt (u j)) * (stdSign1Z k1 j * Real.sqrt (u j))
      = stdSign1Z k1 j * stdSign1Z k2 j * (Real.sqrt (u j) * Real.sqrt (u j)) := by ring
    _ = stdSign1Z k1 j * stdSign1Z k2 j * u j := by rw [Real.mul_self_sqrt (hu_pos j).le]

private lemma stdPtsZ_dot22 (u v : Fin 3 → ℝ) (hv_pos : ∀ j, 0 < v j) (k1 k2 : Fin 4) :
    ⟪stdPtsZ u v ⟨k1.1 + 4, by omega⟩, stdPtsZ u v ⟨k2.1 + 4, by omega⟩⟫ =
      ∑ j : Fin 3, stdSignM1Z k1 j * stdSignM1Z k2 j * v j := by
  have h2 : ∀ k : Fin 4, stdPtsZ u v ⟨k.1 + 4, by omega⟩ =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSignM1Z k j * Real.sqrt (v j)) := fun k => by
    dsimp [stdPtsZ]; simp
  rw [h2, h2, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, WithLp.equiv_symm_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc (stdSignM1Z k2 j * Real.sqrt (v j)) * (stdSignM1Z k1 j * Real.sqrt (v j))
      = stdSignM1Z k1 j * stdSignM1Z k2 j * (Real.sqrt (v j) * Real.sqrt (v j)) := by ring
    _ = stdSignM1Z k1 j * stdSignM1Z k2 j * v j := by rw [Real.mul_self_sqrt (hv_pos j).le]

private lemma stdPtsZ_dot12 (q : ℝ) (u v : Fin 3 → ℝ)
    (h_uv : ∀ j, Real.sqrt (u j) * Real.sqrt (v j) = q) (k1 k2 : Fin 4) :
    ⟪stdPtsZ u v ⟨k1.1, by omega⟩, stdPtsZ u v ⟨k2.1 + 4, by omega⟩⟫ =
      q * ∑ j : Fin 3, stdSign1Z k1 j * stdSignM1Z k2 j := by
  have h1 : stdPtsZ u v ⟨k1.1, by omega⟩ =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSign1Z k1 j * Real.sqrt (u j)) := by
    dsimp [stdPtsZ]; split_ifs with h; rfl; exact absurd k1.isLt h
  have h2 : stdPtsZ u v ⟨k2.1 + 4, by omega⟩ =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSignM1Z k2 j * Real.sqrt (v j)) := by
    dsimp [stdPtsZ]; simp
  rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, WithLp.equiv_symm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc (stdSignM1Z k2 j * Real.sqrt (v j)) * (stdSign1Z k1 j * Real.sqrt (u j))
      = (Real.sqrt (u j) * Real.sqrt (v j)) * (stdSign1Z k1 j * stdSignM1Z k2 j) := by ring
    _ = q * (stdSign1Z k1 j * stdSignM1Z k2 j) := by rw [h_uv j]

private lemma stdPtsZ_inner_le (q : ℝ) (hq0 : 0 ≤ q) (u v : Fin 3 → ℝ)
    (hu_pos : ∀ j, 0 < u j) (hv_pos : ∀ j, 0 < v j)
    (h_uv : ∀ j, Real.sqrt (u j) * Real.sqrt (v j) = q)
    (hu_sum : (∑ j : Fin 3, u j) = 1) (hv_sum : (∑ j : Fin 3, v j) = 1)
    (hu_ub : ∀ j : Fin 3, u j ≤ (1 + q) / 2) (hv_ub : ∀ j : Fin 3, v j ≤ (1 + q) / 2) :
    (∀ k1 k2 : Fin 8, k1 ≠ k2 → ⟪stdPtsZ u v k1, stdPtsZ u v k2⟫ ≤ q) ∧
      ⟪stdPtsZ u v 0, stdPtsZ u v 4⟫ = q := by
  have hg_11 : ∀ k1 k2 : Fin 4, k1 ≠ k2 →
      ⟪stdPtsZ u v ⟨k1.1, by omega⟩, stdPtsZ u v ⟨k2.1, by omega⟩⟫ ≤ q := by
    intro k1 k2 hne
    rw [stdPtsZ_dot11 u v hu_pos]
    fin_cases k1 <;> fin_cases k2 <;> try exact absurd rfl hne
    all_goals
      simp [stdSign1Z, Fin.sum_univ_three]
      linarith [hu_sum, hu_ub 0, hu_ub 1, hu_ub 2,
        show (∑ j : Fin 3, u j) = u 0 + u 1 + u 2 from Fin.sum_univ_three u]
  have hg_22 : ∀ k1 k2 : Fin 4, k1 ≠ k2 →
      ⟪stdPtsZ u v ⟨k1.1 + 4, by omega⟩, stdPtsZ u v ⟨k2.1 + 4, by omega⟩⟫ ≤ q := by
    intro k1 k2 hne
    rw [stdPtsZ_dot22 u v hv_pos]
    fin_cases k1 <;> fin_cases k2 <;> try exact absurd rfl hne
    all_goals
      simp [stdSignM1Z, Fin.sum_univ_three]
      linarith [hv_sum, hv_ub 0, hv_ub 1, hv_ub 2,
        show (∑ j : Fin 3, v j) = v 0 + v 1 + v 2 from Fin.sum_univ_three v]
  have hg_12 : ∀ k1 k2 : Fin 4,
      ⟪stdPtsZ u v ⟨k1.1, by omega⟩, stdPtsZ u v ⟨k2.1 + 4, by omega⟩⟫ ≤ q := by
    intro k1 k2
    rw [stdPtsZ_dot12 q u v h_uv]
    let s : Fin 3 → ℝ := fun j => stdSign1Z k1 j * stdSignM1Z k2 j
    have hs : ∀ j, s j = 1 ∨ s j = -1 := fun j => by
      rcases stdSign1Z_sign k1 j with h1 | h1 <;> rcases stdSignM1Z_sign k2 j with h2 | h2 <;>
        simp [s, h1, h2]
    have hprod : s 0 * s 1 * s 2 = -1 := by
      have hp : (∏ j : Fin 3, s j) = -1 := by
        dsimp [s]; rw [Finset.prod_mul_distrib, stdSign1Z_prod, stdSignM1Z_prod]; ring
      simpa [Fin.prod_univ_three] using hp
    have hsum_le : (∑ j : Fin 3, stdSign1Z k1 j * stdSignM1Z k2 j) ≤ 1 := by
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
    calc q * ∑ j : Fin 3, stdSign1Z k1 j * stdSignM1Z k2 j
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
  · change ⟪stdPtsZ u v ⟨(0 : Fin 4).1, by omega⟩, stdPtsZ u v ⟨(0 : Fin 4).1 + 4, by omega⟩⟫ = q
    rw [stdPtsZ_dot12 q u v h_uv 0 0]
    simp [stdSign1Z, stdSignM1Z, Fin.sum_univ_three]

private lemma stdPtsZ_sum_sq (q : ℝ) (u v : Fin 3 → ℝ)
    (hu_pos : ∀ j, 0 < u j) (hv_pos : ∀ j, 0 < v j)
    (h_uv : ∀ j, Real.sqrt (u j) * Real.sqrt (v j) = q)
    (hu_sum : (∑ j : Fin 3, u j) = 1) (hv_sum : (∑ j : Fin 3, v j) = 1) :
    (∑ k1 : Fin 8, ∑ k2 : Fin 8, ⟪stdPtsZ u v k1, stdPtsZ u v k2⟫ ^ 2) =
      8 + 4 * ((2 * u 0 - 1) ^ 2 + (2 * u 1 - 1) ^ 2 + (2 * u 2 - 1) ^ 2) +
        4 * ((2 * v 0 - 1) ^ 2 + (2 * v 1 - 1) ^ 2 + (2 * v 2 - 1) ^ 2) + 96 * q ^ 2 := by
  have h_s11 : (∑ k1 : Fin 4, ∑ k2 : Fin 4,
      ⟪stdPtsZ u v ⟨k1.1, by omega⟩, stdPtsZ u v ⟨k2.1, by omega⟩⟫ ^ 2) =
      4 + 4 * ((2 * u 0 - 1) ^ 2 + (2 * u 1 - 1) ^ 2 + (2 * u 2 - 1) ^ 2) := by
    simp_rw [stdPtsZ_dot11 u v hu_pos]
    rw [sum4_sq_stdSign1Z]
    have hs : u 0 + u 1 + u 2 = 1 := by rw [← Fin.sum_univ_three]; exact hu_sum
    have h_alg : 4 * ((u 0 + u 1 + u 2) ^ 2 + (u 0 - u 1 - u 2) ^ 2 +
        (-u 0 + u 1 - u 2) ^ 2 + (-u 0 - u 1 + u 2) ^ 2) =
        4 * (u 0 + u 1 + u 2) ^ 2 + 4 * ((2 * u 0 - (u 0 + u 1 + u 2)) ^ 2 +
          (2 * u 1 - (u 0 + u 1 + u 2)) ^ 2 + (2 * u 2 - (u 0 + u 1 + u 2)) ^ 2) := by ring
    rw [h_alg, hs]; ring
  have h_s22 : (∑ k1 : Fin 4, ∑ k2 : Fin 4,
      ⟪stdPtsZ u v ⟨k1.1 + 4, by omega⟩, stdPtsZ u v ⟨k2.1 + 4, by omega⟩⟫ ^ 2) =
      4 + 4 * ((2 * v 0 - 1) ^ 2 + (2 * v 1 - 1) ^ 2 + (2 * v 2 - 1) ^ 2) := by
    simp_rw [stdPtsZ_dot22 u v hv_pos]
    rw [sum4_sq_stdSignM1Z]
    have hs : v 0 + v 1 + v 2 = 1 := by rw [← Fin.sum_univ_three]; exact hv_sum
    have h_alg : 4 * ((v 0 + v 1 + v 2) ^ 2 + (v 0 - v 1 - v 2) ^ 2 +
        (-v 0 + v 1 - v 2) ^ 2 + (-v 0 - v 1 + v 2) ^ 2) =
        4 * (v 0 + v 1 + v 2) ^ 2 + 4 * ((2 * v 0 - (v 0 + v 1 + v 2)) ^ 2 +
          (2 * v 1 - (v 0 + v 1 + v 2)) ^ 2 + (2 * v 2 - (v 0 + v 1 + v 2)) ^ 2) := by ring
    rw [h_alg, hs]; ring
  have h_s12 : (∑ k1 : Fin 4, ∑ k2 : Fin 4,
      ⟪stdPtsZ u v ⟨k1.1, by omega⟩, stdPtsZ u v ⟨k2.1 + 4, by omega⟩⟫ ^ 2) = 48 * q ^ 2 := by
    simp_rw [stdPtsZ_dot12 q u v h_uv]
    exact sum4_sq_stdSign1Z_M1Z q
  have h_s21 : (∑ k1 : Fin 4, ∑ k2 : Fin 4,
      ⟪stdPtsZ u v ⟨k1.1 + 4, by omega⟩, stdPtsZ u v ⟨k2.1, by omega⟩⟫ ^ 2) = 48 * q ^ 2 := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun k1 _ =>
      by rw [real_inner_comm]).trans h_s12
  rw [sum_fin8_splitZ]
  simp_rw [sum_fin8_splitZ, Finset.sum_add_distrib]
  rw [h_s11, h_s12, h_s21, h_s22]
  ring

private lemma asZ_props (q : ℝ) (hq1 : jointQ ≤ q) (hq2 : q ≤ 1 / 3)
    (X : Points 8) (hX : AsZ X q) :
    blockDomain X q ∧ MaxEq X q ∧ frameError X / 2 = boundZ q := by
      have hq0 : 0 < q := lt_of_lt_of_le jointQ_pos hq1
      rcases hX with ⟨Q, a, b, hba, hb_pos, hab_mul, hab_sq, hrange⟩
      have ha_pos : 0 < a := lt_of_lt_of_le hb_pos hba
      have ha2_lt1 : a ^ 2 < 1 := by nlinarith [sq_pos_of_pos hb_pos, sq_pos_of_pos hq0]
      have hb2_lt1 : b ^ 2 < 1 := by nlinarith [sq_pos_of_pos ha_pos, sq_pos_of_pos hq0]
      let u : Fin 3 → ℝ := ![(1 - a ^ 2) / 2, (1 - a ^ 2) / 2, a ^ 2]
      let v : Fin 3 → ℝ := ![(1 - b ^ 2) / 2, (1 - b ^ 2) / 2, b ^ 2]
      have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
      have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb_pos
      have hu_pos : ∀ j : Fin 3, 0 < u j := by
        intro j; fin_cases j <;> dsimp [u] <;> linarith
      have hv_pos : ∀ j : Fin 3, 0 < v j := by
        intro j; fin_cases j <;> dsimp [v] <;> linarith
      have hu_sum : (∑ j : Fin 3, u j) = 1 := by
        rw [Fin.sum_univ_three]; simp [u]
      have hv_sum : (∑ j : Fin 3, v j) = 1 := by
        rw [Fin.sum_univ_three]; simp [v]
      have ha2_ub : a ^ 2 ≤ (1 + q) / 2 := by
        let t := (1 + q) / 2
        have hb2_le : b ^ 2 ≤ a ^ 2 := by nlinarith
        have hpoly : 0 ≤ (t - a ^ 2) * (t - b ^ 2) := by
          have hp := jointQ_poly_ge q hq1
          have h_id : (t - a ^ 2) * (t - b ^ 2) = t ^ 2 - (a ^ 2 + b ^ 2) * t + (a * b) ^ 2 := by
            ring
          rw [h_id, hab_sq, hab_mul]
          dsimp [t]
          nlinarith
        have hmid : 0 ≤ (t - a ^ 2) + (t - b ^ 2) := by
          have : a ^ 2 + b ^ 2 ≤ 2 * t := by rw [hab_sq]; dsimp [t]; nlinarith
          linarith
        change a ^ 2 ≤ t
        nlinarith
      have hb2_ub : b ^ 2 ≤ (1 + q) / 2 := by
        have : b ^ 2 ≤ a ^ 2 := by nlinarith
        linarith
      have hu_ub : ∀ j : Fin 3, u j ≤ (1 + q) / 2 := by
        intro j; fin_cases j <;> dsimp [u] <;> linarith
      have hv_ub : ∀ j : Fin 3, v j ≤ (1 + q) / 2 := by
        intro j; fin_cases j <;> dsimp [v] <;> linarith
      let g : Fin 8 → E := stdPtsZ u v
      have hg_range : Set.range (fun i => Q (X i)) = Set.range g := by
        rw [hrange, signedGroup_eq_rangeZ u v]; rfl
      have hg_inj : Function.Injective g := by
        intro i1 i2 h_eq
        apply signedGroup_injZ u v hu_pos hv_pos
        ext j
        have hj := congr_fun (congr_arg (fun x : E => (x : Fin 3 → ℝ)) h_eq) j
        by_cases h1 : i1.1 < 4 <;> by_cases h2 : i2.1 < 4
        · simpa [g, stdPtsZ, h1, h2] using hj
        · simpa [g, stdPtsZ, h1, h2] using hj
        · simpa [g, stdPtsZ, h1, h2] using hj
        · simpa [g, stdPtsZ, h1, h2] using hj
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
        have h1 : Q (X (e (e.symm i1))) = Q (X (e (e.symm i2))) := by simp [h_eq]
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
          · simp only [g, stdPtsZ, hk, ↓reduceDIte, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, mul_pow]
            have hsq : ∀ j, stdSign1Z ⟨(e.symm i).1, hk⟩ j ^ 2 * Real.sqrt (u j) ^ 2 = u j := by
              intro j
              rcases stdSign1Z_sign ⟨(e.symm i).1, hk⟩ j with hs | hs <;>
                simp [hs, Real.sq_sqrt (hu_pos j).le]
            simp_rw [hsq]
            exact hu_sum
          · simp only [g, stdPtsZ, hk, ↓reduceDIte, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, mul_pow]
            have hsq : ∀ j, stdSignM1Z ⟨(e.symm i).1 - 4, by omega⟩ j ^ 2 * Real.sqrt (v j) ^ 2 = v j := by
              intro j
              rcases stdSignM1Z_sign ⟨(e.symm i).1 - 4, by omega⟩ j with hs | hs <;>
                simp [hs, Real.sq_sqrt (hv_pos j).le]
            simp_rw [hsq]
            exact hv_sum
        nlinarith [norm_nonneg (g (e.symm i))]
      have hsum1 : (∑ k : Fin 4, g ⟨k.1, by omega⟩) = 0 := by
        ext j; fin_cases j <;> simp [g, stdPtsZ, stdSign1Z, Fin.sum_univ_four]
      have hsum2 : (∑ k : Fin 4, g ⟨k.1 + 4, by omega⟩) = 0 := by
        ext j; fin_cases j <;> simp [g, stdPtsZ, stdSignM1Z, Fin.sum_univ_four]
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
      have huv_prod : Real.sqrt ((1 - a ^ 2) / 2) * Real.sqrt ((1 - b ^ 2) / 2) = q := by
        have h1 : (1 - a ^ 2) / 2 * ((1 - b ^ 2) / 2) = q ^ 2 := by
          have h_id : (1 - a ^ 2) / 2 * ((1 - b ^ 2) / 2) = (1 - (a ^ 2 + b ^ 2) + (a * b) ^ 2) / 4 := by ring
          rw [h_id, hab_sq, hab_mul]; ring
        rw [← Real.sqrt_mul (by nlinarith), h1, Real.sqrt_sq hq0.le]
      have huv_2 : Real.sqrt (a ^ 2) * Real.sqrt (b ^ 2) = q := by
        rw [Real.sqrt_sq ha_pos.le, Real.sqrt_sq hb_pos.le, hab_mul]
      have h_uv : ∀ j, Real.sqrt (u j) * Real.sqrt (v j) = q := by
        intro j; fin_cases j
        · exact huv_prod
        · exact huv_prod
        · exact huv_2
      obtain ⟨hg_inner, hg_04⟩ :=
        stdPtsZ_inner_le q hq0.le u v hu_pos hv_pos h_uv hu_sum hv_sum hu_ub hv_ub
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
      rw [frameError_eq_sum_innerZ X hU]
      have hsum_inner : (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫ ^ 2) =
          ∑ k1 : Fin 8, ∑ k2 : Fin 8, ⟪g k1, g k2⟫ ^ 2 := by
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun k1 _ => ?_
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun k2 _ => ?_
        rw [← Q.inner_map_map, he, he]
      rw [hsum_inner, stdPtsZ_sum_sq q u v hu_pos hv_pos h_uv hu_sum hv_sum]
      have hu_val : u 0 = (1 - a ^ 2) / 2 ∧ u 1 = (1 - a ^ 2) / 2 ∧ u 2 = a ^ 2 := ⟨rfl, rfl, rfl⟩
      have hv_val : v 0 = (1 - b ^ 2) / 2 ∧ v 1 = (1 - b ^ 2) / 2 ∧ v 2 = b ^ 2 := ⟨rfl, rfl, rfl⟩
      rw [hu_val.1, hu_val.2.1, hu_val.2.2, hv_val.1, hv_val.2.1, hv_val.2.2]
      exact asZ_bound_calc q a b hab_mul hab_sq

private def rotCycle : O :=
  { toFun := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x 1, x 2, x 0]
    invFun := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x 2, x 0, x 1]
    left_inv := fun x => by ext j; fin_cases j <;> rfl
    right_inv := fun x => by ext j; fin_cases j <;> rfl
    map_add' := fun x y => by ext j; fin_cases j <;> simp
    map_smul' := fun c x => by ext j; fin_cases j <;> simp
    norm_map' := fun x => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
      ring }

private lemma rotCycle_symm_coord (v : E) (j : Fin 3) :
    (rotCycle.symm v) j = ![v 2, v 0, v 1] j := by
  fin_cases j <;> rfl

private lemma asD_to_asZ_jointQ (X : Points 8) (hX : AsD X jointQ) : AsZ X jointQ := by
  rcases hX with ⟨Q, a, ha0, ha12, ha_le, ha_mul, hrange⟩
  have hq := jointQ_sq_eq
  have hq0 := jointQ_pos
  have ha_diff : (a 1 - a 2) ^ 2 = 0 := by
    have h1 : (a 1 - a 2) ^ 2 = (a 1 + a 2) ^ 2 - 4 * (a 1 * a 2) := by ring
    rw [h1, ha12, ha0, ha_mul]
    have h12q : 0 < 1 + 2 * jointQ := by linarith
    field_simp
    nlinarith [hq]
  have ha1_eq_2 : a 1 = a 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp ha_diff)
  have ha1_val : a 1 = (1 - a 0) / 2 := by linarith
  have ha2_val : a 2 = (1 - a 0) / 2 := by linarith
  let aZ := Real.sqrt (a 0)
  let bZ := Real.sqrt (jointQ ^ 2 / a 0)
  have ha0_pos : 0 < a 0 := by rw [ha0]; linarith
  have haZ_sq : aZ ^ 2 = a 0 := Real.sq_sqrt ha0_pos.le
  have hbZ_sq : bZ ^ 2 = jointQ ^ 2 / a 0 := Real.sq_sqrt (by positivity)
  have hbZ_pos : 0 < bZ := Real.sqrt_pos.mpr (by positivity)
  have habZ_mul : aZ * bZ = jointQ := by
    dsimp [aZ, bZ]
    rw [← Real.sqrt_mul ha0_pos.le, mul_div_cancel₀ _ ha0_pos.ne', Real.sqrt_sq hq0.le]
  have habZ_sq : aZ ^ 2 + bZ ^ 2 = 1 - 3 * jointQ ^ 2 := by
    rw [haZ_sq, hbZ_sq, ha0]
    have h1q : 1 + jointQ ≠ 0 := by linarith
    field_simp
    nlinarith [hq]
  have hbaZ : aZ ≥ bZ := by
    have : bZ ^ 2 ≤ aZ ^ 2 := by
      rw [haZ_sq, hbZ_sq, ha0, div_le_iff₀ (by linarith)]
      nlinarith [hq]
    nlinarith [Real.sqrt_nonneg (a 0), hbZ_pos]
  have h1mq : 1 - jointQ ≠ 0 := by
    have h17 : Real.sqrt 17 < 13 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hlt : jointQ < 1 / 3 := by unfold jointQ; linarith
    linarith
  have hb1 : jointQ ^ 2 / a 1 = (1 - jointQ ^ 2 / a 0) / 2 := by
    have ha1_sim : a 1 = (1 - jointQ) / 4 := by linarith
    rw [ha1_sim, ha0]
    have h1q : 1 + jointQ ≠ 0 := by linarith
    field_simp; nlinarith [hq]
  have hb2 : jointQ ^ 2 / a 2 = (1 - jointQ ^ 2 / a 0) / 2 := by
    have ha2_sim : a 2 = (1 - jointQ) / 4 := by linarith
    rw [ha2_sim, ha0]
    have h1q : 1 + jointQ ≠ 0 := by linarith
    field_simp; nlinarith [hq]
  refine ⟨Q.trans rotCycle, aZ, bZ, hbaZ, hbZ_pos, habZ_mul, habZ_sq, ?_⟩
  have h_range_map : Set.range (fun i => (Q.trans rotCycle) (X i)) = rotCycle '' Set.range (fun i => Q (X i)) := by
    ext y; simp [LinearIsometryEquiv.trans_apply]
  rw [h_range_map, hrange, Set.image_union]
  congr 1
  · ext y
    simp only [Set.mem_image, signedGroup, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨ε, hε, hprod, hx⟩, rfl⟩
      refine ⟨![ε 1, ε 2, ε 0], fun j => by fin_cases j <;> exact hε _, ?_, ?_⟩
      · have hp : ![ε 1, ε 2, ε 0] 0 * ![ε 1, ε 2, ε 0] 1 * ![ε 1, ε 2, ε 0] 2 = ε 0 * ε 1 * ε 2 := by
          simp; ring
        rw [Fin.prod_univ_three] at hprod ⊢; rw [hp]; exact hprod
      · intro j; fin_cases j
        · simp [rotCycle, hx, aZ, haZ_sq, ha1_val]
        · simp [rotCycle, hx, aZ, haZ_sq, ha2_val]
        · simp [rotCycle, hx, aZ, haZ_sq]
    · rintro ⟨ε, hε, hprod, hy⟩
      refine ⟨rotCycle.symm y, ⟨![ε 2, ε 0, ε 1], fun j => by fin_cases j <;> exact hε _, ?_, ?_⟩,
        rotCycle.apply_symm_apply y⟩
      · have hp : ![ε 2, ε 0, ε 1] 0 * ![ε 2, ε 0, ε 1] 1 * ![ε 2, ε 0, ε 1] 2 = ε 0 * ε 1 * ε 2 := by
          simp; ring
        rw [Fin.prod_univ_three] at hprod ⊢; rw [hp]; exact hprod
      · intro j; rw [rotCycle_symm_coord]; fin_cases j
        · simp [hy 2, aZ, haZ_sq]
        · simp [hy 0, aZ, haZ_sq, ha1_val]
        · simp [hy 1, aZ, haZ_sq, ha2_val]
  · ext y
    simp only [Set.mem_image, signedGroup, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨ε, hε, hprod, hx⟩, rfl⟩
      refine ⟨![ε 1, ε 2, ε 0], fun j => by fin_cases j <;> exact hε _, ?_, ?_⟩
      · have hp : ![ε 1, ε 2, ε 0] 0 * ![ε 1, ε 2, ε 0] 1 * ![ε 1, ε 2, ε 0] 2 = ε 0 * ε 1 * ε 2 := by
          simp; ring
        rw [Fin.prod_univ_three] at hprod ⊢; rw [hp]; exact hprod
      · intro j; fin_cases j
        · simp [rotCycle, hx, bZ, hbZ_sq, hb1]
        · simp [rotCycle, hx, bZ, hbZ_sq, hb2]
        · simp [rotCycle, hx, bZ, hbZ_sq]
    · rintro ⟨ε, hε, hprod, hy⟩
      refine ⟨rotCycle.symm y, ⟨![ε 2, ε 0, ε 1], fun j => by fin_cases j <;> exact hε _, ?_, ?_⟩,
        rotCycle.apply_symm_apply y⟩
      · have hp : ![ε 2, ε 0, ε 1] 0 * ![ε 2, ε 0, ε 1] 1 * ![ε 2, ε 0, ε 1] 2 = ε 0 * ε 1 * ε 2 := by
          simp; ring
        rw [Fin.prod_univ_three] at hprod ⊢; rw [hp]; exact hprod
      · intro j; rw [rotCycle_symm_coord]; fin_cases j
        · simp [hy 2, bZ, hbZ_sq]
        · simp [hy 0, bZ, hbZ_sq, hb1]
        · simp [hy 1, bZ, hbZ_sq, hb2]

private lemma asZ_to_asD_jointQ (X : Points 8) (hX : AsZ X jointQ) : AsD X jointQ := by
  rcases hX with ⟨Q, a, b, hba, hb_pos, hab_mul, hab_sq, hrange⟩
  have hq := jointQ_sq_eq
  have hq0 := jointQ_pos
  have h1mq : 1 - jointQ ≠ 0 := by
    have h17 : Real.sqrt 17 < 13 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hlt : jointQ < 1 / 3 := by unfold jointQ; linarith
    linarith
  have ha2_eq : a ^ 2 = (1 + jointQ) / 2 := by
    have h1 : (a ^ 2 - (1 + jointQ) / 2) * (b ^ 2 - (1 + jointQ) / 2) = 0 := by
      have h_id : (a ^ 2 - (1 + jointQ) / 2) * (b ^ 2 - (1 + jointQ) / 2) =
          ((1 + jointQ) / 2) ^ 2 - (a ^ 2 + b ^ 2) * ((1 + jointQ) / 2) + (a * b) ^ 2 := by ring
      rw [h_id, hab_sq, hab_mul]
      nlinarith [hq]
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · have : b ^ 2 ≤ a ^ 2 := by nlinarith
      have : a ^ 2 + b ^ 2 = 1 - 3 * jointQ ^ 2 := hab_sq
      nlinarith [hq]
  have hb2_eq : b ^ 2 = jointQ ^ 2 / ((1 + jointQ) / 2) := by
    have ha_pos : 0 < a := lt_of_lt_of_le hb_pos hba
    have : a ^ 2 * b ^ 2 = jointQ ^ 2 := by rw [← mul_pow, hab_mul]
    rw [ha2_eq] at this
    field_simp [show (1 + jointQ) / 2 ≠ 0 by linarith]
    linarith
  let aD : Fin 3 → ℝ := ![(1 + jointQ) / 2, (1 - jointQ) / 4, (1 - jointQ) / 4]
  have ha1_eq : (1 - a ^ 2) / 2 = (1 - jointQ) / 4 := by rw [ha2_eq]; ring
  have hb1_eq : jointQ ^ 2 / ((1 - jointQ) / 4) = (1 - b ^ 2) / 2 := by
    rw [hb2_eq]
    have h1q : 1 + jointQ ≠ 0 := by linarith
    field_simp; nlinarith [hq]
  refine ⟨Q.trans rotCycle.symm, aD, rfl, by simp [aD]; ring, by simp [aD], ?_, ?_⟩
  · simp [aD]
    have h12q : 0 < 1 + 2 * jointQ := by linarith
    field_simp
    linear_combination (-6 * jointQ - 2) * hq
  · have h_range_map : Set.range (fun i => (Q.trans rotCycle.symm) (X i)) =
        rotCycle.symm '' Set.range (fun i => Q (X i)) := by
      ext y; simp [LinearIsometryEquiv.trans_apply]
    rw [h_range_map, hrange, Set.image_union]
    congr 1
    · ext y
      simp only [Set.mem_image, signedGroup, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨ε, hε, hprod, hx⟩, rfl⟩
        refine ⟨![ε 2, ε 0, ε 1], fun j => by fin_cases j <;> exact hε _, ?_, ?_⟩
        · have hp : ![ε 2, ε 0, ε 1] 0 * ![ε 2, ε 0, ε 1] 1 * ![ε 2, ε 0, ε 1] 2 = ε 0 * ε 1 * ε 2 := by
            simp; ring
          rw [Fin.prod_univ_three] at hprod ⊢; rw [hp]; exact hprod
        · intro j; rw [rotCycle_symm_coord]; fin_cases j
          · simp [hx 2, aD, ha2_eq]
          · simp [hx 0, aD, ha1_eq]
          · simp [hx 1, aD, ha1_eq]
      · rintro ⟨ε, hε, hprod, hy⟩
        refine ⟨rotCycle y, ⟨![ε 1, ε 2, ε 0], fun j => by fin_cases j <;> exact hε _, ?_, ?_⟩,
          rotCycle.symm_apply_apply y⟩
        · have hp : ![ε 1, ε 2, ε 0] 0 * ![ε 1, ε 2, ε 0] 1 * ![ε 1, ε 2, ε 0] 2 = ε 0 * ε 1 * ε 2 := by
            simp; ring
          rw [Fin.prod_univ_three] at hprod ⊢; rw [hp]; exact hprod
        · intro j; fin_cases j
          · simp [rotCycle, hy, aD, ha1_eq]
          · simp [rotCycle, hy, aD, ha1_eq]
          · simp [rotCycle, hy, aD, ha2_eq]
    · ext y
      simp only [Set.mem_image, signedGroup, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨ε, hε, hprod, hx⟩, rfl⟩
        refine ⟨![ε 2, ε 0, ε 1], fun j => by fin_cases j <;> exact hε _, ?_, ?_⟩
        · have hp : ![ε 2, ε 0, ε 1] 0 * ![ε 2, ε 0, ε 1] 1 * ![ε 2, ε 0, ε 1] 2 = ε 0 * ε 1 * ε 2 := by
            simp; ring
          rw [Fin.prod_univ_three] at hprod ⊢; rw [hp]; exact hprod
        · intro j; rw [rotCycle_symm_coord]; fin_cases j
          · simp [hx 2, aD, hb2_eq]
          · simp [hx 0, aD, hb1_eq]
          · simp [hx 1, aD, hb1_eq]
      · rintro ⟨ε, hε, hprod, hy⟩
        refine ⟨rotCycle y, ⟨![ε 1, ε 2, ε 0], fun j => by fin_cases j <;> exact hε _, ?_, ?_⟩,
          rotCycle.symm_apply_apply y⟩
        · have hp : ![ε 1, ε 2, ε 0] 0 * ![ε 1, ε 2, ε 0] 1 * ![ε 1, ε 2, ε 0] 2 = ε 0 * ε 1 * ε 2 := by
            simp; ring
          rw [Fin.prod_univ_three] at hprod ⊢; rw [hp]; exact hprod
        · intro j; fin_cases j
          · simp [rotCycle, hy, aD, hb1_eq]
          · simp [rotCycle, hy, aD, hb1_eq]
          · simp [rotCycle, hy, aD, hb2_eq]

private lemma asD_iff_asZ_jointQ (X : Points 8) : AsD X jointQ ↔ AsZ X jointQ :=
  ⟨asD_to_asZ_jointQ X, asZ_to_asD_jointQ X⟩

theorem verifiedM351 : M351 := by
  exact ⟨fun q hq1 hq2 => ⟨asZ_exists q hq1 hq2, asZ_props q hq1 hq2⟩, asD_iff_asZ_jointQ⟩

end Sphere.Proofs
