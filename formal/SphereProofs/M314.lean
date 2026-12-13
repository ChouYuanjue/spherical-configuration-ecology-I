import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private lemma design7_injective (X : Points 7) (hX : design7 X) : Function.Injective X := by
  obtain ⟨hU, hCent, hM⟩ := hX
  intro i j hij
  by_contra hne
  let v := X i
  have hv_norm : ‖v‖ ^ 2 = 1 := by
    have := hU i
    rw [this]; norm_num
  have hsum_sq : (∑ k : Fin 7, ⟪X k, v⟫ ^ 2) = 7 / 3 := by
    have h1 : ∀ k : Fin 7, ⟪X k, v⟫ ^ 2 = ∑ a : Fin 3, ∑ b : Fin 3,
        (v a * v b) * (X k a * X k b) := by
      intro k
      simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hswap : (∑ a : Fin 3, ∑ k : Fin 7, ∑ b : Fin 3, v a * v b * (X k a * X k b)) =
        ∑ a : Fin 3, ∑ b : Fin 3, v a * v b * ∑ k : Fin 7, X k a * X k b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
    rw [hswap]
    simp only [hM, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hnorm : (∑ a : Fin 3, v a * v a * ((7 : ℝ) / 3)) = 7 / 3 := by
      rw [← Finset.sum_mul]
      have hv2 : (∑ a : Fin 3, v a * v a) = 1 := by
        rw [EuclideanSpace.norm_sq_eq] at hv_norm
        simpa [Real.norm_eq_abs, sq_abs, sq] using hv_norm
      rw [hv2, one_mul]
    exact hnorm
  have hsum_lin : (∑ k : Fin 7, ⟪X k, v⟫) = 0 := by
    rw [← sum_inner, hCent, inner_zero_left]
  let S := Finset.univ.filter (fun k : Fin 7 => k ≠ i ∧ k ≠ j)
  have hS_card : S.card = 5 := by
    have h_univ : Finset.univ = insert i (insert j S) := by
      ext k; simp [S]; tauto
    have hiS : i ∉ insert j S := by simp [S, hne]
    have hjS : j ∉ S := by simp [S]
    have h7 : (Finset.univ : Finset (Fin 7)).card = 7 := Fintype.card_fin 7
    rw [h_univ, Finset.card_insert_of_notMem hiS, Finset.card_insert_of_notMem hjS] at h7
    omega
  have hi_val : ⟪X i, v⟫ = 1 := by
    change ⟪X i, X i⟫ = 1
    rw [real_inner_self_eq_norm_sq, hU i]; norm_num
  have hj_val : ⟪X j, v⟫ = 1 := by
    change ⟪X j, X i⟫ = 1
    rw [← hij, real_inner_self_eq_norm_sq, hU i]; norm_num
  have hS_lin : (∑ k ∈ S, ⟪X k, v⟫) = -2 := by
    have h_split : (∑ k : Fin 7, ⟪X k, v⟫) = ⟪X i, v⟫ + ⟪X j, v⟫ + ∑ k ∈ S, ⟪X k, v⟫ := by
      have h_univ : Finset.univ = insert i (insert j S) := by
        ext k; simp [S]; tauto
      have hiS : i ∉ insert j S := by simp [S, hne]
      have hjS : j ∉ S := by simp [S]
      rw [h_univ, Finset.sum_insert hiS, Finset.sum_insert hjS, add_assoc]
    linarith
  have hS_sq : (∑ k ∈ S, ⟪X k, v⟫ ^ 2) ≥ 4 / 5 := by
    have hcs : (∑ k ∈ S, ⟪X k, v⟫) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, ⟪X k, v⟫ ^ 2 := by
      have hnn : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, (⟪X a, v⟫ - ⟪X b, v⟫) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hid : (∑ a ∈ S, ∑ b ∈ S, (⟪X a, v⟫ - ⟪X b, v⟫) ^ 2) =
          2 * ((S.card : ℝ) * ∑ k ∈ S, ⟪X k, v⟫ ^ 2 - (∑ k ∈ S, ⟪X k, v⟫) ^ 2) := by
        have h1 : ∀ a ∈ S, (∑ b ∈ S, (⟪X a, v⟫ - ⟪X b, v⟫) ^ 2) =
            (S.card : ℝ) * ⟪X a, v⟫ ^ 2 - 2 * ⟪X a, v⟫ * ∑ b ∈ S, ⟪X b, v⟫ + ∑ b ∈ S, ⟪X b, v⟫ ^ 2 := by
          intro a _
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul]
          have hm : (∑ b ∈ S, 2 * ⟪X a, v⟫ * ⟪X b, v⟫) = 2 * ⟪X a, v⟫ * ∑ b ∈ S, ⟪X b, v⟫ := by
            rw [Finset.mul_sum]
          rw [hm]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
        have hs1 : (∑ a ∈ S, (S.card : ℝ) * ⟪X a, v⟫ ^ 2) = (S.card : ℝ) * ∑ a ∈ S, ⟪X a, v⟫ ^ 2 := by
          rw [Finset.mul_sum]
        have hs2 : (∑ a ∈ S, 2 * ⟪X a, v⟫ * ∑ b ∈ S, ⟪X b, v⟫) = 2 * (∑ k ∈ S, ⟪X k, v⟫) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
        rw [hs1, hs2]; ring
      linarith
    rw [hS_lin, hS_card] at hcs
    norm_num at hcs
    linarith
  have h_split_sq : (∑ k : Fin 7, ⟪X k, v⟫ ^ 2) =
      ⟪X i, v⟫ ^ 2 + ⟪X j, v⟫ ^ 2 + ∑ k ∈ S, ⟪X k, v⟫ ^ 2 := by
    have h_univ : Finset.univ = insert i (insert j S) := by
      ext k; simp [S]; tauto
    have hiS : i ∉ insert j S := by simp [S, hne]
    have hjS : j ∉ S := by simp [S]
    rw [h_univ, Finset.sum_insert hiS, Finset.sum_insert hjS, add_assoc]
  rw [hsum_sq, hi_val, hj_val] at h_split_sq
  norm_num at h_split_sq
  linarith

private lemma cubeNorm_eq_sum_tensor (X : Points 7) :
    cubeNorm X = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (∑ i : Fin 7, X i a * X i b * X i c) ^ 2 := by
  unfold cubeNorm dGram
  have hcube : ∀ i j : Fin 7, ⟪X i, X j⟫ ^ 3 =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (X i a * X i b * X i c) * (X j a * X j b * X j c) := by
    intro i j
    simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      pow_three, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  simp_rw [hcube]
  trans ∑ a : Fin 3, ∑ i : Fin 7, ∑ j : Fin 7, ∑ b : Fin 3, ∑ c : Fin 3,
      (X i a * X i b * X i c) * (X j a * X j b * X j c)
  · exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  refine Finset.sum_congr rfl fun a _ => ?_
  trans ∑ b : Fin 3, ∑ i : Fin 7, ∑ j : Fin 7, ∑ c : Fin 3,
      (X i a * X i b * X i c) * (X j a * X j b * X j c)
  · exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  refine Finset.sum_congr rfl fun b _ => ?_
  trans ∑ c : Fin 3, ∑ i : Fin 7, ∑ j : Fin 7,
      (X i a * X i b * X i c) * (X j a * X j b * X j c)
  · exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]

private lemma halfHeights_poly (z : Fin 3 → ℝ)
    (hz1 : (∑ i : Fin 3, z i) = -1 / 2) (hz2 : (∑ i : Fin 3, z i ^ 2) = 2 / 3) :
    let p := ∏ i : Fin 3, z i
    5 / 2 * (1 + 2 * ∑ i : Fin 3, z i ^ 3) ^ 2 +
      6 * ∑ i : Fin 3, (1 - z i ^ 2) ^ 2 * (3 * z i ^ 2 + z i - 5 / 24) =
      144 * p ^ 2 + 20 * p + 149 / 144 := by
  intro p
  rw [Fin.sum_univ_three] at hz1 hz2
  have hz_prod : z 0 * z 1 + z 0 * z 2 + z 1 * z 2 = -5 / 24 := by
    have h1 : (z 0 + z 1 + z 2) ^ 2 = 1 / 4 := by rw [hz1]; norm_num
    linarith [show (z 0 + z 1 + z 2) ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + 2 * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) by ring]
  have hp_eq : p = z 0 * z 1 * z 2 := by dsimp [p]; rw [Fin.prod_univ_three]
  have hz3 : ∀ i : Fin 3, z i ^ 3 = -z i ^ 2 / 2 + 5 * z i / 24 + p := by
    intro i
    have hvieta : (z i - z 0) * (z i - z 1) * (z i - z 2) = 0 := by
      fin_cases i
      · change (z 0 - z 0) * (z 0 - z 1) * (z 0 - z 2) = 0; ring
      · change (z 1 - z 0) * (z 1 - z 1) * (z 1 - z 2) = 0; ring
      · change (z 2 - z 0) * (z 2 - z 1) * (z 2 - z 2) = 0; ring
    have h1 : z 0 + z 1 + z 2 + 1 / 2 = 0 := by linarith
    linear_combination hvieta + z i ^ 2 * h1 - z i * hz_prod - hp_eq
  have hz4 : ∀ i : Fin 3, z i ^ 4 = 11 / 24 * z i ^ 2 + (p - 5 / 48) * z i - p / 2 := by
    intro i
    calc z i ^ 4 = z i * z i ^ 3 := by ring
      _ = z i * (-z i ^ 2 / 2 + 5 * z i / 24 + p) := by rw [hz3 i]
      _ = -z i ^ 3 / 2 + 5 * z i ^ 2 / 24 + p * z i := by ring
      _ = -(-z i ^ 2 / 2 + 5 * z i / 24 + p) / 2 + 5 * z i ^ 2 / 24 + p * z i := by rw [hz3 i]
      _ = 11 / 24 * z i ^ 2 + (p - 5 / 48) * z i - p / 2 := by ring
  have hz5 : ∀ i : Fin 3, z i ^ 5 =
      (p - 1 / 3) * z i ^ 2 + (55 / 576 - p / 2) * z i + 11 / 24 * p := by
    intro i
    calc z i ^ 5 = z i * z i ^ 4 := by ring
      _ = z i * (11 / 24 * z i ^ 2 + (p - 5 / 48) * z i - p / 2) := by rw [hz4 i]
      _ = 11 / 24 * z i ^ 3 + (p - 5 / 48) * z i ^ 2 - p / 2 * z i := by ring
      _ = 11 / 24 * (-z i ^ 2 / 2 + 5 * z i / 24 + p) + (p - 5 / 48) * z i ^ 2 - p / 2 * z i := by rw [hz3 i]
      _ = (p - 1 / 3) * z i ^ 2 + (55 / 576 - p / 2) * z i + 11 / 24 * p := by ring
  have hz6 : ∀ i : Fin 3, z i ^ 6 =
      (151 / 576 - p) * z i ^ 2 + (5 / 24 * p - 5 / 72 + 11 / 24 * p) * z i + (p - 1 / 3) * p := by
    intro i
    calc z i ^ 6 = z i * z i ^ 5 := by ring
      _ = z i * ((p - 1 / 3) * z i ^ 2 + (55 / 576 - p / 2) * z i + 11 / 24 * p) := by rw [hz5 i]
      _ = (p - 1 / 3) * z i ^ 3 + (55 / 576 - p / 2) * z i ^ 2 + 11 / 24 * p * z i := by ring
      _ = (p - 1 / 3) * (-z i ^ 2 / 2 + 5 * z i / 24 + p) + (55 / 576 - p / 2) * z i ^ 2 + 11 / 24 * p * z i := by rw [hz3 i]
      _ = (151 / 576 - p) * z i ^ 2 + (5 / 24 * p - 5 / 72 + 11 / 24 * p) * z i + (p - 1 / 3) * p := by ring
  simp only [Fin.sum_univ_three]
  have h_sum3 : z 0 ^ 3 + z 1 ^ 3 + z 2 ^ 3 = -7 / 16 + 3 * p := by
    rw [hz3 0, hz3 1, hz3 2]; linarith
  have h_sum4 : z 0 ^ 4 + z 1 ^ 4 + z 2 ^ 4 =
      11 / 24 * (2 / 3) + (p - 5 / 48) * (-1 / 2) - 3 * (p / 2) := by
    rw [hz4 0, hz4 1, hz4 2]; linear_combination (p - 5 / 48) * hz1 + 11 / 24 * hz2
  have h_sum5 : z 0 ^ 5 + z 1 ^ 5 + z 2 ^ 5 =
      (p - 1 / 3) * (2 / 3) + (55 / 576 - p / 2) * (-1 / 2) + 3 * (11 / 24 * p) := by
    rw [hz5 0, hz5 1, hz5 2]; linear_combination (p - 1 / 3) * hz2 + (55 / 576 - p / 2) * hz1
  have h_sum6 : z 0 ^ 6 + z 1 ^ 6 + z 2 ^ 6 =
      (151 / 576 - p) * (2 / 3) + (5 / 24 * p - 5 / 72 + 11 / 24 * p) * (-1 / 2) + 3 * ((p - 1 / 3) * p) := by
    rw [hz6 0, hz6 1, hz6 2]; linear_combination (151 / 576 - p) * hz2 + (5 / 24 * p - 5 / 72 + 11 / 24 * p) * hz1
  have h_poly_id : 5 / 2 * (1 + 2 * (z 0 ^ 3 + z 1 ^ 3 + z 2 ^ 3)) ^ 2 +
      6 * ((1 - z 0 ^ 2) ^ 2 * (3 * z 0 ^ 2 + z 0 - 5 / 24) +
        (1 - z 1 ^ 2) ^ 2 * (3 * z 1 ^ 2 + z 1 - 5 / 24) +
        (1 - z 2 ^ 2) ^ 2 * (3 * z 2 ^ 2 + z 2 - 5 / 24)) =
      5 / 2 * (1 + 2 * (z 0 ^ 3 + z 1 ^ 3 + z 2 ^ 3)) ^ 2 +
      18 * (z 0 ^ 6 + z 1 ^ 6 + z 2 ^ 6) + 6 * (z 0 ^ 5 + z 1 ^ 5 + z 2 ^ 5) -
      149 / 4 * (z 0 ^ 4 + z 1 ^ 4 + z 2 ^ 4) - 12 * (z 0 ^ 3 + z 1 ^ 3 + z 2 ^ 3) +
      41 / 2 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) + 6 * (z 0 + z 1 + z 2) - 15 / 4 := by
    ring
  rw [h_poly_id, h_sum6, h_sum5, h_sum4, h_sum3, hz2, hz1]
  ring

private noncomputable def halfHeightsPts (z θ : Fin 3 → ℝ) : Fin 7 → E := fun k =>
  if k = 0 then xyz 0 0 1
  else if k = 1 then polar (z 0) (θ 0)
  else if k = 2 then polar (z 0) (θ 0 + Real.pi)
  else if k = 3 then polar (z 1) (θ 1)
  else if k = 4 then polar (z 1) (θ 1 + Real.pi)
  else if k = 5 then polar (z 2) (θ 2)
  else polar (z 2) (θ 2 + Real.pi)

private lemma halfHeights_tensor_sum (z θ : Fin 3 → ℝ)
    (hz1 : (∑ i : Fin 3, z i) = -1 / 2)
    (hw_sq : ∀ i : Fin 3, Real.sqrt (1 - z i ^ 2) ^ 2 = 1 - z i ^ 2) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c' : Fin 3,
      (∑ k : Fin 7, halfHeightsPts z θ k a * halfHeightsPts z θ k b * halfHeightsPts z θ k c') ^ 2) =
      5 / 2 * (1 + 2 * ∑ i : Fin 3, z i ^ 3) ^ 2 +
        6 * ((∑ i : Fin 3, z i * ((1 - z i ^ 2) * (Real.cos (θ i) ^ 2 - Real.sin (θ i) ^ 2))) ^ 2 +
          (∑ i : Fin 3, z i * (2 * (1 - z i ^ 2) * Real.cos (θ i) * Real.sin (θ i))) ^ 2) := by
  let g := halfHeightsPts z θ
  have hg0 : g 0 = xyz 0 0 1 := by simp [g, halfHeightsPts]
  have hg1 : g 1 = polar (z 0) (θ 0) := by simp [g, halfHeightsPts]
  have hg2 : g 2 = polar (z 0) (θ 0 + Real.pi) := by simp [g, halfHeightsPts]
  have hg3 : g 3 = polar (z 1) (θ 1) := by simp [g, halfHeightsPts]
  have hg4 : g 4 = polar (z 1) (θ 1 + Real.pi) := by simp [g, halfHeightsPts]
  have hg5 : g 5 = polar (z 2) (θ 2) := by simp [g, halfHeightsPts]
  have hg6 : g 6 = polar (z 2) (θ 2 + Real.pi) := by simp [g, halfHeightsPts]
  let w : Fin 3 → ℝ := fun i => 1 - z i ^ 2
  let c : Fin 3 → ℝ := fun i => Real.cos (θ i)
  let s : Fin 3 → ℝ := fun i => Real.sin (θ i)
  let u : Fin 3 → ℝ := fun i => w i * (c i ^ 2 - s i ^ 2)
  let v : Fin 3 → ℝ := fun i => 2 * w i * c i * s i
  let T := 1 + 2 * ∑ i : Fin 3, z i ^ 3
  let Ux := ∑ i : Fin 3, z i * u i
  let Uy := ∑ i : Fin 3, z i * v i
  have h_wz : (∑ i : Fin 3, w i * z i) = -T / 2 := by
    rw [Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at hz1
    dsimp [w, T]
    rw [Fin.sum_univ_three]
    linarith
  have h_cs : ∀ i : Fin 3, c i ^ 2 + s i ^ 2 = 1 := fun i => Real.cos_sq_add_sin_sq (θ i)
  have hM_odd : ∀ a b c' : Fin 3,
      ((if a = 2 then 0 else 1) + (if b = 2 then 0 else 1) + (if c' = 2 then 0 else 1)) % 2 = 1 →
      (∑ k : Fin 7, g k a * g k b * g k c') = 0 := by
    intro a b c' hodd
    rw [Fin.sum_univ_seven, hg0, hg1, hg2, hg3, hg4, hg5, hg6]
    have hpair : ∀ (i : Fin 3),
        polar (z i) (θ i) a * polar (z i) (θ i) b * polar (z i) (θ i) c' +
        polar (z i) (θ i + Real.pi) a * polar (z i) (θ i + Real.pi) b * polar (z i) (θ i + Real.pi) c' = 0 := by
      intro i
      fin_cases a <;> fin_cases b <;> fin_cases c' <;> simp at hodd
      all_goals simp [polar, xyz]
    have h0_zero : xyz 0 0 1 a * xyz 0 0 1 b * xyz 0 0 1 c' = 0 := by
      fin_cases a <;> fin_cases b <;> fin_cases c' <;> simp at hodd <;> simp [xyz]
    linarith [hpair 0, hpair 1, hpair 2]
  have hM222 : (∑ k : Fin 7, g k 2 * g k 2 * g k 2) = T := by
    rw [Fin.sum_univ_seven, hg0, hg1, hg2, hg3, hg4, hg5, hg6]
    simp [polar, xyz, T, Fin.sum_univ_three]; ring
  have hM002 : (∑ k : Fin 7, g k 0 * g k 0 * g k 2) = -T / 2 + Ux := by
    rw [Fin.sum_univ_seven, hg0, hg1, hg2, hg3, hg4, hg5, hg6]
    simp [polar, xyz]
    have h_sq2 : ∀ a x y : ℝ, a * x * (a * x) * y = a ^ 2 * x ^ 2 * y := fun a x y => by ring
    simp_rw [h_sq2, hw_sq]
    have h_id : ∀ i : Fin 3, 2 * (w i * c i ^ 2 * z i) =
        w i * z i * (c i ^ 2 + s i ^ 2) + z i * (w i * (c i ^ 2 - s i ^ 2)) := fun i => by ring
    have hsum_eq : (∑ i : Fin 3, 2 * (w i * c i ^ 2 * z i)) =
        (∑ i : Fin 3, w i * z i * (c i ^ 2 + s i ^ 2)) + ∑ i : Fin 3, z i * u i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => h_id i
    simp_rw [h_cs, mul_one] at hsum_eq
    rw [h_wz] at hsum_eq
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum_eq
    dsimp [Ux]
    rw [Fin.sum_univ_three]
    dsimp [w, c] at hsum_eq
    linarith
  have hM112 : (∑ k : Fin 7, g k 1 * g k 1 * g k 2) = -T / 2 - Ux := by
    rw [Fin.sum_univ_seven, hg0, hg1, hg2, hg3, hg4, hg5, hg6]
    simp [polar, xyz]
    have h_sq2 : ∀ a x y : ℝ, a * x * (a * x) * y = a ^ 2 * x ^ 2 * y := fun a x y => by ring
    simp_rw [h_sq2, hw_sq]
    have h_id : ∀ i : Fin 3, 2 * (w i * s i ^ 2 * z i) =
        w i * z i * (c i ^ 2 + s i ^ 2) - z i * (w i * (c i ^ 2 - s i ^ 2)) := fun i => by ring
    have hsum_eq : (∑ i : Fin 3, 2 * (w i * s i ^ 2 * z i)) =
        (∑ i : Fin 3, w i * z i * (c i ^ 2 + s i ^ 2)) - ∑ i : Fin 3, z i * u i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => h_id i
    simp_rw [h_cs, mul_one] at hsum_eq
    rw [h_wz] at hsum_eq
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum_eq
    dsimp [Ux]
    rw [Fin.sum_univ_three]
    dsimp [w, s] at hsum_eq
    linarith
  have hM012 : (∑ k : Fin 7, g k 0 * g k 1 * g k 2) = Uy := by
    rw [Fin.sum_univ_seven, hg0, hg1, hg2, hg3, hg4, hg5, hg6]
    simp [polar, xyz]
    have h_sq2 : ∀ a x y z' : ℝ, a * x * (a * y) * z' = a ^ 2 * x * y * z' := fun a x y z' => by ring
    simp_rw [h_sq2, hw_sq]
    dsimp [w, v, c, s, Uy]
    rw [Fin.sum_univ_three]
    ring
  change (∑ a : Fin 3, ∑ b : Fin 3, ∑ c' : Fin 3, (∑ k : Fin 7, g k a * g k b * g k c') ^ 2) =
      5 / 2 * T ^ 2 + 6 * (Ux ^ 2 + Uy ^ 2)
  simp only [Fin.sum_univ_three]
  have h000 := hM_odd 0 0 0 (by decide)
  have h001 := hM_odd 0 0 1 (by decide)
  have h010 := hM_odd 0 1 0 (by decide)
  have h011 := hM_odd 0 1 1 (by decide)
  have h100 := hM_odd 1 0 0 (by decide)
  have h101 := hM_odd 1 0 1 (by decide)
  have h110 := hM_odd 1 1 0 (by decide)
  have h111 := hM_odd 1 1 1 (by decide)
  have h022 := hM_odd 0 2 2 (by decide)
  have h202 := hM_odd 2 0 2 (by decide)
  have h220 := hM_odd 2 2 0 (by decide)
  have h122 := hM_odd 1 2 2 (by decide)
  have h212 := hM_odd 2 1 2 (by decide)
  have h221 := hM_odd 2 2 1 (by decide)
  have h020 : (∑ k : Fin 7, g k 0 * g k 2 * g k 0) = -T / 2 + Ux := by
    rw [← hM002]; refine Finset.sum_congr rfl fun k _ => by ring
  have h200 : (∑ k : Fin 7, g k 2 * g k 0 * g k 0) = -T / 2 + Ux := by
    rw [← hM002]; refine Finset.sum_congr rfl fun k _ => by ring
  have h121 : (∑ k : Fin 7, g k 1 * g k 2 * g k 1) = -T / 2 - Ux := by
    rw [← hM112]; refine Finset.sum_congr rfl fun k _ => by ring
  have h211 : (∑ k : Fin 7, g k 2 * g k 1 * g k 1) = -T / 2 - Ux := by
    rw [← hM112]; refine Finset.sum_congr rfl fun k _ => by ring
  have h021 : (∑ k : Fin 7, g k 0 * g k 2 * g k 1) = Uy := by
    rw [← hM012]; refine Finset.sum_congr rfl fun k _ => by ring
  have h102 : (∑ k : Fin 7, g k 1 * g k 0 * g k 2) = Uy := by
    rw [← hM012]; refine Finset.sum_congr rfl fun k _ => by ring
  have h120 : (∑ k : Fin 7, g k 1 * g k 2 * g k 0) = Uy := by
    rw [← hM012]; refine Finset.sum_congr rfl fun k _ => by ring
  have h201 : (∑ k : Fin 7, g k 2 * g k 0 * g k 1) = Uy := by
    rw [← hM012]; refine Finset.sum_congr rfl fun k _ => by ring
  have h210 : (∑ k : Fin 7, g k 2 * g k 1 * g k 0) = Uy := by
    rw [← hM012]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [h000, h001, hM002, h010, h011, hM012, h020, h021, h022,
      h100, h101, h102, h110, h111, hM112, h120, h121, h122,
      h200, h201, h202, h210, h211, h212, h220, h221, hM222]
  ring

private lemma halfHeights_U_norm (z u v w : Fin 3 → ℝ)
    (hz1 : (∑ i : Fin 3, z i) = -1 / 2) (hz2 : (∑ i : Fin 3, z i ^ 2) = 2 / 3)
    (hu_sum : (∑ i : Fin 3, u i) = 0) (hv_sum : (∑ i : Fin 3, v i) = 0)
    (huv_sq : ∀ i : Fin 3, u i ^ 2 + v i ^ 2 = w i ^ 2) :
    (∑ i : Fin 3, z i * u i) ^ 2 + (∑ i : Fin 3, z i * v i) ^ 2 =
      ∑ i : Fin 3, w i ^ 2 * (3 * z i ^ 2 + z i - 5 / 24) := by
  rw [Fin.sum_univ_three] at hz1 hz2 hu_sum hv_sum
  have hz_prod : z 0 * z 1 + z 0 * z 2 + z 1 * z 2 = -5 / 24 := by
    have h1 : (z 0 + z 1 + z 2) ^ 2 = 1 / 4 := by rw [hz1]; norm_num
    linarith [show (z 0 + z 1 + z 2) ^ 2 =
      z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + 2 * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) by ring]
  have hu2 : u 2 = -(u 0 + u 1) := by linarith
  have hv2 : v 2 = -(v 0 + v 1) := by linarith
  have h01 : 2 * (u 0 * u 1 + v 0 * v 1) = w 2 ^ 2 - w 0 ^ 2 - w 1 ^ 2 := by
    have h0 := huv_sq 0; have h1 := huv_sq 1; have h2 := huv_sq 2
    rw [hu2, hv2] at h2
    linarith
  have h02 : 2 * (u 0 * u 2 + v 0 * v 2) = w 1 ^ 2 - w 0 ^ 2 - w 2 ^ 2 := by
    have h0 := huv_sq 0; have h1 := huv_sq 1; have h2 := huv_sq 2
    rw [hu2, hv2]; linarith
  have h12 : 2 * (u 1 * u 2 + v 1 * v 2) = w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2 := by
    have h0 := huv_sq 0; have h1 := huv_sq 1; have h2 := huv_sq 2
    rw [hu2, hv2]; linarith
  simp only [Fin.sum_univ_three]
  have h_exp : (z 0 * u 0 + z 1 * u 1 + z 2 * u 2) ^ 2 + (z 0 * v 0 + z 1 * v 1 + z 2 * v 2) ^ 2 =
      z 0 ^ 2 * (u 0 ^ 2 + v 0 ^ 2) + z 1 ^ 2 * (u 1 ^ 2 + v 1 ^ 2) + z 2 ^ 2 * (u 2 ^ 2 + v 2 ^ 2) +
        z 0 * z 1 * (2 * (u 0 * u 1 + v 0 * v 1)) +
        z 0 * z 2 * (2 * (u 0 * u 2 + v 0 * v 2)) +
        z 1 * z 2 * (2 * (u 1 * u 2 + v 1 * v 2)) := by ring
  rw [h_exp, huv_sq 0, huv_sq 1, huv_sq 2, h01, h02, h12]
  have hz012 : z 0 + z 1 + z 2 + 1 / 2 = 0 := by linarith
  have h_c0 : z 0 ^ 2 - z 0 * z 1 - z 0 * z 2 + z 1 * z 2 = 3 * z 0 ^ 2 + z 0 - 5 / 24 := by
    linear_combination hz_prod - 2 * z 0 * hz012
  have h_c1 : z 1 ^ 2 - z 0 * z 1 - z 1 * z 2 + z 0 * z 2 = 3 * z 1 ^ 2 + z 1 - 5 / 24 := by
    linear_combination hz_prod - 2 * z 1 * hz012
  have h_c2 : z 2 ^ 2 - z 0 * z 2 - z 1 * z 2 + z 0 * z 1 = 3 * z 2 ^ 2 + z 2 - 5 / 24 := by
    linear_combination hz_prod - 2 * z 2 * hz012
  linear_combination w 0 ^ 2 * h_c0 + w 1 ^ 2 * h_c1 + w 2 ^ 2 * h_c2

private lemma design7_orth_map (X : Points 7) (hX : design7 X) (Q : O) (g : Fin 7 → E)
    (hg_range : Set.range (fun i => Q (X i)) = Set.range g) :
    design7 g ∧ cubeNorm X = cubeNorm g := by
  have hf_inj : Function.Injective (fun i => Q (X i)) :=
    Q.injective.comp (design7_injective X hX)
  have hbij : ∃ e : Fin 7 ≃ Fin 7, ∀ k, Q (X (e k)) = g k := by
    have hg_surj_f : ∀ i : Fin 7, ∃ k : Fin 7, g k = Q (X i) := by
      intro i
      have hi : Q (X i) ∈ Set.range g := by rw [← hg_range]; exact ⟨i, rfl⟩
      exact hi
    choose τ hτ using hg_surj_f
    have hτ_inj : Function.Injective τ := by
      intro i1 i2 h_eq
      apply hf_inj
      dsimp
      rw [← hτ i1, ← hτ i2, h_eq]
    have hτ_bij : Function.Bijective τ := Finite.injective_iff_bijective.mp hτ_inj
    let e := (Equiv.ofBijective τ hτ_bij).symm
    refine ⟨e, fun k => ?_⟩
    have hek : τ (e k) = k := (Equiv.ofBijective τ hτ_bij).apply_symm_apply k
    rw [← hτ (e k), hek]
  rcases hbij with ⟨e, he⟩
  have hQ_design : design7 g := by
    have hU : UnitPoints g := fun k => by rw [← he k, Q.norm_map, hX.1 (e k)]
    have hCent : Centered g := by
      unfold Centered
      have hsum : (∑ k : Fin 7, g k) = Q (∑ i : Fin 7, X i) := by
        rw [← e.sum_comp (fun i => X i), map_sum]
        exact Finset.sum_congr rfl fun k _ => (he k).symm
      rw [hsum, hX.2.1, map_zero]
    have hM : ∀ a b : Fin 3, (∑ k : Fin 7, g k a * g k b) = if a = b then (7 : ℝ) / 3 else 0 := by
      intro a b
      let ea : E := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single a 1)
      let eb : E := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single b 1)
      have hcoord : ∀ (y : E) (c : Fin 3), y c = ⟪y, (WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single c 1)⟫ := by
        intro y c
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have h1 : ∀ k : Fin 7, g k a * g k b = ⟪X (e k), Q.symm ea⟫ * ⟪X (e k), Q.symm eb⟫ := by
        intro k
        rw [hcoord (g k) a, hcoord (g k) b, ← he k]
        dsimp [ea, eb]
        simp only [LinearIsometryEquiv.inner_map_eq_flip]
      simp_rw [h1, e.sum_comp (fun i => ⟪X i, Q.symm ea⟫ * ⟪X i, Q.symm eb⟫)]
      have hgen : ∀ u v : E, (∑ i : Fin 7, ⟪X i, u⟫ * ⟪X i, v⟫) = (7 / 3) * ⟪u, v⟫ := by
        intro u v
        have hterm : ∀ i : Fin 7, ⟪X i, u⟫ * ⟪X i, v⟫ =
            ∑ c : Fin 3, ∑ d : Fin 3, (u c * v d) * (X i c * X i d) := by
          intro i
          simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
            Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        have hswap : (∑ c : Fin 3, ∑ i : Fin 7, ∑ d : Fin 3, u c * v d * (X i c * X i d)) =
            ∑ c : Fin 3, ∑ d : Fin 3, u c * v d * ∑ i : Fin 7, X i c * X i d := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
        rw [hswap]
        simp only [hX.2.2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Nat.cast_ofNat]
        rw [← Finset.sum_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        ring_nf
        simp_rw [mul_comm (v _) (u _)]
      rw [hgen, Q.symm.inner_map_map]
      simp only [ea, eb, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        WithLp.equiv_symm_apply, Pi.single_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    exact ⟨hU, hCent, hM⟩
  have hcube_eq : cubeNorm X = cubeNorm g := by
    unfold cubeNorm dGram
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [← Q.inner_map_map, he k1, he k2]
  exact ⟨hQ_design, hcube_eq⟩

private lemma halfHeights_moments (z θ : Fin 3 → ℝ) (hQ : design7 (halfHeightsPts z θ)) :
    (∑ i : Fin 3, z i) = -1 / 2 ∧ (∑ i : Fin 3, z i ^ 2) = 2 / 3 ∧
      (∀ i : Fin 3, Real.sqrt (1 - z i ^ 2) ^ 2 = 1 - z i ^ 2) ∧
      (∑ i : Fin 3, (1 - z i ^ 2) * (Real.cos (θ i) ^ 2 - Real.sin (θ i) ^ 2)) = 0 ∧
      (∑ i : Fin 3, 2 * (1 - z i ^ 2) * Real.cos (θ i) * Real.sin (θ i)) = 0 := by
  have hg0 : halfHeightsPts z θ 0 = xyz 0 0 1 := by simp [halfHeightsPts]
  have hg1 : halfHeightsPts z θ 1 = polar (z 0) (θ 0) := by simp [halfHeightsPts]
  have hg2 : halfHeightsPts z θ 2 = polar (z 0) (θ 0 + Real.pi) := by simp [halfHeightsPts]
  have hg3 : halfHeightsPts z θ 3 = polar (z 1) (θ 1) := by simp [halfHeightsPts]
  have hg4 : halfHeightsPts z θ 4 = polar (z 1) (θ 1 + Real.pi) := by simp [halfHeightsPts]
  have hg5 : halfHeightsPts z θ 5 = polar (z 2) (θ 2) := by simp [halfHeightsPts]
  have hg6 : halfHeightsPts z θ 6 = polar (z 2) (θ 2 + Real.pi) := by simp [halfHeightsPts]
  have hz1 : (∑ i : Fin 3, z i) = -1 / 2 := by
    have hsum2 : (∑ k : Fin 7, halfHeightsPts z θ k 2) = 1 + 2 * (z 0 + z 1 + z 2) := by
      rw [Fin.sum_univ_seven, hg0, hg1, hg2, hg3, hg4, hg5, hg6]
      simp [polar, xyz]
      ring
    have h0 : (∑ k : Fin 7, halfHeightsPts z θ k 2) = 0 := by
      have := congr_arg (fun v : E => v 2) hQ.2.1
      simpa using this
    rw [Fin.sum_univ_three]
    linarith
  have hz2 : (∑ i : Fin 3, z i ^ 2) = 2 / 3 := by
    have h22 := hQ.2.2 2 2
    simp only [↓reduceIte] at h22
    rw [Fin.sum_univ_seven, hg0, hg1, hg2, hg3, hg4, hg5, hg6] at h22
    simp [polar, xyz] at h22
    rw [Fin.sum_univ_three]
    linarith
  have hw_nonneg : ∀ i : Fin 3, 0 ≤ 1 - z i ^ 2 := by
    intro i
    have hi : z i ^ 2 ≤ ∑ j : Fin 3, z j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
    linarith
  have hw_sq : ∀ i : Fin 3, Real.sqrt (1 - z i ^ 2) ^ 2 = 1 - z i ^ 2 :=
    fun i => Real.sq_sqrt (hw_nonneg i)
  let w : Fin 3 → ℝ := fun i => 1 - z i ^ 2
  let c : Fin 3 → ℝ := fun i => Real.cos (θ i)
  let s : Fin 3 → ℝ := fun i => Real.sin (θ i)
  let u : Fin 3 → ℝ := fun i => w i * (c i ^ 2 - s i ^ 2)
  let v : Fin 3 → ℝ := fun i => 2 * w i * c i * s i
  have hu_sum : (∑ i : Fin 3, u i) = 0 := by
    have h00 := hQ.2.2 0 0
    have h11 := hQ.2.2 1 1
    simp only [↓reduceIte] at h00 h11
    rw [Fin.sum_univ_seven, hg0, hg1, hg2, hg3, hg4, hg5, hg6] at h00 h11
    simp [polar, xyz] at h00 h11
    have h_sq : ∀ x y : ℝ, x * y * (x * y) = x ^ 2 * y ^ 2 := fun x y => by ring
    simp_rw [h_sq, hw_sq] at h00 h11
    have h00' : 2 * (w 0 * c 0 ^ 2 + w 1 * c 1 ^ 2 + w 2 * c 2 ^ 2) = 7 / 3 := by
      dsimp [w, c]; linarith
    have h11' : 2 * (w 0 * s 0 ^ 2 + w 1 * s 1 ^ 2 + w 2 * s 2 ^ 2) = 7 / 3 := by
      dsimp [w, s]; linarith
    rw [Fin.sum_univ_three]
    dsimp [u]
    linarith
  have hv_sum : (∑ i : Fin 3, v i) = 0 := by
    have h01 := hQ.2.2 0 1
    simp only [Fin.reduceEq, ↓reduceIte] at h01
    rw [Fin.sum_univ_seven, hg0, hg1, hg2, hg3, hg4, hg5, hg6] at h01
    simp [polar, xyz] at h01
    have h_sq2 : ∀ a x y : ℝ, a * x * (a * y) = a ^ 2 * x * y := fun a x y => by ring
    simp_rw [h_sq2, hw_sq] at h01
    have h01' : 2 * (w 0 * c 0 * s 0 + w 1 * c 1 * s 1 + w 2 * c 2 * s 2) = 0 := by
      dsimp [w, c, s]; linarith
    rw [Fin.sum_univ_three]
    dsimp [v]
    linarith
  exact ⟨hz1, hz2, hw_sq, hu_sum, hv_sum⟩

theorem verifiedM314 : M314 := by
  intro X z hX hHalf
  rcases hHalf with ⟨Q, θ, hrange⟩
  let g : Fin 7 → E := halfHeightsPts z θ
  have hg_range : Set.range (fun i => Q (X i)) = Set.range g := by
    rw [hrange]
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro (rfl | ⟨i, j, rfl⟩)
      · exact ⟨0, rfl⟩
      · fin_cases i <;> fin_cases j <;> simp [g, halfHeightsPts]
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · left; rfl
      · right; exact ⟨0, 0, by simp [g, halfHeightsPts]⟩
      · right; exact ⟨0, 1, by simp [g, halfHeightsPts]⟩
      · right; exact ⟨1, 0, by simp [g, halfHeightsPts]⟩
      · right; exact ⟨1, 1, by simp [g, halfHeightsPts]⟩
      · right; exact ⟨2, 0, by simp [g, halfHeightsPts]⟩
      · right; exact ⟨2, 1, by simp [g, halfHeightsPts]⟩
  obtain ⟨hQ_design, hcube_eq⟩ := design7_orth_map X hX Q g hg_range
  obtain ⟨hz1, hz2, hw_sq, hu_sum, hv_sum⟩ := halfHeights_moments z θ hQ_design
  rw [hcube_eq, cubeNorm_eq_sum_tensor, halfHeights_tensor_sum z θ hz1 hw_sq]
  let w : Fin 3 → ℝ := fun i => 1 - z i ^ 2
  let c : Fin 3 → ℝ := fun i => Real.cos (θ i)
  let s : Fin 3 → ℝ := fun i => Real.sin (θ i)
  let u : Fin 3 → ℝ := fun i => w i * (c i ^ 2 - s i ^ 2)
  let v : Fin 3 → ℝ := fun i => 2 * w i * c i * s i
  have huv_sq : ∀ i : Fin 3, u i ^ 2 + v i ^ 2 = w i ^ 2 := by
    intro i
    dsimp [u, v]
    have hcs := Real.cos_sq_add_sin_sq (θ i)
    calc (w i * (c i ^ 2 - s i ^ 2)) ^ 2 + (2 * w i * c i * s i) ^ 2
        = w i ^ 2 * (c i ^ 2 + s i ^ 2) ^ 2 := by ring
      _ = w i ^ 2 * 1 ^ 2 := by rw [hcs]
      _ = w i ^ 2 := by ring
  have hU_norm := halfHeights_U_norm z u v w hz1 hz2 hu_sum hv_sum huv_sq
  rw [show (∑ i : Fin 3, z i * ((1 - z i ^ 2) * (Real.cos (θ i) ^ 2 - Real.sin (θ i) ^ 2))) ^ 2 +
      (∑ i : Fin 3, z i * (2 * (1 - z i ^ 2) * Real.cos (θ i) * Real.sin (θ i))) ^ 2 =
      (∑ i : Fin 3, z i * u i) ^ 2 + (∑ i : Fin 3, z i * v i) ^ 2 by rfl]
  rw [hU_norm]
  exact halfHeights_poly z hz1 hz2

end Sphere.Proofs
