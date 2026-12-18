import SphereWork.M574.Projection

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574
open Sphere Sphere.Tasks

/-- Sum of squared distances from `X` to its parity projection. -/
def parityOffsetSq (X : Points 8) : ℝ :=
  ∑ i : Fin 8, ‖X i - parityProjection X i‖ ^ 2

lemma norm_sub_parityProjection_le_dist (X : Points 8) (i : Fin 8) :
    ‖X i - parityProjection X i‖ ≤ dist X (parityProjection X) := by
  rw [← dist_eq_norm]
  exact dist_le_pi_dist X (parityProjection X) i

lemma parityOffsetSq_le_dist (X : Points 8) :
    parityOffsetSq X ≤ 8 * (dist X (parityProjection X)) ^ 2 := by
  unfold parityOffsetSq
  calc ∑ i : Fin 8, ‖X i - parityProjection X i‖ ^ 2
      ≤ ∑ _i : Fin 8, (dist X (parityProjection X)) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_parityProjection_le_dist X i) 2
    _ = 8 * (dist X (parityProjection X)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num

lemma parityOffsetSq_nonneg (X : Points 8) : 0 ≤ parityOffsetSq X := by
  unfold parityOffsetSq
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma inner_eq_sum_coord (x y : E) : ⟪x,y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-! ## Linearity of `parityMean` -/

lemma parityMean_sub (X Y : Points 8) (k : Fin 2) (a : Fin 3) :
    parityMean (X - Y) k a = parityMean X k a - parityMean Y k a := by
  unfold parityMean
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ringShift, Pi.sub_apply, PiLp.sub_apply]
  ring

lemma parityMean_add (X Y : Points 8) (k : Fin 2) (a : Fin 3) :
    parityMean (X + Y) k a = parityMean X k a + parityMean Y k a := by
  unfold parityMean
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ringShift, Pi.add_apply, PiLp.add_apply]
  ring

lemma parityMean_smul (c : ℝ) (X : Points 8) (k : Fin 2) (a : Fin 3) :
    parityMean (c • X) k a = c * parityMean X k a := by
  unfold parityMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ringShift, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma parityMean_eq_sqrt_den_mul {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) :
    parityMean X k a = Real.sqrt (parityDen X k) * Real.sqrt (paritySq X k a) := by
  have hden := ParityAlg.parityDen_pos_of_nearCube hr hr' hdist k
  have hs := ParityAlg.sqrt_paritySq_eq_div hr hr' hdist k a
  have hsqrtden : Real.sqrt (parityDen X k) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
  calc parityMean X k a
      = Real.sqrt (parityDen X k) * (parityMean X k a / Real.sqrt (parityDen X k)) := by
        field_simp [hsqrtden]
    _ = Real.sqrt (parityDen X k) * Real.sqrt (paritySq X k a) := by rw [hs]

lemma parityMean_offset {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) :
    parityMean (X - parityProjection X) k a =
      (Real.sqrt (parityDen X k) - 4) * Real.sqrt (paritySq X k a) := by
  rw [parityMean_sub, ParityAlg.parityMean_parityProjection,
    parityMean_eq_sqrt_den_mul hr hr' hdist k a]
  ring

/-- Per-point identity: the parity projection is unit and `X` is unit, so the
offset is orthogonal to the projection up to the quadratic norm. -/
lemma inner_parityProjection_offset (X : Points 8) (h0 : parityDen X 0 ≠ 0)
    (h1 : parityDen X 1 ≠ 0) (hunit : UnitPoints X) (i : Fin 8) :
    ⟪parityProjection X i, X i - parityProjection X i⟫ =
      - (1 / 2) * ‖X i - parityProjection X i‖ ^ 2 := by
  have hX : ‖X i‖ = 1 := hunit i
  have hP : ‖parityProjection X i‖ = 1 :=
    ParityAlg.norm_parityProjection_apply X h0 h1 i
  have hsub : ‖X i - parityProjection X i‖ ^ 2 =
      ‖X i‖ ^ 2 - 2 * ⟪X i, parityProjection X i⟫ + ‖parityProjection X i‖ ^ 2 :=
    norm_sub_sq_real _ _
  have hsym : ⟪parityProjection X i, X i⟫ = ⟪X i, parityProjection X i⟫ :=
    real_inner_comm _ _
  have hinner : ⟪parityProjection X i, X i - parityProjection X i⟫ =
      ⟪parityProjection X i, X i⟫ - ‖parityProjection X i‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  rw [hinner, hsym]
  rw [hX, hP] at hsub
  norm_num at hsub
  have hP2 : ‖parityProjection X i‖ ^ 2 = 1 := by rw [hP]; norm_num
  linarith

lemma sum_group_inner_parityProjection_offset {X : Points 8} {r : ℝ} (hr : 0 < r)
    (hr' : r ≤ 1 / 10) (hdist : dist X cubeRep < r) (k : Fin 2) :
    (∑ j : Fin 4, ⟪parityProjection X ⟨4 * k.val + j.val, by omega⟩,
        X ⟨4 * k.val + j.val, by omega⟩ -
          parityProjection X ⟨4 * k.val + j.val, by omega⟩⟫) =
      Real.sqrt (parityDen X k) - 4 := by
  have hden := ParityAlg.parityDen_pos_of_nearCube hr hr' hdist k
  have hsumu := sum_paritySq X k (ne_of_gt hden)
  have h1 : (∑ j : Fin 4, ⟪parityProjection X ⟨4 * k.val + j.val, by omega⟩,
        X ⟨4 * k.val + j.val, by omega⟩ -
          parityProjection X ⟨4 * k.val + j.val, by omega⟩⟫) =
      ∑ j : Fin 4, ∑ a : Fin 3,
        parityProjection X ⟨4 * k.val + j.val, by omega⟩ a *
          (X ⟨4 * k.val + j.val, by omega⟩ a -
            parityProjection X ⟨4 * k.val + j.val, by omega⟩ a) := by
    apply Finset.sum_congr rfl
    intro j _
    exact inner_eq_sum_coord _ _
  rw [h1, Finset.sum_comm]
  have h2 : ∀ a : Fin 3,
      (∑ j : Fin 4, parityProjection X ⟨4 * k.val + j.val, by omega⟩ a *
          (X ⟨4 * k.val + j.val, by omega⟩ a -
            parityProjection X ⟨4 * k.val + j.val, by omega⟩ a)) =
      Real.sqrt (paritySq X k a) * parityMean (X - parityProjection X) k a := by
    intro a
    unfold parityMean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hcoord : parityProjection X ⟨4 * k.val + j.val, by omega⟩ a =
        cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
          Real.sqrt (paritySq X k a) := by
      rw [parityProjection_signed]
      have hite : (if (⟨4 * k.val + j.val, by omega⟩ : Fin 8).val < 4 then 0 else 1) = k :=
        ParityAlg.ite_group_eq k j
      rw [hite]
    simp only [ringShift, Pi.sub_apply, PiLp.sub_apply]
    rw [hcoord]
    ring
  simp only [h2]
  have h3 : ∀ a : Fin 3,
      Real.sqrt (paritySq X k a) * parityMean (X - parityProjection X) k a =
      (Real.sqrt (parityDen X k) - 4) * paritySq X k a := by
    intro a
    rw [parityMean_offset hr hr' hdist k a]
    calc Real.sqrt (paritySq X k a) *
          ((Real.sqrt (parityDen X k) - 4) * Real.sqrt (paritySq X k a))
        = (Real.sqrt (parityDen X k) - 4) *
            (Real.sqrt (paritySq X k a) * Real.sqrt (paritySq X k a)) := by ring
      _ = (Real.sqrt (parityDen X k) - 4) * paritySq X k a := by
          rw [Real.mul_self_sqrt (paritySq_nonneg X k a)]
  simp only [h3]
  rw [← Finset.mul_sum, hsumu]
  ring

lemma parityDen_sqrt_sub_four_eq (X : Points 8) (h0 : parityDen X 0 ≠ 0)
    (h1 : parityDen X 1 ≠ 0) (hunit : UnitPoints X) (k : Fin 2)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (hdist : dist X cubeRep < r) :
    Real.sqrt (parityDen X k) - 4 =
      - (1 / 2) * ∑ j : Fin 4,
        ‖X ⟨4 * k.val + j.val, by omega⟩ -
          parityProjection X ⟨4 * k.val + j.val, by omega⟩‖ ^ 2 := by
  rw [← sum_group_inner_parityProjection_offset hr hr' hdist k]
  calc (∑ j : Fin 4, ⟪parityProjection X ⟨4 * k.val + j.val, by omega⟩,
        X ⟨4 * k.val + j.val, by omega⟩ -
          parityProjection X ⟨4 * k.val + j.val, by omega⟩⟫)
      = ∑ j : Fin 4, (- (1 / 2) *
          ‖X ⟨4 * k.val + j.val, by omega⟩ -
            parityProjection X ⟨4 * k.val + j.val, by omega⟩‖ ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        exact inner_parityProjection_offset X h0 h1 hunit _
    _ = - (1 / 2) * ∑ j : Fin 4,
        ‖X ⟨4 * k.val + j.val, by omega⟩ -
          parityProjection X ⟨4 * k.val + j.val, by omega⟩‖ ^ 2 := by
        rw [Finset.mul_sum]

/-! ## Edge sums -/

lemma sum_fin4_edgeJ (a : Fin 3) (f : Fin 8 → ℝ) :
    (∑ i : Fin 4, f (edgeJ a i)) =
      ∑ j : Fin 4, f ⟨4 + j.val, by omega⟩ := by
  fin_cases a <;> simp [Fin.sum_univ_four, edgeJ] <;> ring

lemma cubeSigns_eq_edgeSign_mul (a : Fin 3) (i : Fin 4) (b : Fin 3) :
    cubeSigns ⟨i.val, by omega⟩ b =
      (if b = a then -1 else 1) * cubeSigns (edgeJ a i) b := by
  have hs := cubeSigns_edge_sign a i b
  have hsq := ParityAlg.cubeSigns_sq (edgeJ a i) b
  calc cubeSigns ⟨i.val, by omega⟩ b
      = (cubeSigns ⟨i.val, by omega⟩ b * cubeSigns (edgeJ a i) b) *
          cubeSigns (edgeJ a i) b := by rw [mul_assoc, hsq, mul_one]
    _ = (if b = a then -1 else 1) * cubeSigns (edgeJ a i) b := by rw [hs]

lemma sum_edge_sign_geoMean (X : Points 8) (a : Fin 3) :
    (∑ b : Fin 3, (if b = a then (-1 : ℝ) else 1) * geoMean X b) = edgeVal X a := by
  unfold edgeVal geoMean
  fin_cases a <;> simp [Fin.sum_univ_three] <;> ring

lemma idx_group0 (j : Fin 4) :
    (⟨4 * (0 : Fin 2).val + j.val, by omega⟩ : Fin 8) = ⟨j.val, by omega⟩ := by
  ext; simp

lemma idx_group1 (j : Fin 4) :
    (⟨4 * (1 : Fin 2).val + j.val, by omega⟩ : Fin 8) = ⟨4 + j.val, by omega⟩ := by
  ext; simp

lemma parityMean_zero_eq_sum (Z : Points 8) (b : Fin 3) :
    parityMean Z 0 b = ∑ j : Fin 4,
      cubeSigns ⟨j.val, by omega⟩ b * Z ⟨j.val, by omega⟩ b := by
  unfold parityMean
  apply Finset.sum_congr rfl
  intro j _
  rw [idx_group0 j]
  simp [ringShift]

lemma parityMean_one_eq_sum (Z : Points 8) (b : Fin 3) :
    parityMean Z 1 b = ∑ j : Fin 4,
      cubeSigns ⟨4 + j.val, by omega⟩ b * Z ⟨4 + j.val, by omega⟩ b := by
  unfold parityMean
  apply Finset.sum_congr rfl
  intro j _
  rw [idx_group1 j]
  simp [ringShift]

lemma sum_edges_eq_parityMean (X : Points 8) (a : Fin 3) (b : Fin 3) :
    (∑ i : Fin 4, cubeSigns (edgeJ a i) b *
        (X (edgeJ a i) b - parityProjection X (edgeJ a i) b)) =
      parityMean (X - parityProjection X) 1 b := by
  rw [sum_fin4_edgeJ a (fun j => cubeSigns j b *
    (X j b - parityProjection X j b))]
  rw [parityMean_one_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.sub_apply, PiLp.sub_apply]

lemma sum_edges_eq_parityMean_zero (X : Points 8) (a : Fin 3) (b : Fin 3) :
    (∑ i : Fin 4, cubeSigns ⟨i.val, by omega⟩ b *
        (X ⟨i.val, by omega⟩ b - parityProjection X ⟨i.val, by omega⟩ b)) =
      parityMean (X - parityProjection X) 0 b := by
  rw [parityMean_zero_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.sub_apply, PiLp.sub_apply]

set_option maxHeartbeats 2000000 in
/-- First half of the linear edge sum: projection at even vertex times offset at
odd vertex. -/
lemma sum_edge_first (X : Points 8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist X cubeRep < r) (a : Fin 3) :
    (∑ i : Fin 4, ⟪parityProjection X ⟨i.val, by omega⟩,
        X (edgeJ a i) - parityProjection X (edgeJ a i)⟫) =
      (Real.sqrt (parityDen X 1) - 4) * edgeVal X a := by
  have h1 : (∑ i : Fin 4, ⟪parityProjection X ⟨i.val, by omega⟩,
        X (edgeJ a i) - parityProjection X (edgeJ a i)⟫) =
      ∑ i : Fin 4, ∑ b : Fin 3,
        parityProjection X ⟨i.val, by omega⟩ b *
          (X (edgeJ a i) b - parityProjection X (edgeJ a i) b) := by
    apply Finset.sum_congr rfl
    intro i _
    exact inner_eq_sum_coord _ _
  rw [h1, Finset.sum_comm]
  have h2 : ∀ b : Fin 3,
      (∑ i : Fin 4, parityProjection X ⟨i.val, by omega⟩ b *
          (X (edgeJ a i) b - parityProjection X (edgeJ a i) b)) =
      (Real.sqrt (paritySq X 0 b) * (if b = a then (-1 : ℝ) else 1)) *
        parityMean (X - parityProjection X) 1 b := by
    intro b
    have hstep : ∀ i : Fin 4,
        parityProjection X ⟨i.val, by omega⟩ b *
          (X (edgeJ a i) b - parityProjection X (edgeJ a i) b) =
        (Real.sqrt (paritySq X 0 b) * (if b = a then (-1 : ℝ) else 1)) *
          (cubeSigns (edgeJ a i) b *
            (X (edgeJ a i) b - parityProjection X (edgeJ a i) b)) := by
      intro i
      have hcoord : parityProjection X ⟨i.val, by omega⟩ b =
          cubeSigns ⟨i.val, by omega⟩ b * Real.sqrt (paritySq X 0 b) := by
        rw [parityProjection_signed]
        have hlt : (⟨i.val, by omega⟩ : Fin 8).val < 4 := i.isLt
        simp [hlt]
      rw [hcoord, cubeSigns_eq_edgeSign_mul a i b]
      ring
    calc (∑ i : Fin 4, parityProjection X ⟨i.val, by omega⟩ b *
          (X (edgeJ a i) b - parityProjection X (edgeJ a i) b))
        = ∑ i : Fin 4, (Real.sqrt (paritySq X 0 b) * (if b = a then (-1 : ℝ) else 1)) *
            (cubeSigns (edgeJ a i) b *
              (X (edgeJ a i) b - parityProjection X (edgeJ a i) b)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hstep i
      _ = (Real.sqrt (paritySq X 0 b) * (if b = a then (-1 : ℝ) else 1)) *
            (∑ i : Fin 4, cubeSigns (edgeJ a i) b *
              (X (edgeJ a i) b - parityProjection X (edgeJ a i) b)) := by
          rw [Finset.mul_sum]
      _ = _ := by rw [sum_edges_eq_parityMean X a b]
  calc (∑ b : Fin 3, ∑ i : Fin 4,
        parityProjection X ⟨i.val, by omega⟩ b *
          (X (edgeJ a i) b - parityProjection X (edgeJ a i) b))
      = ∑ b : Fin 3,
        (Real.sqrt (paritySq X 0 b) * (if b = a then (-1 : ℝ) else 1)) *
          parityMean (X - parityProjection X) 1 b := by
        apply Finset.sum_congr rfl
        intro b _
        exact h2 b
    _ = ∑ b : Fin 3,
          (Real.sqrt (paritySq X 0 b) * (if b = a then (-1 : ℝ) else 1)) *
            ((Real.sqrt (parityDen X 1) - 4) * Real.sqrt (paritySq X 1 b)) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [parityMean_offset hr hr' hdist 1 b]
    _ = ∑ b : Fin 3, (Real.sqrt (parityDen X 1) - 4) *
          ((if b = a then (-1 : ℝ) else 1) * geoMean X b) := by
        apply Finset.sum_congr rfl
        intro b _
        have hmul : Real.sqrt (paritySq X 0 b) * Real.sqrt (paritySq X 1 b) = geoMean X b := by
          rw [geoMean_eq_sqrt_mul]
        rw [← hmul]
        ring
    _ = (Real.sqrt (parityDen X 1) - 4) *
          (∑ b : Fin 3, (if b = a then (-1 : ℝ) else 1) * geoMean X b) := by
        rw [Finset.mul_sum]
    _ = (Real.sqrt (parityDen X 1) - 4) * edgeVal X a := by
        rw [sum_edge_sign_geoMean X a]

set_option maxHeartbeats 2000000 in
/-- Second half of the linear edge sum: offset at even vertex times projection at
odd vertex. -/
lemma sum_edge_second (X : Points 8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist X cubeRep < r) (a : Fin 3) :
    (∑ i : Fin 4, ⟪X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩,
        parityProjection X (edgeJ a i)⟫) =
      (Real.sqrt (parityDen X 0) - 4) * edgeVal X a := by
  have h1 : (∑ i : Fin 4, ⟪X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩,
        parityProjection X (edgeJ a i)⟫) =
      ∑ i : Fin 4, ∑ b : Fin 3,
        (X ⟨i.val, by omega⟩ b -
            parityProjection X ⟨i.val, by omega⟩ b) *
          parityProjection X (edgeJ a i) b := by
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_eq_sum_coord]
    apply Finset.sum_congr rfl
    intro b _
    simp only [PiLp.sub_apply, Pi.sub_apply]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ b : Fin 3,
      (∑ i : Fin 4, (X ⟨i.val, by omega⟩ b -
            parityProjection X ⟨i.val, by omega⟩ b) *
          parityProjection X (edgeJ a i) b) =
      (Real.sqrt (paritySq X 1 b) * (if b = a then (-1 : ℝ) else 1)) *
        parityMean (X - parityProjection X) 0 b := by
    intro b
    have hε : (if b = a then (-1 : ℝ) else 1) = 1 ∨
        (if b = a then (-1 : ℝ) else 1) = -1 := by
      by_cases hba : b = a <;> simp [hba]
    have hstep : ∀ i : Fin 4,
        (X ⟨i.val, by omega⟩ b - parityProjection X ⟨i.val, by omega⟩ b) *
          parityProjection X (edgeJ a i) b =
        (Real.sqrt (paritySq X 1 b) * (if b = a then (-1 : ℝ) else 1)) *
          (cubeSigns ⟨i.val, by omega⟩ b *
            (X ⟨i.val, by omega⟩ b - parityProjection X ⟨i.val, by omega⟩ b)) := by
      intro i
      have hcoordj : parityProjection X (edgeJ a i) b =
          cubeSigns (edgeJ a i) b * Real.sqrt (paritySq X 1 b) := by
        rw [parityProjection_signed]
        have hnot : ¬ (edgeJ a i).val < 4 := by
          have := edgeJ_val_lt a i; omega
        simp [hnot]
      rw [hcoordj, cubeSigns_eq_edgeSign_mul a i b]
      rcases hε with hε | hε <;> rw [hε] <;> ring
    calc (∑ i : Fin 4, (X ⟨i.val, by omega⟩ b -
            parityProjection X ⟨i.val, by omega⟩ b) *
          parityProjection X (edgeJ a i) b)
        = ∑ i : Fin 4, (Real.sqrt (paritySq X 1 b) * (if b = a then (-1 : ℝ) else 1)) *
            (cubeSigns ⟨i.val, by omega⟩ b *
              (X ⟨i.val, by omega⟩ b - parityProjection X ⟨i.val, by omega⟩ b)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hstep i
      _ = (Real.sqrt (paritySq X 1 b) * (if b = a then (-1 : ℝ) else 1)) *
            (∑ i : Fin 4, cubeSigns ⟨i.val, by omega⟩ b *
              (X ⟨i.val, by omega⟩ b - parityProjection X ⟨i.val, by omega⟩ b)) := by
          rw [Finset.mul_sum]
      _ = _ := by rw [sum_edges_eq_parityMean_zero X a b]
  calc (∑ b : Fin 3, ∑ i : Fin 4,
        (X ⟨i.val, by omega⟩ b - parityProjection X ⟨i.val, by omega⟩ b) *
          parityProjection X (edgeJ a i) b)
      = ∑ b : Fin 3,
        (Real.sqrt (paritySq X 1 b) * (if b = a then (-1 : ℝ) else 1)) *
          parityMean (X - parityProjection X) 0 b := by
        apply Finset.sum_congr rfl
        intro b _
        exact h2 b
    _ = ∑ b : Fin 3,
          (Real.sqrt (paritySq X 1 b) * (if b = a then (-1 : ℝ) else 1)) *
            ((Real.sqrt (parityDen X 0) - 4) * Real.sqrt (paritySq X 0 b)) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [parityMean_offset hr hr' hdist 0 b]
    _ = ∑ b : Fin 3, (Real.sqrt (parityDen X 0) - 4) *
          ((if b = a then (-1 : ℝ) else 1) * geoMean X b) := by
        apply Finset.sum_congr rfl
        intro b _
        have hmul : Real.sqrt (paritySq X 0 b) * Real.sqrt (paritySq X 1 b) = geoMean X b := by
          rw [geoMean_eq_sqrt_mul]
        rw [← hmul]
        ring
    _ = (Real.sqrt (parityDen X 0) - 4) *
          (∑ b : Fin 3, (if b = a then (-1 : ℝ) else 1) * geoMean X b) := by
        rw [Finset.mul_sum]
    _ = (Real.sqrt (parityDen X 0) - 4) * edgeVal X a := by
        rw [sum_edge_sign_geoMean X a]

lemma sum_edge_linear (X : Points 8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist X cubeRep < r) (a : Fin 3) :
    (∑ i : Fin 4,
      (⟪parityProjection X ⟨i.val, by omega⟩,
          X (edgeJ a i) - parityProjection X (edgeJ a i)⟫ +
        ⟪X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩,
          parityProjection X (edgeJ a i)⟫)) =
      ((Real.sqrt (parityDen X 0) - 4) + (Real.sqrt (parityDen X 1) - 4)) * edgeVal X a := by
  rw [Finset.sum_add_distrib, sum_edge_first X hr hr' hdist a,
    sum_edge_second X hr hr' hdist a]
  ring

set_option maxHeartbeats 2000000 in
/-- Exact decomposition of the average cube-edge inner product. -/
lemma edge_avg_decomp (X : Points 8) (hunit : UnitPoints X)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (hdist : dist X cubeRep < r) (a : Fin 3) :
    (1 / 4 : ℝ) * (∑ i : Fin 4,
        ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫) =
      (1 - parityOffsetSq X / 8) * edgeVal X a +
        (1 / 4 : ℝ) * (∑ i : Fin 4,
          ⟪X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩,
            X (edgeJ a i) - parityProjection X (edgeJ a i)⟫) := by
  have h0 : parityDen X 0 ≠ 0 := ne_of_gt (ParityAlg.parityDen_pos_of_nearCube hr hr' hdist 0)
  have h1 : parityDen X 1 ≠ 0 := ne_of_gt (ParityAlg.parityDen_pos_of_nearCube hr hr' hdist 1)
  have hsplit : (∑ i : Fin 4, ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫) =
      (∑ i : Fin 4, ⟪parityProjection X ⟨i.val, by omega⟩,
        parityProjection X (edgeJ a i)⟫) +
      (∑ i : Fin 4,
        (⟪parityProjection X ⟨i.val, by omega⟩,
            X (edgeJ a i) - parityProjection X (edgeJ a i)⟫ +
          ⟪X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩,
            parityProjection X (edgeJ a i)⟫)) +
      (∑ i : Fin 4,
        ⟪X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩,
          X (edgeJ a i) - parityProjection X (edgeJ a i)⟫) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    conv_lhs =>
      rw [show X ⟨i.val, by omega⟩ =
            parityProjection X ⟨i.val, by omega⟩ +
              (X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩) by abel]
      rw [show X (edgeJ a i) =
            parityProjection X (edgeJ a i) +
              (X (edgeJ a i) - parityProjection X (edgeJ a i)) by abel]
    simp only [inner_add_left, inner_add_right]
    ring
  have hPsum : (∑ i : Fin 4, ⟪parityProjection X ⟨i.val, by omega⟩,
        parityProjection X (edgeJ a i)⟫) = 4 * edgeVal X a := by
    have hpe : ∀ i : Fin 4, ⟪parityProjection X ⟨i.val, by omega⟩,
        parityProjection X (edgeJ a i)⟫ = edgeVal X a := fun i =>
      parityProjection_inner_edge X a i
    simp only [hpe]
    norm_num
  have hlin := sum_edge_linear X hr hr' hdist a
  have hc : (Real.sqrt (parityDen X 0) - 4) + (Real.sqrt (parityDen X 1) - 4) =
      - parityOffsetSq X / 2 := by
    have h0sum := parityDen_sqrt_sub_four_eq X h0 h1 hunit 0 hr hr' hdist
    have h1sum := parityDen_sqrt_sub_four_eq X h0 h1 hunit 1 hr hr' hdist
    have h0eq : (∑ j : Fin 4,
        ‖X ⟨4 * (0 : Fin 2).val + j.val, by omega⟩ -
          parityProjection X ⟨4 * (0 : Fin 2).val + j.val, by omega⟩‖ ^ 2) =
        ∑ j : Fin 4, ‖X ⟨j.val, by omega⟩ - parityProjection X ⟨j.val, by omega⟩‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [idx_group0 j]
    have h1eq : (∑ j : Fin 4,
        ‖X ⟨4 * (1 : Fin 2).val + j.val, by omega⟩ -
          parityProjection X ⟨4 * (1 : Fin 2).val + j.val, by omega⟩‖ ^ 2) =
        ∑ j : Fin 4, ‖X ⟨4 + j.val, by omega⟩ -
          parityProjection X ⟨4 + j.val, by omega⟩‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [idx_group1 j]
    rw [h0sum, h1sum, h0eq, h1eq]
    unfold parityOffsetSq
    rw [sum_fin8_split (fun i => ‖X i - parityProjection X i‖ ^ 2)]
    ring
  rw [hsplit, hPsum, hlin, hc]
  ring

end Sphere.Work.M574
