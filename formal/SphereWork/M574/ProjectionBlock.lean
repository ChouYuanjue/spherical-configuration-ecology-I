import SphereWork.M574.ParityBounds

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574
open Sphere Sphere.Tasks

/-! ## Bounds for the quadratic edge term -/

/-- Sum of inner products of the offset over the four edges in direction `a`. -/
def edgeQuad (X : Points 8) (a : Fin 3) : ℝ :=
  ∑ i : Fin 4, ⟪X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩,
    X (edgeJ a i) - parityProjection X (edgeJ a i)⟫

lemma sum_edge_offset_norm_sq (X : Points 8) (a : Fin 3) :
    (∑ i : Fin 4, ‖X (edgeJ a i) - parityProjection X (edgeJ a i)‖ ^ 2) =
      ∑ j : Fin 4, ‖X ⟨4 + j.val, by omega⟩ -
        parityProjection X ⟨4 + j.val, by omega⟩‖ ^ 2 :=
  sum_fin4_edgeJ a (fun j => ‖X j - parityProjection X j‖ ^ 2)

lemma abs_edgeQuad_le (X : Points 8) (a : Fin 3) :
    |edgeQuad X a| ≤ parityOffsetSq X / 2 := by
  unfold edgeQuad
  have hterm : ∀ i : Fin 4,
      |⟪X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩,
          X (edgeJ a i) - parityProjection X (edgeJ a i)⟫| ≤
        (‖X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩‖ ^ 2 +
          ‖X (edgeJ a i) - parityProjection X (edgeJ a i)‖ ^ 2) / 2 := by
    intro i
    have h1 := abs_real_inner_le_norm
      (X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩)
      (X (edgeJ a i) - parityProjection X (edgeJ a i))
    have h2 : 0 ≤ ‖X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩‖ *
        ‖X (edgeJ a i) - parityProjection X (edgeJ a i)‖ := by positivity
    have h3 : ‖X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩‖ *
        ‖X (edgeJ a i) - parityProjection X (edgeJ a i)‖ ≤
        (‖X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩‖ ^ 2 +
          ‖X (edgeJ a i) - parityProjection X (edgeJ a i)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩‖ -
        ‖X (edgeJ a i) - parityProjection X (edgeJ a i)‖)]
    exact h1.trans h3
  calc |∑ i : Fin 4, ⟪X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩,
        X (edgeJ a i) - parityProjection X (edgeJ a i)⟫|
      ≤ ∑ i : Fin 4, |⟪X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩,
          X (edgeJ a i) - parityProjection X (edgeJ a i)⟫| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4,
        (‖X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩‖ ^ 2 +
          ‖X (edgeJ a i) - parityProjection X (edgeJ a i)‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (1 / 2) * ((∑ i : Fin 4,
          ‖X ⟨i.val, by omega⟩ - parityProjection X ⟨i.val, by omega⟩‖ ^ 2) +
        (∑ i : Fin 4,
          ‖X (edgeJ a i) - parityProjection X (edgeJ a i)‖ ^ 2)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = parityOffsetSq X / 2 := by
        rw [sum_edge_offset_norm_sq X a]
        unfold parityOffsetSq
        rw [sum_fin8_split (fun i => ‖X i - parityProjection X i‖ ^ 2)]
        ring

lemma abs_edgeVal_le_one (X : Points 8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist X cubeRep < r) (a : Fin 3) : |edgeVal X a| ≤ 1 := by
  have h0 : parityDen X 0 ≠ 0 := ne_of_gt (ParityAlg.parityDen_pos_of_nearCube hr hr' hdist 0)
  have h1 : parityDen X 1 ≠ 0 := ne_of_gt (ParityAlg.parityDen_pos_of_nearCube hr hr' hdist 1)
  rw [← parityProjection_inner_edge X a 0]
  have hbound := abs_real_inner_le_norm
    (parityProjection X ⟨(0 : Fin 4).val, by omega⟩)
    (parityProjection X (edgeJ a 0))
  have hn0 := ParityAlg.norm_parityProjection_apply X h0 h1 ⟨(0 : Fin 4).val, by omega⟩
  have hn1 := ParityAlg.norm_parityProjection_apply X h0 h1 (edgeJ a 0)
  rw [hn0, hn1, mul_one] at hbound
  exact hbound

lemma abs_edgeAvg_sub_edgeVal_le (X : Points 8) (hunit : UnitPoints X)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (hdist : dist X cubeRep < r) (a : Fin 3) :
    |(1 / 4 : ℝ) * (∑ i : Fin 4,
        ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫) - edgeVal X a| ≤
      parityOffsetSq X / 4 := by
  have hdec := edge_avg_decomp X hunit hr hr' hdist a
  have hdec' : (1 / 4 : ℝ) * (∑ i : Fin 4,
      ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫) =
      (1 - parityOffsetSq X / 8) * edgeVal X a + (1 / 4 : ℝ) * edgeQuad X a := by
    simpa [edgeQuad] using hdec
  have hQ := abs_edgeQuad_le X a
  have ht := abs_edgeVal_le_one X hr hr' hdist a
  have hS : 0 ≤ parityOffsetSq X := parityOffsetSq_nonneg X
  have hQle : edgeQuad X a ≤ parityOffsetSq X / 2 := (abs_le.mp hQ).2
  have hQge : -(parityOffsetSq X / 2) ≤ edgeQuad X a := (abs_le.mp hQ).1
  have htle : edgeVal X a ≤ 1 := (abs_le.mp ht).2
  have htge : -1 ≤ edgeVal X a := (abs_le.mp ht).1
  rw [hdec', abs_le]
  constructor <;> nlinarith

lemma edgeVal_le_of_maxLe (X : Points 8) (hunit : UnitPoints X)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (hdist : dist X cubeRep < r)
    {q : ℝ} (hmax : MaxLe X q) (hq0 : 0 ≤ q) (a : Fin 3) :
    edgeVal X a ≤ q + 100 * parityOffsetSq X := by
  have hdec := edge_avg_decomp X hunit hr hr' hdist a
  have hQ := abs_edgeQuad_le X a
  have ht := abs_edgeVal_le_one X hr hr' hdist a
  have hS : 0 ≤ parityOffsetSq X := parityOffsetSq_nonneg X
  have hQle : edgeQuad X a ≤ parityOffsetSq X / 2 := (abs_le.mp hQ).2
  have hQge : -(parityOffsetSq X / 2) ≤ edgeQuad X a := (abs_le.mp hQ).1
  have htle : edgeVal X a ≤ 1 := (abs_le.mp ht).2
  have hsum : (∑ i : Fin 4, ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫) ≤ 4 * q := by
    have hterm : ∀ i : Fin 4,
        ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫ ≤ q := by
      intro i
      apply hmax
      show (⟨i.val, by omega⟩ : Fin 8).val < (edgeJ a i).val
      have hi := i.isLt
      simp only [edgeJ]
      omega
    calc (∑ i : Fin 4, ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫)
        ≤ ∑ _i : Fin 4, q := Finset.sum_le_sum fun i _ => hterm i
      _ = 4 * q := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num
  have havg_le : (1 / 4 : ℝ) * (∑ i : Fin 4,
      ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫) ≤ q := by
    nlinarith
  -- unpack the exact decomposition
  have hlin : (1 / 4 : ℝ) * (∑ i : Fin 4,
      ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫) =
      (1 - parityOffsetSq X / 8) * edgeVal X a +
        (1 / 4 : ℝ) * edgeQuad X a := by
    simpa [edgeQuad] using hdec
  have h1 : (1 - parityOffsetSq X / 8) * edgeVal X a ≤ q + parityOffsetSq X / 8 := by
    linarith [hlin, havg_le, hQge]
  have h2 : (parityOffsetSq X / 8) * edgeVal X a ≤ parityOffsetSq X / 8 := by
    apply mul_le_of_le_one_right (by positivity) htle
  have hteq : edgeVal X a =
      (1 - parityOffsetSq X / 8) * edgeVal X a +
        (parityOffsetSq X / 8) * edgeVal X a := by ring
  calc edgeVal X a
      = (1 - parityOffsetSq X / 8) * edgeVal X a +
          (parityOffsetSq X / 8) * edgeVal X a := hteq
    _ ≤ (q + parityOffsetSq X / 8) + parityOffsetSq X / 8 := add_le_add h1 h2
    _ = q + parityOffsetSq X / 4 := by ring
    _ ≤ q + 100 * parityOffsetSq X := by nlinarith

/-! ## `parityProjection` is a configuration in the block domain -/

lemma cubeRep_inner_le_one_third {i j : Fin 8} (hij : i ≠ j) :
    ⟪cubeRep i, cubeRep j⟫ ≤ 1 / 3 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [cubeRep_inner, cubeSigns] <;> norm_num

lemma cubeRep_pairwise_dist_ge_one {i j : Fin 8} (hij : i ≠ j) :
    1 ≤ dist (cubeRep i) (cubeRep j) := by
  have hinner := cubeRep_inner_le_one_third hij
  have hsq : ‖cubeRep i - cubeRep j‖ ^ 2 =
      ‖cubeRep i‖ ^ 2 - 2 * ⟪cubeRep i, cubeRep j⟫ + ‖cubeRep j‖ ^ 2 :=
    norm_sub_sq_real _ _
  have hnorm : ‖cubeRep i - cubeRep j‖ ^ 2 = 4 / 3 - 2 * (⟪cubeRep i, cubeRep j⟫ - 1 / 3) := by
    rw [hsq]
    have hi := cubeRep_unit i
    have hj := cubeRep_unit j
    rw [hi, hj]
    ring
  have hnonneg : 0 ≤ 4 / 3 - 2 * (⟪cubeRep i, cubeRep j⟫ - 1 / 3) := by linarith
  have hge : (1 : ℝ) ^ 2 ≤ ‖cubeRep i - cubeRep j‖ ^ 2 := by
    rw [hnorm]
    linarith [show ⟪cubeRep i, cubeRep j⟫ ≤ 1 / 3 from hinner]
  rw [dist_eq_norm]
  have hnorm_nonneg : 0 ≤ ‖cubeRep i - cubeRep j‖ := norm_nonneg _
  nlinarith

lemma parityProjection_injective_of_dist {X : Points 8}
    (hdistP : dist (parityProjection X) cubeRep < 1 / 2) :
    Function.Injective (parityProjection X) := by
  intro i j hij
  by_contra hne
  have hsep := cubeRep_pairwise_dist_ge_one hne
  have hdi : dist (parityProjection X i) (cubeRep i) < 1 / 2 := by
    have h := (dist_pi_lt_iff (by norm_num : (0:ℝ) < 1 / 2)).mp hdistP i
    simpa [dist_comm] using h
  have hdj : dist (parityProjection X j) (cubeRep j) < 1 / 2 := by
    have h := (dist_pi_lt_iff (by norm_num : (0:ℝ) < 1 / 2)).mp hdistP j
    simpa [dist_comm] using h
  have htri1 : dist (cubeRep i) (cubeRep j) ≤
      dist (cubeRep i) (parityProjection X i) +
        dist (parityProjection X i) (parityProjection X j) +
        dist (parityProjection X j) (cubeRep j) := by
    calc dist (cubeRep i) (cubeRep j)
        ≤ dist (cubeRep i) (parityProjection X i) + dist (parityProjection X i) (cubeRep j) :=
          dist_triangle _ _ _
      _ ≤ dist (cubeRep i) (parityProjection X i) +
            (dist (parityProjection X i) (parityProjection X j) +
              dist (parityProjection X j) (cubeRep j)) := by
          gcongr; exact dist_triangle _ _ _
      _ = _ := by ring
  have hdi' : dist (cubeRep i) (parityProjection X i) < 1 / 2 := by
    rw [dist_comm]; exact hdi
  have hPij : dist (parityProjection X i) (parityProjection X j) = 0 := by
    rw [hij, dist_self]
  linarith [hsep, hdi', hdj, hPij, htri1]

/-- A concrete zero-sum four-subset: the even parity vertices. -/
def evenFinset : Finset (Fin 8) :=
  Finset.univ.image (fun j : Fin 4 => (⟨j.val, by omega⟩ : Fin 8))

lemma evenFinset_mem_fourSubsets : evenFinset ∈ fourSubsets := by
  rw [fourSubsets, Finset.mem_powersetCard]
  refine ⟨by simp [evenFinset], ?_⟩
  rw [evenFinset, Finset.card_image_of_injective]
  · simp
  · intro x y h
    exact Fin.ext (by simpa using congrArg Fin.val h)

lemma sum_evenFinset_parityProjection (X : Points 8) :
    (∑ i ∈ evenFinset, parityProjection X i) = 0 := by
  apply PiLp.ext
  intro a
  simp only [PiLp.zero_apply]
  change (∑ i ∈ evenFinset, parityProjection X i a) = 0
  rw [evenFinset, Finset.sum_image]
  · have hsum := sum_group_signs_one 0 a
    calc (∑ j : Fin 4, parityProjection X ⟨j.val, by omega⟩ a)
        = ∑ j : Fin 4, cubeSigns ⟨j.val, by omega⟩ a * Real.sqrt (paritySq X 0 a) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [parityProjection_signed]
          have hlt : (⟨j.val, by omega⟩ : Fin 8).val < 4 := j.isLt
          simp [hlt]
      _ = (∑ j : Fin 4, cubeSigns ⟨j.val, by omega⟩ a) * Real.sqrt (paritySq X 0 a) := by
          rw [Finset.sum_mul]
      _ = 0 := by
          have hs : (∑ j : Fin 4, cubeSigns ⟨j.val, by omega⟩ a) = 0 := by
            rw [show (∑ j : Fin 4, cubeSigns ⟨j.val, by omega⟩ a) =
                ∑ j : Fin 4, cubeSigns ⟨4 * (0 : Fin 2).val + j.val, by omega⟩ a from by
              apply Finset.sum_congr rfl
              intro j _
              rw [idx_group0 j]]
            exact sum_group_signs_one 0 a
          rw [hs, zero_mul]
  · intro x _ y _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)

lemma parityProjection_zeroBlock (X : Points 8) :
    zeroBlock (parityProjection X) :=
  ⟨evenFinset, evenFinset_mem_fourSubsets, sum_evenFinset_parityProjection X⟩

set_option maxHeartbeats 4000000 in
lemma cubeRep_inner_le_neg_third_of_not_edge {i j : Fin 8} (hij : i ≠ j)
    (hnot : ¬ (((i.val < 4 ∧ ∃ a : Fin 3, ∃ i0 : Fin 4,
        i = ⟨i0.val, by omega⟩ ∧ j = edgeJ a i0) ∨
      (j.val < 4 ∧ ∃ a : Fin 3, ∃ i0 : Fin 4,
        j = ⟨i0.val, by omega⟩ ∧ i = edgeJ a i0)))) :
    ⟪cubeRep i, cubeRep j⟫ ≤ -1 / 3 := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, cubeRep_inner, cubeSigns] at *
  all_goals
    first
    | (exfalso; exact hij rfl)
    | (exfalso; exact hnot (by decide))
    | norm_num

/-- Main structural statement: the parity projection lies in the block domain
with a slightly increased cap `q + 100 * parityOffsetSq`. -/
theorem parityProjection_blockDomain (X : Points 8) (hunit : UnitPoints X)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (hdist : dist X cubeRep < r)
    {q : ℝ} (hmax : MaxLe X q) (hq0 : 0 ≤ q)
    (hdistP : dist (parityProjection X) cubeRep ≤ 1 / 10) :
    blockDomain (parityProjection X) (q + 100 * parityOffsetSq X) := by
  have h0 : parityDen X 0 ≠ 0 := ne_of_gt (ParityAlg.parityDen_pos_of_nearCube hr hr' hdist 0)
  have h1 : parityDen X 1 ≠ 0 := ne_of_gt (ParityAlg.parityDen_pos_of_nearCube hr hr' hdist 1)
  refine ⟨?_, ?_, ?_, parityProjection_zeroBlock X⟩
  · refine ⟨parityProjection_injective_of_dist (lt_of_le_of_lt hdistP (by norm_num)), ?_⟩
    exact ParityAlg.unitPoints_parityProjection X h0 h1
  · exact ParityAlg.centered_parityProjection X
  · intro i j hij
    by_cases hedge : i.val < 4 ∧ ∃ a : Fin 3, ∃ i0 : Fin 4,
        i = ⟨i0.val, by omega⟩ ∧ j = edgeJ a i0
    · obtain ⟨hi4, a, i0, hiEq, hjEq⟩ := hedge
      have hval := edgeVal_le_of_maxLe X hunit hr hr' hdist hmax hq0 a
      rw [hiEq, hjEq, parityProjection_inner_edge]
      exact hval
    · by_cases hedge' : j.val < 4 ∧ ∃ a : Fin 3, ∃ i0 : Fin 4,
          j = ⟨i0.val, by omega⟩ ∧ i = edgeJ a i0
      · exfalso
        obtain ⟨hj4, a, i0, hjEq, hiEq⟩ := hedge'
        have hile := edgeJ_val_lt a i0
        rw [← hiEq] at hile
        omega
      · have hne : i ≠ j := ne_of_lt hij
        have hinnerCube := cubeRep_inner_le_neg_third_of_not_edge hne
          (by
            intro h
            rcases h with h | h
            · exact hedge h
            · exact hedge' h)
        -- compare P inner with cubeRep inner
        have hPi : ‖parityProjection X i - cubeRep i‖ ≤ 1 / 10 := by
          have h := dist_le_pi_dist (parityProjection X) cubeRep i
          rw [dist_eq_norm] at h
          exact le_trans h hdistP
        have hPj : ‖parityProjection X j - cubeRep j‖ ≤ 1 / 10 := by
          have h := dist_le_pi_dist (parityProjection X) cubeRep j
          rw [dist_eq_norm] at h
          exact le_trans h hdistP
        have hPiunit : ‖parityProjection X i‖ = 1 :=
          ParityAlg.norm_parityProjection_apply X h0 h1 i
        have hPjunit : ‖parityProjection X j‖ = 1 :=
          ParityAlg.norm_parityProjection_apply X h0 h1 j
        have hrunit := cubeRep_unit i
        have hrjunit := cubeRep_unit j
        have hdiff : ⟪parityProjection X i, parityProjection X j⟫ =
            ⟪cubeRep i, cubeRep j⟫ +
              ⟪cubeRep i, parityProjection X j - cubeRep j⟫ +
              ⟪parityProjection X i - cubeRep i, cubeRep j⟫ +
              ⟪parityProjection X i - cubeRep i, parityProjection X j - cubeRep j⟫ := by
          conv_lhs =>
            rw [show parityProjection X i = cubeRep i +
                (parityProjection X i - cubeRep i) by abel]
            rw [show parityProjection X j = cubeRep j +
                (parityProjection X j - cubeRep j) by abel]
          simp only [inner_add_left, inner_add_right]
          ring
        have hb1 : |⟪cubeRep i, parityProjection X j - cubeRep j⟫| ≤ 1 / 10 := by
          have h := abs_real_inner_le_norm (cubeRep i)
            (parityProjection X j - cubeRep j)
          rw [hrunit, one_mul] at h
          exact le_trans h hPj
        have hb2 : |⟪parityProjection X i - cubeRep i, cubeRep j⟫| ≤ 1 / 10 := by
          have h := abs_real_inner_le_norm (parityProjection X i - cubeRep i)
            (cubeRep j)
          rw [hrjunit, mul_one] at h
          exact le_trans h hPi
        have hb3 : |⟪parityProjection X i - cubeRep i,
            parityProjection X j - cubeRep j⟫| ≤ 1 / 100 := by
          have h := abs_real_inner_le_norm (parityProjection X i - cubeRep i)
            (parityProjection X j - cubeRep j)
          have h1n : 0 ≤ ‖parityProjection X i - cubeRep i‖ := norm_nonneg _
          have h2n : 0 ≤ ‖parityProjection X j - cubeRep j‖ := norm_nonneg _
          nlinarith
        rw [hdiff]
        have h1le := (abs_le.mp hb1).2
        have h2le := (abs_le.mp hb2).2
        have h3le := (abs_le.mp hb3).2
        have hS : 0 ≤ parityOffsetSq X := parityOffsetSq_nonneg X
        nlinarith [hinnerCube, h1le, h2le, h3le, hq0, hS]
