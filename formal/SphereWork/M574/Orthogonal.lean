import SphereWork.M574.FrameLimit

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574

open Sphere Sphere.Tasks
open Sphere.Work.M574.ParityEdge

/-- Signed coordinate of a velocity. -/
def signedCoordV (v : Points 8) (a : Fin 3) (i : Fin 8) : ℝ :=
  cubeSigns i a * v i a

/-- Velocity constant in signed coordinates on each parity group. -/
def cubeFixedV (v : Points 8) : Prop :=
  ∀ i j : Fin 8, (i.val < 4 ↔ j.val < 4) → ∀ a : Fin 3,
    signedCoordV v a i = signedCoordV v a j

lemma cubeSigns_sqV (i : Fin 8) (a : Fin 3) : cubeSigns i a * cubeSigns i a = 1 := by
  fin_cases i <;> fin_cases a <;> norm_num [cubeSigns]

lemma cubeFixedV_coord {w : Points 8} (hw : cubeFixedV w) (i : Fin 8) (a : Fin 3) :
    w i a = cubeSigns i a * signedCoordV w a (if i.val < 4 then (0 : Fin 8) else 4) := by
  have h := hw i (if i.val < 4 then (0 : Fin 8) else 4)
    (by fin_cases i <;> decide) a
  unfold signedCoordV at h ⊢
  have hs := cubeSigns_sqV i a
  calc w i a = (cubeSigns i a * cubeSigns i a) * w i a := by rw [hs, one_mul]
    _ = cubeSigns i a * (cubeSigns i a * w i a) := by ring
    _ = cubeSigns i a * (cubeSigns (if i.val < 4 then (0 : Fin 8) else 4) a *
          w (if i.val < 4 then (0 : Fin 8) else 4) a) := by rw [h]

/-- Inner product with a fixed velocity on one parity group. -/
lemma inner_sub_parityProjection_group0 (Y w : Points 8) (hw : cubeFixedV w) :
    (∑ j : Fin 4, ⟪Y ⟨j.val, by omega⟩ - parityProjection Y ⟨j.val, by omega⟩,
        w ⟨j.val, by omega⟩⟫) =
      ∑ a : Fin 3, signedCoordV w a 0 *
        parityMean (Y - parityProjection Y) 0 a := by
  have hpt : ∀ j : Fin 4,
      ⟪Y ⟨j.val, by omega⟩ - parityProjection Y ⟨j.val, by omega⟩,
        w ⟨j.val, by omega⟩⟫ =
      ∑ b : Fin 3, (Y ⟨j.val, by omega⟩ b - parityProjection Y ⟨j.val, by omega⟩ b) *
        (cubeSigns ⟨j.val, by omega⟩ b * signedCoordV w b 0) := by
    intro j
    rw [inner_eq_sum_coord]
    apply Finset.sum_congr rfl
    intro b _
    have hwj := cubeFixedV_coord hw ⟨j.val, by omega⟩ b
    have hi : (⟨j.val, by omega⟩ : Fin 8).val < 4 := j.isLt
    simp only [hi, if_true] at hwj
    rw [hwj]
    simp only [PiLp.sub_apply]
  calc (∑ j : Fin 4, ⟪Y ⟨j.val, by omega⟩ - parityProjection Y ⟨j.val, by omega⟩,
        w ⟨j.val, by omega⟩⟫)
      = ∑ j : Fin 4, ∑ b : Fin 3,
          (Y ⟨j.val, by omega⟩ b - parityProjection Y ⟨j.val, by omega⟩ b) *
            (cubeSigns ⟨j.val, by omega⟩ b * signedCoordV w b 0) := by
        apply Finset.sum_congr rfl; intro j _; exact hpt j
    _ = ∑ b : Fin 3, ∑ j : Fin 4,
          (Y ⟨j.val, by omega⟩ b - parityProjection Y ⟨j.val, by omega⟩ b) *
            (cubeSigns ⟨j.val, by omega⟩ b * signedCoordV w b 0) := Finset.sum_comm
    _ = ∑ b : Fin 3, signedCoordV w b 0 *
          (∑ j : Fin 4, cubeSigns ⟨j.val, by omega⟩ b *
            (Y ⟨j.val, by omega⟩ b - parityProjection Y ⟨j.val, by omega⟩ b)) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = ∑ b : Fin 3, signedCoordV w b 0 *
          parityMean (Y - parityProjection Y) 0 b := by
        apply Finset.sum_congr rfl
        intro b _
        rw [parityMean_zero_eq_sum]
        simp [PiLp.sub_apply]

lemma inner_sub_parityProjection_group1 (Y w : Points 8) (hw : cubeFixedV w) :
    (∑ j : Fin 4, ⟪Y ⟨4 + j.val, by omega⟩ - parityProjection Y ⟨4 + j.val, by omega⟩,
        w ⟨4 + j.val, by omega⟩⟫) =
      ∑ a : Fin 3, signedCoordV w a 4 *
        parityMean (Y - parityProjection Y) 1 a := by
  have hpt : ∀ j : Fin 4,
      ⟪Y ⟨4 + j.val, by omega⟩ - parityProjection Y ⟨4 + j.val, by omega⟩,
        w ⟨4 + j.val, by omega⟩⟫ =
      ∑ b : Fin 3, (Y ⟨4 + j.val, by omega⟩ b - parityProjection Y ⟨4 + j.val, by omega⟩ b) *
        (cubeSigns ⟨4 + j.val, by omega⟩ b * signedCoordV w b 4) := by
    intro j
    rw [inner_eq_sum_coord]
    apply Finset.sum_congr rfl
    intro b _
    have hwj := cubeFixedV_coord hw ⟨4 + j.val, by omega⟩ b
    have hi : ¬ (⟨4 + j.val, by omega⟩ : Fin 8).val < 4 := by simp
    simp only [hi, if_false] at hwj
    rw [hwj]
    simp only [PiLp.sub_apply]
  calc (∑ j : Fin 4, ⟪Y ⟨4 + j.val, by omega⟩ - parityProjection Y ⟨4 + j.val, by omega⟩,
        w ⟨4 + j.val, by omega⟩⟫)
      = ∑ j : Fin 4, ∑ b : Fin 3,
          (Y ⟨4 + j.val, by omega⟩ b - parityProjection Y ⟨4 + j.val, by omega⟩ b) *
            (cubeSigns ⟨4 + j.val, by omega⟩ b * signedCoordV w b 4) := by
        apply Finset.sum_congr rfl; intro j _; exact hpt j
    _ = ∑ b : Fin 3, ∑ j : Fin 4,
          (Y ⟨4 + j.val, by omega⟩ b - parityProjection Y ⟨4 + j.val, by omega⟩ b) *
            (cubeSigns ⟨4 + j.val, by omega⟩ b * signedCoordV w b 4) := Finset.sum_comm
    _ = ∑ b : Fin 3, signedCoordV w b 4 *
          (∑ j : Fin 4, cubeSigns ⟨4 + j.val, by omega⟩ b *
            (Y ⟨4 + j.val, by omega⟩ b - parityProjection Y ⟨4 + j.val, by omega⟩ b)) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = ∑ b : Fin 3, signedCoordV w b 4 *
          parityMean (Y - parityProjection Y) 1 b := by
        apply Finset.sum_congr rfl
        intro b _
        rw [parityMean_one_eq_sum]
        simp [PiLp.sub_apply]

/-- Inner product of `Y - parityProjection Y` with a fixed velocity is `O(S)`. -/
lemma inner_sub_parityProjection_cubeFixed_bound
    (Y : Points 8) (hunit : UnitPoints Y) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist Y cubeRep < r) (w : Points 8) (hw : cubeFixedV w) :
    |∑ i : Fin 8, ⟪Y i - parityProjection Y i, w i⟫| ≤
      (∑ k : Fin 2, ∑ a : Fin 3, |signedCoordV w a (if k = 0 then (0 : Fin 8) else 4)|) *
        parityOffsetSq Y := by
  have h0 : parityDen Y 0 ≠ 0 :=
    ne_of_gt (ParityAlg.parityDen_pos_of_nearCube hr hr' hdist 0)
  have h1 : parityDen Y 1 ≠ 0 :=
    ne_of_gt (ParityAlg.parityDen_pos_of_nearCube hr hr' hdist 1)
  have hsplit : (∑ i : Fin 8, ⟪Y i - parityProjection Y i, w i⟫) =
      ∑ k : Fin 2, ∑ a : Fin 3,
        signedCoordV w a (if k = 0 then (0 : Fin 8) else 4) *
          parityMean (Y - parityProjection Y) k a := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [sum_fin8_split]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, h10, if_false, if_true]
    rw [inner_sub_parityProjection_group0 Y w hw, inner_sub_parityProjection_group1 Y w hw]
  -- bound each group sum
  let S : Fin 2 → ℝ := fun k =>
    ∑ j : Fin 4, ‖Y ⟨4 * k.val + j.val, by omega⟩ -
      parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ ^ 2
  have hS_nonneg : ∀ k, 0 ≤ S k := fun k =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hS_le : ∀ k, S k ≤ parityOffsetSq Y := by
    intro k
    unfold parityOffsetSq
    rw [sum_fin8_split]
    have hsum2 : (∑ j : Fin 4, ‖Y ⟨4 * k.val + j.val, by omega⟩ -
        parityProjection Y ⟨4 * k.val + j.val, by omega⟩‖ ^ 2) ≤
        (∑ j : Fin 4, ‖Y ⟨j.val, by omega⟩ -
          parityProjection Y ⟨j.val, by omega⟩‖ ^ 2) +
        (∑ j : Fin 4, ‖Y ⟨4 + j.val, by omega⟩ -
          parityProjection Y ⟨4 + j.val, by omega⟩‖ ^ 2) := by
      fin_cases k
      · simp only [Fin.val_zero, mul_zero, zero_add]
        have hnn : 0 ≤ ∑ j : Fin 4, ‖Y ⟨4 + j.val, by omega⟩ -
            parityProjection Y ⟨4 + j.val, by omega⟩‖ ^ 2 :=
          Finset.sum_nonneg fun j _ => sq_nonneg _
        linarith
      · simp only [Fin.val_one, mul_one]
        have hnn : 0 ≤ ∑ j : Fin 4, ‖Y ⟨j.val, by omega⟩ -
            parityProjection Y ⟨j.val, by omega⟩‖ ^ 2 :=
          Finset.sum_nonneg fun j _ => sq_nonneg _
        linarith
    exact hsum2
  have hmean (k : Fin 2) (a : Fin 3) :
      |parityMean (Y - parityProjection Y) k a| ≤ S k / 2 := by
    rw [parityMean_offset hr hr' hdist k a]
    have hsub := parityDen_sqrt_sub_four_eq Y h0 h1 hunit k hr hr' hdist
    have hrew : (Real.sqrt (parityDen Y k) - 4) * Real.sqrt (paritySq Y k a) =
        -(S k / 2) * Real.sqrt (paritySq Y k a) := by
      rw [hsub]
      simp only [S]
      ring
    rw [hrew, abs_mul, abs_neg, abs_of_nonneg (by linarith [hS_nonneg k] : 0 ≤ S k / 2)]
    have hsqle : |Real.sqrt (paritySq Y k a)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have h := paritySq_le_one Y k a
      have hnn := paritySq_nonneg Y k a
      calc Real.sqrt (paritySq Y k a) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h
        _ = 1 := by simp
    nlinarith [hS_nonneg k, hsqle, abs_nonneg (Real.sqrt (paritySq Y k a))]
  -- final estimate
  rw [hsplit]
  calc |∑ k : Fin 2, ∑ a : Fin 3,
        signedCoordV w a (if k = 0 then (0 : Fin 8) else 4) *
          parityMean (Y - parityProjection Y) k a|
      ≤ ∑ k : Fin 2, |∑ a : Fin 3,
          signedCoordV w a (if k = 0 then (0 : Fin 8) else 4) *
            parityMean (Y - parityProjection Y) k a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 2, ∑ a : Fin 3,
          |signedCoordV w a (if k = 0 then (0 : Fin 8) else 4)| * (S k / 2) := by
        apply Finset.sum_le_sum
        intro k _
        calc |∑ a : Fin 3, signedCoordV w a (if k = 0 then (0 : Fin 8) else 4) *
              parityMean (Y - parityProjection Y) k a|
            ≤ ∑ a : Fin 3, |signedCoordV w a (if k = 0 then (0 : Fin 8) else 4) *
                parityMean (Y - parityProjection Y) k a| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Fin 3,
                |signedCoordV w a (if k = 0 then (0 : Fin 8) else 4)| * (S k / 2) := by
              apply Finset.sum_le_sum
              intro a _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hmean k a) (abs_nonneg _)
    _ ≤ (∑ k : Fin 2, ∑ a : Fin 3,
          |signedCoordV w a (if k = 0 then (0 : Fin 8) else 4)|) * parityOffsetSq Y := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro a _
        have hSle := hS_le k
        have hc := abs_nonneg (signedCoordV w a (if k = 0 then (0 : Fin 8) else 4))
        nlinarith [hS_nonneg k, parityOffsetSq_nonneg Y]

/-- A limiting offset `Wlim` is orthogonal to every fixed velocity. -/
lemma inner_Wlim_cubeFixed_eq_zero
    (Y : ℕ → Points 8) (Wlim w : Points 8) (ε : ℕ → ℝ) {C : ℝ}
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hCpos : 0 < C) (hr' : ∀ n, C * Real.sqrt (ε n) ≤ 1 / 10)
    (hunit : ∀ n, UnitPoints (Y n))
    (hdist : ∀ n, dist (Y n) cubeRep < C * Real.sqrt (ε n))
    (hdistP : ∀ n, dist (Y n) (parityProjection (Y n)) ≤ C * ε n)
    (hWlim : ∀ i : Fin 8, Tendsto (fun n => (ε n)⁻¹ • (Y n i - parityProjection (Y n) i))
      atTop (𝓝 (Wlim i)))
    (hw : cubeFixedV w) :
    (∑ i : Fin 8, ⟪Wlim i, w i⟫) = 0 := by
  -- bound the inner product at finite n
  let K : ℝ := ∑ k : Fin 2, ∑ a : Fin 3,
    |signedCoordV w a (if k = 0 then (0 : Fin 8) else 4)|
  have hK : 0 ≤ K := by
    unfold K
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ => abs_nonneg _
  have hfin : ∀ n, |∑ i : Fin 8, ⟪(ε n)⁻¹ • (Y n i - parityProjection (Y n) i), w i⟫| ≤
      K * (8 * C ^ 2) * ε n := by
    intro n
    have hεn := hε0 n
    have hrpos : 0 < C * Real.sqrt (ε n) :=
      mul_pos hCpos (Real.sqrt_pos.mpr hεn)
    have hb := inner_sub_parityProjection_cubeFixed_bound (Y n) (hunit n) hrpos (hr' n)
      (hdist n) w hw
    have hSbound : parityOffsetSq (Y n) ≤ 8 * (C * ε n) ^ 2 := by
      calc parityOffsetSq (Y n) ≤ 8 * (dist (Y n) (parityProjection (Y n))) ^ 2 :=
            parityOffsetSq_le_dist (Y n)
        _ ≤ 8 * (C * ε n) ^ 2 := by gcongr; exact hdistP n
    have hlin : (∑ i : Fin 8, ⟪(ε n)⁻¹ • (Y n i - parityProjection (Y n) i), w i⟫) =
        (ε n)⁻¹ * (∑ i : Fin 8, ⟪Y n i - parityProjection (Y n) i, w i⟫) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_smul_left]
      simp
    rw [hlin, abs_mul, abs_inv, abs_of_pos hεn]
    have hb' : |∑ i : Fin 8, ⟪Y n i - parityProjection (Y n) i, w i⟫| ≤
        K * (8 * (C * ε n) ^ 2) := by
      have := le_trans hb (mul_le_mul_of_nonneg_left hSbound hK)
      simpa [K, mul_assoc] using this
    calc (ε n)⁻¹ * |∑ i : Fin 8, ⟪Y n i - parityProjection (Y n) i, w i⟫|
        ≤ (ε n)⁻¹ * (K * (8 * (C * ε n) ^ 2)) :=
          mul_le_mul_of_nonneg_left hb' (inv_nonneg.mpr hεn.le)
      _ = K * (8 * C ^ 2) * ε n := by
          field_simp [hεn.ne']
  -- Tendsto of the finite inner products
  have hlim : Tendsto (fun n => ∑ i : Fin 8,
      ⟪(ε n)⁻¹ • (Y n i - parityProjection (Y n) i), w i⟫) atTop
      (𝓝 (∑ i : Fin 8, ⟪Wlim i, w i⟫)) := by
    have hterm : ∀ i : Fin 8, Tendsto (fun n =>
        ⟪(ε n)⁻¹ • (Y n i - parityProjection (Y n) i), w i⟫) atTop
        (𝓝 (⟪Wlim i, w i⟫)) := by
      intro i
      exact (hWlim i).inner tendsto_const_nhds
    exact tendsto_sum_finset (Finset.univ : Finset (Fin 8)) (fun i _ => hterm i)
  have hzero : Tendsto (fun n => ∑ i : Fin 8,
      ⟪(ε n)⁻¹ • (Y n i - parityProjection (Y n) i), w i⟫) atTop (𝓝 0) := by
    have hbound : ∀ᶠ n in atTop, |∑ i : Fin 8,
        ⟪(ε n)⁻¹ • (Y n i - parityProjection (Y n) i), w i⟫| ≤
          K * (8 * C ^ 2) * ε n := Eventually.of_forall hfin
    have hlim2 : Tendsto (fun n => K * (8 * C ^ 2) * ε n) atTop (𝓝 0) := by
      simpa using hε.const_mul (K * (8 * C ^ 2))
    have habs := squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg _)) hbound hlim2
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  exact tendsto_nhds_unique hlim hzero

end Sphere.Work.M574
