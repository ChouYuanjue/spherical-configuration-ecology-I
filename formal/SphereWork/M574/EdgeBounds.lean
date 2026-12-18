import SphereWork.M574.Subseq

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574

open Sphere Sphere.Tasks
open Sphere.Work.M574.ParityEdge

/-- `edgeVal` and `parityT0` are the same quantity. -/
lemma edgeVal_eq_parityT0 (Y : Points 8) (a : Fin 3) :
    edgeVal Y a = parityT0 Y a := by
  rfl

/-- `edgeVal` is invariant under `parityProjection`. -/
lemma edgeVal_parityProjection (Y : Points 8) (a : Fin 3)
    (h0 : parityDen Y 0 ≠ 0) (h1 : parityDen Y 1 ≠ 0) :
    edgeVal (parityProjection Y) a = edgeVal Y a := by
  unfold edgeVal geoMean
  rw [ParityAlg.paritySq_parityProjection Y 0 h0, ParityAlg.paritySq_parityProjection Y 1 h1]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [ParityAlg.paritySq_parityProjection Y 0 h0, ParityAlg.paritySq_parityProjection Y 1 h1]

/-- Edge deficit lower bound: feasibility `MaxLe X q` forces the ideal edge
value `edgeVal X a` to be close to `q` from below, up to `parityOffsetSq / 4`. -/
lemma deficit_lower_bound_edgeVal (X : Points 8) (hunit : UnitPoints X)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (hdist : dist X cubeRep < r)
    {q : ℝ} (hmax : MaxLe X q) (a : Fin 3) :
    - (parityOffsetSq X / 4) ≤ q - edgeVal X a := by
  have hdec := edge_avg_decomp X hunit hr hr' hdist a
  have hQ := abs_edgeQuad_le X a
  have ht := abs_edgeVal_le_one X hr hr' hdist a
  have hS : 0 ≤ parityOffsetSq X := parityOffsetSq_nonneg X
  have hQge : -(parityOffsetSq X / 2) ≤ edgeQuad X a := (abs_le.mp hQ).1
  have htle : edgeVal X a ≤ 1 := (abs_le.mp ht).2
  have hsum : (∑ i : Fin 4,
      ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫) ≤ 4 * q := by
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
  have havg : (1 / 4 : ℝ) * (∑ i : Fin 4,
      ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫) ≤ q := by nlinarith
  have hdec' : (1 / 4 : ℝ) * (∑ i : Fin 4,
      ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫) =
      (1 - parityOffsetSq X / 8) * edgeVal X a +
        (1 / 4 : ℝ) * edgeQuad X a := by
    simpa [edgeQuad] using hdec
  -- From `avg ≤ q` and `Q ≥ -S/2`, `t ≤ 1`
  have h1 : (1 - parityOffsetSq X / 8) * edgeVal X a ≤
      q + parityOffsetSq X / 8 := by
    linarith [hdec', havg, hQge]
  have h2 : (parityOffsetSq X / 8) * edgeVal X a ≤ parityOffsetSq X / 8 := by
    apply mul_le_of_le_one_right (by positivity) htle
  have hteq : edgeVal X a =
      (1 - parityOffsetSq X / 8) * edgeVal X a +
        (parityOffsetSq X / 8) * edgeVal X a := by ring
  have ht_le : edgeVal X a ≤ q + parityOffsetSq X / 4 := by
    calc edgeVal X a
        = (1 - parityOffsetSq X / 8) * edgeVal X a +
            (parityOffsetSq X / 8) * edgeVal X a := hteq
      _ ≤ (q + parityOffsetSq X / 8) + parityOffsetSq X / 8 := add_le_add h1 h2
      _ = q + parityOffsetSq X / 4 := by ring
  linarith

/-- Exact formula for the sum of the four edge deficits in direction `a`. -/
lemma deficit_sum_eq (X : Points 8) (hunit : UnitPoints X)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (hdist : dist X cubeRep < r)
    (q : ℝ) (a : Fin 3) :
    (∑ i : Fin 4,
      (q - ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫)) =
      4 * (q - edgeVal X a) + (parityOffsetSq X / 2) * edgeVal X a -
        edgeQuad X a := by
  have hdec := edge_avg_decomp X hunit hr hr' hdist a
  have hdec' : (1 / 4 : ℝ) * (∑ i : Fin 4,
      ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫) =
      (1 - parityOffsetSq X / 8) * edgeVal X a +
        (1 / 4 : ℝ) * edgeQuad X a := by
    simpa [edgeQuad] using hdec
  have hmul : (∑ i : Fin 4,
      ⟪X ⟨i.val, by omega⟩, X (edgeJ a i)⟫) =
      4 * edgeVal X a - (parityOffsetSq X / 2) * edgeVal X a + edgeQuad X a := by
    linarith [hdec']
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hmul]
  ring

/-- Eventual vanishing of the summed deficit divided by `ε`, assuming the
parity-projection deficit is `o(ε)` and the offset is `O(ε^2)`. -/
lemma deficit_sum_tendsto_zero
    (P Y : ℕ → Points 8) (ε : ℕ → ℝ) (a : Fin 3) {K C : ℝ}
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hK : 0 ≤ K) (hCpos : 0 < C) (hr' : ∀ n, C * Real.sqrt (ε n) ≤ 1 / 10)
    (hP : ∀ n, parityProjection (Y n) = P n)
    (hbase : Tendsto (fun n => ((1 / 3 - ε n) - edgeVal (P n) a) / ε n)
      atTop (𝓝 0))
    (hS : ∀ n, parityOffsetSq (Y n) ≤ K * (ε n) ^ 2)
    (hunit : ∀ n, UnitPoints (Y n))
    (hdist : ∀ n, dist (Y n) cubeRep < C * Real.sqrt (ε n)) :
    Tendsto (fun n => (∑ i : Fin 4,
      ((1 / 3 - ε n) - ⟪Y n (RowDiff.cubeEdgeL i),
        Y n (RowDiff.cubeEdgeR a i)⟫)) / ε n) atTop (𝓝 0) := by
  have hEq : ∀ n, (∑ i : Fin 4,
      ((1 / 3 - ε n) - ⟪Y n (RowDiff.cubeEdgeL i),
        Y n (RowDiff.cubeEdgeR a i)⟫)) / ε n =
      4 * (((1 / 3 - ε n) - edgeVal (P n) a) / ε n) +
        (((parityOffsetSq (Y n) / 2) * edgeVal (Y n) a -
          edgeQuad (Y n) a) / ε n) := by
    intro n
    have hεn := hε0 n
    have hrpos : 0 < C * Real.sqrt (ε n) :=
      mul_pos hCpos (Real.sqrt_pos.mpr hεn)
    have hden0 : parityDen (Y n) 0 ≠ 0 :=
      ne_of_gt (ParityAlg.parityDen_pos_of_nearCube hrpos (hr' n) (hdist n) 0)
    have hden1 : parityDen (Y n) 1 ≠ 0 :=
      ne_of_gt (ParityAlg.parityDen_pos_of_nearCube hrpos (hr' n) (hdist n) 1)
    have hev := edgeVal_parityProjection (Y n) a hden0 hden1
    have hPedge : edgeVal (P n) a = edgeVal (Y n) a := by
      rw [← hP n]
      exact hev
    have hdecomp := deficit_sum_eq (Y n) (hunit n) hrpos (hr' n) (hdist n)
      (1 / 3 - ε n) a
    have hsumEq : (∑ i : Fin 4,
        ((1 / 3 - ε n) - ⟪Y n (RowDiff.cubeEdgeL i),
          Y n (RowDiff.cubeEdgeR a i)⟫)) =
        ∑ i : Fin 4,
          ((1 / 3 - ε n) - ⟪Y n ⟨i.val, by omega⟩, Y n (edgeJ a i)⟫) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [RowDiff.cubeEdgeL, RowDiff.cubeEdgeR, edgeJ]
    rw [hsumEq, hdecomp, hPedge]
    field_simp [hεn.ne']
    ring
  -- Rewrite the target as the sum of the two pieces.
  have hcongr : (fun n => (∑ i : Fin 4,
      ((1 / 3 - ε n) - ⟪Y n (RowDiff.cubeEdgeL i),
        Y n (RowDiff.cubeEdgeR a i)⟫)) / ε n) =
      (fun n => 4 * (((1 / 3 - ε n) - edgeVal (P n) a) / ε n) +
        (((parityOffsetSq (Y n) / 2) * edgeVal (Y n) a -
          edgeQuad (Y n) a) / ε n)) := funext hEq
  rw [show (fun n => (∑ i : Fin 4,
      ((1 / 3 - ε n) - ⟪Y n (RowDiff.cubeEdgeL i),
        Y n (RowDiff.cubeEdgeR a i)⟫)) / ε n) = _ from hcongr]
  have h1 : Tendsto (fun n => 4 * (((1 / 3 - ε n) - edgeVal (P n) a) / ε n))
      atTop (𝓝 0) := by simpa using hbase.const_mul 4
  have h2 : Tendsto (fun n => ((parityOffsetSq (Y n) / 2) * edgeVal (Y n) a -
      edgeQuad (Y n) a) / ε n) atTop (𝓝 0) := by
    have hbound : ∀ᶠ n in atTop,
        |((parityOffsetSq (Y n) / 2) * edgeVal (Y n) a -
          edgeQuad (Y n) a) / ε n| ≤ K * ε n := by
      filter_upwards with n
      have hεn := hε0 n
      have hrpos : 0 < C * Real.sqrt (ε n) :=
        mul_pos hCpos (Real.sqrt_pos.mpr hεn)
      have ht := abs_edgeVal_le_one (Y n) hrpos (hr' n) (hdist n) a
      have hQ := abs_edgeQuad_le (Y n) a
      have hSnonneg := parityOffsetSq_nonneg (Y n)
      have htle : |edgeVal (Y n) a| ≤ 1 := ht
      have hQle : |edgeQuad (Y n) a| ≤ parityOffsetSq (Y n) / 2 := hQ
      have hnum : |(parityOffsetSq (Y n) / 2) * edgeVal (Y n) a -
          edgeQuad (Y n) a| ≤ parityOffsetSq (Y n) := by
        have ha := abs_sub ((parityOffsetSq (Y n) / 2) * edgeVal (Y n) a)
          (edgeQuad (Y n) a)
        have hb : |(parityOffsetSq (Y n) / 2) * edgeVal (Y n) a| ≤
            parityOffsetSq (Y n) / 2 := by
          rw [abs_mul, abs_of_nonneg (by linarith [hSnonneg] : 0 ≤ parityOffsetSq (Y n) / 2)]
          nlinarith [hSnonneg, htle, abs_nonneg (edgeVal (Y n) a)]
        linarith
      rw [abs_div, abs_of_pos hεn]
      have hSε : parityOffsetSq (Y n) / ε n ≤ K * ε n := by
        rw [div_le_iff₀ hεn]
        have h := hS n
        nlinarith [hεn, hK, sq_nonneg (ε n)]
      exact le_trans (div_le_div_of_nonneg_right hnum hεn.le) hSε
    have hlim : Tendsto (fun n => K * ε n) atTop (𝓝 0) := by
      simpa using hε.const_mul K
    have habs : Tendsto (fun n => |((parityOffsetSq (Y n) / 2) * edgeVal (Y n) a -
        edgeQuad (Y n) a) / ε n|) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg _)) hbound hlim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs, abs_div] using habs)
  simpa using h1.add h2

end Sphere.Work.M574
