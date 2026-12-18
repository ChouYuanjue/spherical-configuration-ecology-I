import SphereWork.M574.Basic
import SphereWork.M574.ParityAlg
import SphereWork.M574.ProjectionAlg
import SphereWork.M574.MoreProps
import SphereWork.M574.Comparability
import SphereWork.M574.ShapeInvariance

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574
open Sphere Sphere.Tasks

/-- Geometric mean of the two parity squared coordinates. -/
def geoMean (X : Points 8) (a : Fin 3) : ℝ :=
  Real.sqrt (paritySq X 0 a * paritySq X 1 a)

/-- Ideal cube-edge inner product in direction `a`. -/
def edgeVal (X : Points 8) (a : Fin 3) : ℝ :=
  (∑ b : Fin 3, geoMean X b) - 2 * geoMean X a

/-- The cube edge in direction `a` starting from the even vertex `i`. -/
def edgeJ (a : Fin 3) (i : Fin 4) : Fin 8 :=
  ⟨4 + ((i.val ^^^ (a.val + 1)) % 4), by omega⟩

lemma edgeJ_val_lt (a : Fin 3) (i : Fin 4) : 4 ≤ (edgeJ a i).val := by
  simp [edgeJ]

lemma edgeJ_val_ge8 (a : Fin 3) (i : Fin 4) : (edgeJ a i).val < 8 := by
  simp [edgeJ]; omega

lemma cubeSigns_edge_sign (a : Fin 3) (i : Fin 4) (b : Fin 3) :
    cubeSigns ⟨i.val, by omega⟩ b * cubeSigns (edgeJ a i) b =
      if b = a then -1 else 1 := by
  fin_cases a <;> fin_cases i <;> fin_cases b <;>
    norm_num [edgeJ, cubeSigns]

lemma geoMean_nonneg (X : Points 8) (a : Fin 3) : 0 ≤ geoMean X a :=
  Real.sqrt_nonneg _

lemma geoMean_sq (X : Points 8) (a : Fin 3) :
    geoMean X a ^ 2 = paritySq X 0 a * paritySq X 1 a := by
  rw [geoMean, Real.sq_sqrt (mul_nonneg (paritySq_nonneg X 0 a) (paritySq_nonneg X 1 a))]


lemma sum_fin8_split (f : Fin 8 → ℝ) :
    (∑ i : Fin 8, f i) =
      (∑ j : Fin 4, f ⟨j.val, by omega⟩) +
      (∑ j : Fin 4, f ⟨4 + j.val, by omega⟩) := by
  simp [Fin.sum_univ_eight, Fin.sum_univ_four]
  ring

lemma geoMean_eq_sqrt_mul (X : Points 8) (a : Fin 3) :
    geoMean X a = Real.sqrt (paritySq X 0 a) * Real.sqrt (paritySq X 1 a) := by
  rw [geoMean, Real.sqrt_mul (paritySq_nonneg X 0 a)]

lemma parityProjection_signed (X : Points 8) (i : Fin 8) (a : Fin 3) :
    parityProjection X i a =
      cubeSigns i a * Real.sqrt (paritySq X (if i.val < 4 then 0 else 1) a) :=
  ParityAlg.parityProjection_apply X i a

lemma parityProjection_inner_edge (X : Points 8) (a : Fin 3) (i : Fin 4) :
    ⟪parityProjection X ⟨i.val, by omega⟩, parityProjection X (edgeJ a i)⟫ = edgeVal X a := by
  rw [inner_coord3]
  unfold edgeVal geoMean
  rw [Fin.sum_univ_three]
  have hi : (if (⟨i.val, by omega⟩ : Fin 8).val < 4 then (0 : Fin 2) else 1) = 0 := by
    simp
  have hj : (if (edgeJ a i).val < 4 then (0 : Fin 2) else 1) = 1 := by
    have h := edgeJ_val_lt a i
    simp [h]
  simp only [parityProjection_signed, hi, hj]
  have hsq0 : ∀ b : Fin 3, Real.sqrt (paritySq X 0 b) * Real.sqrt (paritySq X 0 b) = paritySq X 0 b :=
    fun b => Real.mul_self_sqrt (paritySq_nonneg X 0 b)
  have hsq1 : ∀ b : Fin 3, Real.sqrt (paritySq X 1 b) * Real.sqrt (paritySq X 1 b) = paritySq X 1 b :=
    fun b => Real.mul_self_sqrt (paritySq_nonneg X 1 b)
  have hmul : ∀ b : Fin 3, Real.sqrt (paritySq X 0 b) * Real.sqrt (paritySq X 1 b) = geoMean X b := by
    intro b; rw [geoMean_eq_sqrt_mul, mul_comm]
  have hterm : ∀ b : Fin 3,
      (cubeSigns ⟨i.val, by omega⟩ b * Real.sqrt (paritySq X 0 b)) *
        (cubeSigns (edgeJ a i) b * Real.sqrt (paritySq X 1 b)) =
      (if b = a then -1 else 1) * geoMean X b := by
    intro b
    have hs := cubeSigns_edge_sign a i b
    calc (cubeSigns ⟨i.val, by omega⟩ b * Real.sqrt (paritySq X 0 b)) *
          (cubeSigns (edgeJ a i) b * Real.sqrt (paritySq X 1 b))
        = (cubeSigns ⟨i.val, by omega⟩ b * cubeSigns (edgeJ a i) b) *
            (Real.sqrt (paritySq X 0 b) * Real.sqrt (paritySq X 1 b)) := by ring
      _ = (if b = a then -1 else 1) * geoMean X b := by rw [hs, hmul b]
  simp only [hterm]
  fin_cases a <;> simp [Fin.sum_univ_three, geoMean] <;> try ring

lemma sum_paritySq_cubeA (X : Points 8) (h0 : parityDen X 0 ≠ 0) (h1 : parityDen X 1 ≠ 0) :
    (∑ a : Fin 3, cubeA X a) = 0 := by
  unfold cubeA
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_paritySq X 0 h0, sum_paritySq X 1 h1]
  norm_num

lemma sum_paritySq_cubeD (X : Points 8) (h0 : parityDen X 0 ≠ 0) (h1 : parityDen X 1 ≠ 0) :
    (∑ a : Fin 3, cubeD X a) = 0 := by
  unfold cubeD
  rw [Finset.sum_sub_distrib, sum_paritySq X 0 h0, sum_paritySq X 1 h1]
  norm_num

/-- Covariance matrix entry of the parity projection. -/
lemma parityProjection_cov (X : Points 8) (h0 : parityDen X 0 ≠ 0) (h1 : parityDen X 1 ≠ 0)
    (a b : Fin 3) :
    (∑ i : Fin 8, parityProjection X i a * parityProjection X i b) =
      if a = b then 4 * (paritySq X 0 a + paritySq X 1 a) else 0 := by
  by_cases hab : a = b
  · subst b
    simp only [if_true]
    rw [sum_fin8_split]
    have hb0 : ∀ j : Fin 4,
        parityProjection X ⟨j.val, by omega⟩ a *
          parityProjection X ⟨j.val, by omega⟩ a = paritySq X 0 a := by
      intro j
      rw [parityProjection_signed]
      have hlt : (⟨j.val, by omega⟩ : Fin 8).val < 4 := j.isLt
      simp only [hlt, ite_true]
      calc (cubeSigns ⟨j.val, by omega⟩ a * Real.sqrt (paritySq X 0 a)) *
            (cubeSigns ⟨j.val, by omega⟩ a * Real.sqrt (paritySq X 0 a))
          = (cubeSigns ⟨j.val, by omega⟩ a * cubeSigns ⟨j.val, by omega⟩ a) *
              (Real.sqrt (paritySq X 0 a) * Real.sqrt (paritySq X 0 a)) := by ring
        _ = paritySq X 0 a := by
            rw [ParityAlg.cubeSigns_sq, one_mul, Real.mul_self_sqrt (paritySq_nonneg X 0 a)]
    have hb1 : ∀ j : Fin 4,
        parityProjection X ⟨4 + j.val, by omega⟩ a *
          parityProjection X ⟨4 + j.val, by omega⟩ a = paritySq X 1 a := by
      intro j
      rw [parityProjection_signed]
      have hnot : ¬ (⟨4 + j.val, by omega⟩ : Fin 8).val < 4 := by simp
      simp only [hnot, ite_false]
      calc (cubeSigns ⟨4 + j.val, by omega⟩ a * Real.sqrt (paritySq X 1 a)) *
            (cubeSigns ⟨4 + j.val, by omega⟩ a * Real.sqrt (paritySq X 1 a))
          = (cubeSigns ⟨4 + j.val, by omega⟩ a * cubeSigns ⟨4 + j.val, by omega⟩ a) *
              (Real.sqrt (paritySq X 1 a) * Real.sqrt (paritySq X 1 a)) := by ring
        _ = paritySq X 1 a := by
            rw [ParityAlg.cubeSigns_sq, one_mul, Real.mul_self_sqrt (paritySq_nonneg X 1 a)]
    simp only [hb0, hb1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  · simp only [hab, if_false]
    rw [sum_fin8_split]
    have h0 : (∑ j : Fin 4, parityProjection X ⟨j.val, by omega⟩ a *
          parityProjection X ⟨j.val, by omega⟩ b) = 0 := by
      have hterm : ∀ j : Fin 4,
          parityProjection X ⟨j.val, by omega⟩ a * parityProjection X ⟨j.val, by omega⟩ b =
          (cubeSigns ⟨j.val, by omega⟩ a * cubeSigns ⟨j.val, by omega⟩ b) *
            (Real.sqrt (paritySq X 0 a) * Real.sqrt (paritySq X 0 b)) := by
        intro j
        rw [parityProjection_signed, parityProjection_signed]
        have hlt : (⟨j.val, by omega⟩ : Fin 8).val < 4 := j.isLt
        simp only [hlt, ite_true]
        ring
      simp only [hterm]
      rw [← Finset.sum_mul]
      have hs : (∑ j : Fin 4, cubeSigns ⟨j.val, by omega⟩ a * cubeSigns ⟨j.val, by omega⟩ b) = 0 := by
        have h := sum_group_signs 0 a b
        rw [if_neg hab] at h
        simpa using h
      rw [hs, zero_mul]
    have h1 : (∑ j : Fin 4, parityProjection X ⟨4 + j.val, by omega⟩ a *
          parityProjection X ⟨4 + j.val, by omega⟩ b) = 0 := by
      have hterm : ∀ j : Fin 4,
          parityProjection X ⟨4 + j.val, by omega⟩ a * parityProjection X ⟨4 + j.val, by omega⟩ b =
          (cubeSigns ⟨4 + j.val, by omega⟩ a * cubeSigns ⟨4 + j.val, by omega⟩ b) *
            (Real.sqrt (paritySq X 1 a) * Real.sqrt (paritySq X 1 b)) := by
        intro j
        rw [parityProjection_signed, parityProjection_signed]
        have hnot : ¬ (⟨4 + j.val, by omega⟩ : Fin 8).val < 4 := by simp
        simp only [hnot, ite_false]
        ring
      simp only [hterm]
      rw [← Finset.sum_mul]
      have hs : (∑ j : Fin 4, cubeSigns ⟨4 + j.val, by omega⟩ a *
            cubeSigns ⟨4 + j.val, by omega⟩ b) = 0 := by
        have h := sum_group_signs 1 a b
        rw [if_neg hab] at h
        simpa using h
      rw [hs, zero_mul]
    rw [h0, h1, add_zero]

lemma frameError_parityProjection_of_den (X : Points 8) (h0 : parityDen X 0 ≠ 0) (h1 : parityDen X 1 ≠ 0) :
    frameError (parityProjection X) = 16 * ∑ a : Fin 3, (cubeA X a) ^ 2 := by
  unfold frameError
  have hterm : ∀ a b : Fin 3,
      ((∑ i : Fin 8, parityProjection X i a * parityProjection X i b) -
        (if a = b then (8 : ℝ) / 3 else 0)) ^ 2 =
      (if a = b then 4 * cubeA X a else 0) ^ 2 := by
    intro a b
    rw [parityProjection_cov X h0 h1 a b]
    by_cases hab : a = b
    · subst b
      simp only [ite_true, cubeA]
      ring
    · simp [hab]
  calc ∑ a : Fin 3, ∑ b : Fin 3,
        ((∑ i : Fin 8, parityProjection X i a * parityProjection X i b) -
          (if a = b then (8 : ℝ) / 3 else 0)) ^ 2
      = ∑ a : Fin 3, ∑ b : Fin 3, (if a = b then 4 * cubeA X a else 0) ^ 2 := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        exact hterm a b
    _ = ∑ a : Fin 3, (16 * (cubeA X a) ^ 2) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_eq_single a]
        · simp; ring
        · intro b _ hba; rw [if_neg (Ne.symm hba)]; simp
        · intro ha; exact absurd (Finset.mem_univ a) ha
    _ = 16 * ∑ a : Fin 3, (cubeA X a) ^ 2 := by rw [Finset.mul_sum]

end Sphere.Work.M574
