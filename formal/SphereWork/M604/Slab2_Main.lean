import SphereWork.M604.Slab2_Min
import SphereWork.M604.Slab2_SA0_Data
import SphereWork.M604.Slab2_SA0_R0
import SphereWork.M604.Slab2_SA0_R1
import SphereWork.M604.Slab2_SA0_R2
import SphereWork.M604.Slab2_SA0_R3
import SphereWork.M604.Slab2_SA0_R4
import SphereWork.M604.Slab2_SA0_R5
import SphereWork.M604.Slab2_SA0_R6
import SphereWork.M604.Slab2_SA0_R7
import SphereWork.M604.Slab2_SA0
import SphereWork.M604.Slab2_SA1
import SphereWork.M604.Slab2_SA2
import SphereWork.M604.Slab2_SA3
import SphereWork.M604.Slab2_SA4
import SphereWork.M604.Slab2_SB0_Data
import SphereWork.M604.Slab2_SB0_R0
import SphereWork.M604.Slab2_SB0_R1
import SphereWork.M604.Slab2_SB0_R2
import SphereWork.M604.Slab2_SB0_R3
import SphereWork.M604.Slab2_SB0_R4
import SphereWork.M604.Slab2_SB0_R5
import SphereWork.M604.Slab2_SB0_R6
import SphereWork.M604.Slab2_SB0_R7
import SphereWork.M604.Slab2_SB0
import SphereWork.M604.Slab2_SB1
import SphereWork.M604.Slab2_SB2
import SphereWork.M604.Slab2_SB3
import SphereWork.M604.Slab2_SB4
import SphereWork.M604.Slab2_SG0_Data
import SphereWork.M604.Slab2_SG0_R0
import SphereWork.M604.Slab2_SG0_R1
import SphereWork.M604.Slab2_SG0_R2
import SphereWork.M604.Slab2_SG0_R3
import SphereWork.M604.Slab2_SG0_R4
import SphereWork.M604.Slab2_SG0_R5
import SphereWork.M604.Slab2_SG0_R6
import SphereWork.M604.Slab2_SG0_R7
import SphereWork.M604.Slab2_SG0
import SphereWork.M604.Slab2_SG1
import SphereWork.M604.Slab2_SG2
import SphereWork.M604.Slab2_SG3
import SphereWork.M604.Slab2_SG4

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

private def S2_gP_base_0 : List Mon4 := [⟨0, 0, 0, -4870625535322391269425000⟩, ⟨1, 0, 0, 58511849639355216229125000⟩, ⟨2, 0, 0, -228781752031441875841575000⟩, ⟨3, 0, 0, 181558402872128777094600000⟩, ⟨4, 0, 0, 354638642073133653335100000⟩, ⟨5, 0, 0, 830249107124018902470150000⟩, ⟨6, 0, 0, 824668055432324789560875000⟩, ⟨7, 0, 0, 700816322273998333603200000⟩, ⟨8, 0, 0, -181714069156099638883725000⟩, ⟨9, 0, 0, -585494504840422286184075000⟩, ⟨10, 0, 0, -125845300312322414173350000⟩]
private def S2_gP_base_qs : List (List Mon4) := [S2_gP_base_0]
private def S2_gR_base_0 : List Mon4 := [⟨0, 0, 0, 22713500269620503793450000⟩, ⟨1, 0, 0, 15551884927679909158350000⟩, ⟨2, 0, 0, -159374615681660977760662500⟩, ⟨3, 0, 0, 167329812489980113974000000⟩, ⟨4, 0, 0, 294606025113734009450775000⟩, ⟨5, 0, 0, 38008039397590177815900000⟩, ⟨6, 0, 0, -93425040618340638207000000⟩, ⟨7, 0, 0, 88607087134863444147000000⟩, ⟨8, 0, 0, 123635693898039389791725000⟩, ⟨9, 0, 0, 24440979706978489404750000⟩, ⟨10, 0, 0, -1077349676909237068837500⟩]
private def S2_gR_base_qs : List (List Mon4) := [S2_gR_base_0]

private theorem S2_gP_ok :
    (((S2_P_base_qs.map eval1XXM ++ S2_P_base_qs.map evalX1XM ++ S2_P_base_qs.map evalXX1M).all
        fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      (S2_gP_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide ((S2_P_base_qs.map eval1XXM ++ S2_P_base_qs.map evalX1XM ++ S2_P_base_qs.map evalXX1M).length ≤ 1024) &&
      decide (S2_gP_base_qs.length ≤ 1024) &&
      eqS (toSTreeM (S2_P_base_qs.map eval1XXM ++ S2_P_base_qs.map evalX1XM ++ S2_P_base_qs.map evalXX1M))
          (toSTreeM S2_gP_base_qs)) = true := by decide +kernel

private theorem S2_gR_ok :
    (((S2_R_base_qs.map eval1XXM ++ S2_R_base_qs.map evalX1XM ++ S2_R_base_qs.map evalXX1M).all
        fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      (S2_gR_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide ((S2_R_base_qs.map eval1XXM ++ S2_R_base_qs.map evalX1XM ++ S2_R_base_qs.map evalXX1M).length ≤ 1024) &&
      decide (S2_gR_base_qs.length ≤ 1024) &&
      eqS (toSTreeM (S2_R_base_qs.map eval1XXM ++ S2_R_base_qs.map evalX1XM ++ S2_R_base_qs.map evalXX1M))
          (toSTreeM S2_gR_base_qs)) = true := by decide +kernel

private lemma S2_gP_base_eq (u v t : ℝ) :
    evalMM u v t S2_gP_base_qs =
      (S2_Cbase : ℝ) * (S2_P_fn 1 u u + S2_P_fn u 1 u + S2_P_fn u u 1) := by
  have h := S2_gP_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have heq := evalMM_of_eqS h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 u v t
  rw [← heq]
  simp only [evalMM_append, evalMM_map_eval1XXM, evalMM_map_evalX1XM, evalMM_map_evalXX1M, S2_P_base_eq]
  ring

private lemma S2_gR_base_eq (u v t : ℝ) :
    evalMM u v t S2_gR_base_qs =
      (S2_Cbase : ℝ) * (S2_R_fn 1 u u + S2_R_fn u 1 u + S2_R_fn u u 1) := by
  have h := S2_gR_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have heq := evalMM_of_eqS h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 u v t
  rw [← heq]
  simp only [evalMM_append, evalMM_map_eval1XXM, evalMM_map_evalX1XM, evalMM_map_evalXX1M, S2_R_base_eq]
  ring

private def S2_gA0_M : List Mon4 := [⟨0, 0, 0, 1⟩]

private lemma S2_gA0_nonneg {u v t : ℝ} :
    0 ≤ evalM u v t S2_gA0_M := by
  have heq : evalM u v t S2_gA0_M = 1 := by
    simp only [evalM, S2_gA0_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]; norm_num

private def S2_gA1_M : List Mon4 := [⟨0, 0, 0, 24⟩, ⟨1, 0, 0, 25⟩]

private lemma S2_gA1_nonneg {u v t : ℝ} (hu_lo : (-(96 : ℝ) / 100) ≤ u) :
    0 ≤ evalM u v t S2_gA1_M := by
  have heq : evalM u v t S2_gA1_M = (25 : ℝ) * u + (24 : ℝ) := by
    simp only [evalM, S2_gA1_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lo]

private def S2_gA2_M : List Mon4 := [⟨0, 0, 0, -47⟩, ⟨1, 0, 0, -50⟩]

private lemma S2_gA2_nonneg {u v t : ℝ} (hu_hi : u ≤ (-(94 : ℝ) / 100)) :
    0 ≤ evalM u v t S2_gA2_M := by
  have heq : evalM u v t S2_gA2_M = -(50 : ℝ) * u + (-(47 : ℝ)) := by
    simp only [evalM, S2_gA2_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_hi]

private def S2_gA3_M : List Mon4 := [⟨0, 0, 0, 24⟩, ⟨0, 1, 0, 25⟩]

private lemma S2_gA3_nonneg {u v t : ℝ} (hv_lo : (-(96 : ℝ) / 100) ≤ v) :
    0 ≤ evalM u v t S2_gA3_M := by
  have heq : evalM u v t S2_gA3_M = (25 : ℝ) * v + (24 : ℝ) := by
    simp only [evalM, S2_gA3_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lo]

private def S2_gA4_M : List Mon4 := [⟨0, 0, 0, 24⟩, ⟨0, 0, 1, 25⟩]

private lemma S2_gA4_nonneg {u v t : ℝ} (ht_lo : (-(96 : ℝ) / 100) ≤ t) :
    0 ≤ evalM u v t S2_gA4_M := by
  have heq : evalM u v t S2_gA4_M = (25 : ℝ) * t + (24 : ℝ) := by
    simp only [evalM, S2_gA4_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lo]

private def S2_gA5_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩]

private lemma S2_gA5_nonneg {u v t : ℝ} (hv_lt : v ≤ 1) :
    0 ≤ evalM u v t S2_gA5_M := by
  have heq : evalM u v t S2_gA5_M = 1 - v := by
    simp only [evalM, S2_gA5_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lt]

private def S2_gA6_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩]

private lemma S2_gA6_nonneg {u v t : ℝ} (ht_lt : t ≤ 1) :
    0 ≤ evalM u v t S2_gA6_M := by
  have heq : evalM u v t S2_gA6_M = 1 - t := by
    simp only [evalM, S2_gA6_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lt]

private def S2_gA7_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 2, -1⟩, ⟨0, 2, 0, -1⟩, ⟨1, 1, 1, 2⟩, ⟨2, 0, 0, -1⟩]

private lemma S2_gA7_nonneg {u v t : ℝ} (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ evalM u v t S2_gA7_M := by
  have heq : evalM u v t S2_gA7_M = 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t := by
    simp only [evalM, S2_gA7_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hdet]

private def S2_gA8_M : List Mon4 := [⟨0, 0, 0, -1128⟩, ⟨1, 0, 0, -2375⟩, ⟨2, 0, 0, -1250⟩]

private lemma S2_gA8_nonneg {u v t : ℝ} (hu_lo : (-(96 : ℝ) / 100) ≤ u) (hu_hi : u ≤ (-(94 : ℝ) / 100)) :
    0 ≤ evalM u v t S2_gA8_M := by
  have heq : evalM u v t S2_gA8_M = (1250 : ℝ) * ((u - (-(96 : ℝ) / 100)) * (-(94 : ℝ) / 100 - u)) := by
    simp only [evalM, S2_gA8_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]
  exact mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hu_lo) (sub_nonneg.mpr hu_hi))

private def S2_gB0_M : List Mon4 := [⟨0, 0, 0, 1⟩]

private lemma S2_gB0_nonneg {u v t : ℝ} :
    0 ≤ evalM u v t S2_gB0_M := by
  have heq : evalM u v t S2_gB0_M = 1 := by
    simp only [evalM, S2_gB0_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]; norm_num

private def S2_gB1_M : List Mon4 := [⟨0, 0, 0, 24⟩, ⟨1, 0, 0, 25⟩]

private lemma S2_gB1_nonneg {u v t : ℝ} (hu_lo : (-(96 : ℝ) / 100) ≤ u) :
    0 ≤ evalM u v t S2_gB1_M := by
  have heq : evalM u v t S2_gB1_M = (25 : ℝ) * u + (24 : ℝ) := by
    simp only [evalM, S2_gB1_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lo]

private def S2_gB2_M : List Mon4 := [⟨0, 0, 0, 24⟩, ⟨0, 1, 0, 25⟩]

private lemma S2_gB2_nonneg {u v t : ℝ} (hv_lo : (-(96 : ℝ) / 100) ≤ v) :
    0 ≤ evalM u v t S2_gB2_M := by
  have heq : evalM u v t S2_gB2_M = (25 : ℝ) * v + (24 : ℝ) := by
    simp only [evalM, S2_gB2_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lo]

private def S2_gB3_M : List Mon4 := [⟨0, 0, 0, 24⟩, ⟨0, 0, 1, 25⟩]

private lemma S2_gB3_nonneg {u v t : ℝ} (ht_lo : (-(96 : ℝ) / 100) ≤ t) :
    0 ≤ evalM u v t S2_gB3_M := by
  have heq : evalM u v t S2_gB3_M = (25 : ℝ) * t + (24 : ℝ) := by
    simp only [evalM, S2_gB3_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lo]

private def S2_gB4_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩]

private lemma S2_gB4_nonneg {u v t : ℝ} (hu_lt : u ≤ 1) :
    0 ≤ evalM u v t S2_gB4_M := by
  have heq : evalM u v t S2_gB4_M = 1 - u := by
    simp only [evalM, S2_gB4_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lt]

private def S2_gB5_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩]

private lemma S2_gB5_nonneg {u v t : ℝ} (hv_lt : v ≤ 1) :
    0 ≤ evalM u v t S2_gB5_M := by
  have heq : evalM u v t S2_gB5_M = 1 - v := by
    simp only [evalM, S2_gB5_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lt]

private def S2_gB6_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩]

private lemma S2_gB6_nonneg {u v t : ℝ} (ht_lt : t ≤ 1) :
    0 ≤ evalM u v t S2_gB6_M := by
  have heq : evalM u v t S2_gB6_M = 1 - t := by
    simp only [evalM, S2_gB6_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lt]

private def S2_gB7_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 2, -1⟩, ⟨0, 2, 0, -1⟩, ⟨1, 1, 1, 2⟩, ⟨2, 0, 0, -1⟩]

private lemma S2_gB7_nonneg {u v t : ℝ} (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ evalM u v t S2_gB7_M := by
  have heq : evalM u v t S2_gB7_M = 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t := by
    simp only [evalM, S2_gB7_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hdet]

private def S2_gG0_M : List Mon4 := [⟨0, 0, 0, 1⟩]

private lemma S2_gG0_nonneg {u v t : ℝ} :
    0 ≤ evalM u v t S2_gG0_M := by
  have heq : evalM u v t S2_gG0_M = 1 := by
    simp only [evalM, S2_gG0_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]; norm_num

private def S2_gG1_M : List Mon4 := [⟨0, 0, 0, 24⟩, ⟨1, 0, 0, 25⟩]

private lemma S2_gG1_nonneg {u v t : ℝ} (hu_lo : (-(96 : ℝ) / 100) ≤ u) :
    0 ≤ evalM u v t S2_gG1_M := by
  have heq : evalM u v t S2_gG1_M = (25 : ℝ) * u + (24 : ℝ) := by
    simp only [evalM, S2_gG1_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lo]

private def S2_gG2_M : List Mon4 := [⟨0, 0, 0, 24⟩, ⟨0, 1, 0, 25⟩]

private lemma S2_gG2_nonneg {u v t : ℝ} (hv_lo : (-(96 : ℝ) / 100) ≤ v) :
    0 ≤ evalM u v t S2_gG2_M := by
  have heq : evalM u v t S2_gG2_M = (25 : ℝ) * v + (24 : ℝ) := by
    simp only [evalM, S2_gG2_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lo]

private def S2_gG3_M : List Mon4 := [⟨0, 0, 0, 24⟩, ⟨0, 0, 1, 25⟩]

private lemma S2_gG3_nonneg {u v t : ℝ} (ht_lo : (-(96 : ℝ) / 100) ≤ t) :
    0 ≤ evalM u v t S2_gG3_M := by
  have heq : evalM u v t S2_gG3_M = (25 : ℝ) * t + (24 : ℝ) := by
    simp only [evalM, S2_gG3_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lo]

private def S2_gG4_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩]

private lemma S2_gG4_nonneg {u v t : ℝ} (hu_lt : u ≤ 1) :
    0 ≤ evalM u v t S2_gG4_M := by
  have heq : evalM u v t S2_gG4_M = 1 - u := by
    simp only [evalM, S2_gG4_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lt]

private def S2_gG5_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩]

private lemma S2_gG5_nonneg {u v t : ℝ} (hv_lt : v ≤ 1) :
    0 ≤ evalM u v t S2_gG5_M := by
  have heq : evalM u v t S2_gG5_M = 1 - v := by
    simp only [evalM, S2_gG5_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lt]

private def S2_gG6_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩]

private lemma S2_gG6_nonneg {u v t : ℝ} (ht_lt : t ≤ 1) :
    0 ≤ evalM u v t S2_gG6_M := by
  have heq : evalM u v t S2_gG6_M = 1 - t := by
    simp only [evalM, S2_gG6_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lt]

private def S2_gG7_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 2, -1⟩, ⟨0, 2, 0, -1⟩, ⟨1, 1, 1, 2⟩, ⟨2, 0, 0, -1⟩]

private lemma S2_gG7_nonneg {u v t : ℝ} (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ evalM u v t S2_gG7_M := by
  have heq : evalM u v t S2_gG7_M = 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t := by
    simp only [evalM, S2_gG7_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hdet]

private noncomputable def S2_ca : ℝ := (1461538402338729 : ℝ) / (9007199254740992 : ℝ)
private noncomputable def S2_cb : ℝ := (2752950244310637 : ℝ) / (36028797018963968 : ℝ)
private noncomputable def S2_cg : ℝ := (50361831997288469229 : ℝ) / (46116860184273879040 : ℝ)
private noncomputable def S2_e : ℝ := (2885146658781895 : ℝ) / (281474976710656 : ℝ)

private theorem S2_sum111_ok :
    (S2_P_base_qs.map sumCoeffM).sum = 607912042513117021980300000 ∧
    (S2_R_base_qs.map sumCoeffM).sum = 173672005653858394833150000 := by decide +kernel

private lemma S2_hconst :
    5 * S2_ca + 20 * S2_cb + 10 * S2_cg =
      S2_e + 2 * S2_P_fn 1 1 1 + 5 * S2_R_fn 1 1 1 := by
  have h111 := S2_sum111_ok
  have hP1 : (S2_Cbase : ℝ) * S2_P_fn 1 1 1 = (607912042513117021980300000 : ℝ) := by
    rw [← S2_P_base_eq 1 1 1, ← evalMM_sumCoeff]; exact_mod_cast h111.1
  have hR1 : (S2_Cbase : ℝ) * S2_R_fn 1 1 1 = (173672005653858394833150000 : ℝ) := by
    rw [← S2_R_base_eq 1 1 1, ← evalMM_sumCoeff]; exact_mod_cast h111.2
  have hCb : (S2_Cbase : ℝ) ≠ 0 := S2_Cbase_pos.ne'
  apply mul_left_cancel₀ hCb
  have hL : (S2_Cbase : ℝ) * (5 * S2_ca + 20 * S2_cb + 10 * S2_cg) =
      (S2_Cbase : ℝ) * S2_e + 2 * (607912042513117021980300000 : ℝ) + 5 * (173672005653858394833150000 : ℝ) := by
    unfold S2_Cbase S2_ca S2_cb S2_cg S2_e; norm_num
  rw [hL, mul_add, mul_add, mul_left_comm (S2_Cbase : ℝ) 2, hP1, mul_left_comm (S2_Cbase : ℝ) 5, hR1]


private def S2_lhsA_qs : List (List Mon4) :=
  [scaleM (922521600000) (poly1DToM S2_HA_cs)] ++
  (S2_gP_base_qs.map (scaleM (-24))) ++
  [scaleM (1153152000000) (swapUVM (poly1DToM S2_Ba_cs))] ++
  [scaleM (1153152000000) (swapVTM (swapUVM (poly1DToM S2_Ba_cs)))] ++
  [[⟨0, 0, 0, -(6741503726934840095232000000)⟩]] ++
  (S2_P_base_qs.map (scaleM (-120))) ++
  ((S2_P_base_qs.map swapVTM).map (scaleM (-120))) ++
  ((S2_R_base_qs.map rotLeftM).map (scaleM (-120)))

private def S2_rhsA_qs : List (List Mon4) :=
  ((S2_SA0_qs.map (mulListM S2_gA0_M)).map (scaleM (1))) ++
  ((S2_SA1_qs.map (mulListM S2_gA1_M)).map (scaleM (90090000))) ++
  ((S2_SA2_qs.map (mulListM S2_gA2_M)).map (scaleM (45045000))) ++
  ((S2_SA3_qs.map (mulListM S2_gA3_M)).map (scaleM (90090000))) ++
  ((S2_SA4_qs.map (mulListM S2_gA4_M)).map (scaleM (90090000))) ++
  ((S2_SA5_qs.map (mulListM S2_gA5_M)).map (scaleM (2252250000))) ++
  ((S2_SA6_qs.map (mulListM S2_gA6_M)).map (scaleM (2252250000))) ++
  ((S2_SA7_qs.map (mulListM S2_gA7_M)).map (scaleM (2252250000))) ++
  ((S2_SA8_qs.map (mulListM S2_gA8_M)).map (scaleM (1801800)))

private theorem S2_idA_ok :
    (S2_lhsA_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S2_rhsA_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S2_lhsA_qs.length ≤ 1024 ∧ S2_rhsA_qs.length ≤ 1024 ∧
    eqS (toSTreeM S2_lhsA_qs) (toSTreeM S2_rhsA_qs) = true := by decide +kernel

private lemma S2_idA_nonneg {u v t : ℝ}
    (hu_lo : (-(96 : ℝ) / 100) ≤ u) (hu_hi : u ≤ (-(94 : ℝ) / 100))
    (hv_lo : (-(96 : ℝ) / 100) ≤ v) (hv_lt : v ≤ 1)
    (ht_lo : (-(96 : ℝ) / 100) ≤ t) (ht_lt : t ≤ 1)
    (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ (S2_HA u - 2 * (S2_P_fn 1 u u + S2_P_fn u 1 u + S2_P_fn u u 1)) / 5 +
      S2_Ba v + S2_Ba t - S2_ca -
      2 * (S2_P_fn u v t + S2_P_fn u t v + S2_R_fn v t u) := by
  have hok := S2_idA_ok
  have heq := evalMM_of_eqS hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2 u v t
  have hlhs : evalMM u v t S2_lhsA_qs =
      (S2_Ctot : ℝ) * ((S2_HA u - 2 * (S2_P_fn 1 u u + S2_P_fn u 1 u + S2_P_fn u u 1)) / 5 +
        S2_Ba v + S2_Ba t - S2_ca -
        2 * (S2_P_fn u v t + S2_P_fn u t v + S2_R_fn v t u)) := by
    have hha : (922521600000 : ℝ) * evalM u v t (poly1DToM S2_HA_cs) = (S2_Ctot : ℝ) * (S2_HA u / 5) := by
      rw [← S2_HA_evalM u v t]
      have hsc : 5 * (922521600000 : ℝ) * (S2_HA_den : ℝ) = (S2_Ctot : ℝ) := by
        unfold S2_HA_den S2_Ctot; norm_num
      rw [← hsc]; ring
    have hbv : (1153152000000 : ℝ) * evalM u v t (swapUVM (poly1DToM S2_Ba_cs)) = (S2_Ctot : ℝ) * S2_Ba v := by
      rw [evalM_swapUVM, ← S2_Ba_evalM v u t]
      have hsc : (1153152000000 : ℝ) * (S2_Ba_den : ℝ) = (S2_Ctot : ℝ) := by unfold S2_Ba_den S2_Ctot; norm_num
      rw [← hsc]; ring
    have hbt : (1153152000000 : ℝ) * evalM u v t (swapVTM (swapUVM (poly1DToM S2_Ba_cs))) = (S2_Ctot : ℝ) * S2_Ba t := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S2_Ba_evalM t u v]
      have hsc : (1153152000000 : ℝ) * (S2_Ba_den : ℝ) = (S2_Ctot : ℝ) := by unfold S2_Ba_den S2_Ctot; norm_num
      rw [← hsc]; ring
    have hca'_raw : evalM u v t [⟨0, 0, 0, -(6741503726934840095232000000)⟩] = ((-(6741503726934840095232000000 : ℤ) : ℝ)) := by
      simp only [evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
    have hca' : evalM u v t [⟨0, 0, 0, -(6741503726934840095232000000)⟩] = -(S2_Ctot : ℝ) * S2_ca := by
      rw [hca'_raw]; unfold S2_Ctot S2_ca; norm_num
    dsimp [S2_lhsA_qs]
    simp only [evalMM_append, evalMM_cons, evalMM_nil, add_zero, evalM_scaleM, evalMM_map_scaleM,
      evalMM_map_swapVTM, evalMM_map_rotLeftM,
      S2_gP_base_eq, S2_P_base_eq, S2_R_base_eq]
    rw [hca']
    push_cast
    rw [hha, hbv, hbt, S2_Ctot_eq]
    ring
  have hrhs : 0 ≤ evalMM u v t S2_rhsA_qs := by
    have ht0 : 0 ≤ ((1 : ℤ) : ℝ) * (evalM u v t S2_gA0_M * evalMM u v t S2_SA0_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gA0_nonneg) (S2_SA0_nonneg u v t))
    have ht1 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gA1_M * evalMM u v t S2_SA1_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gA1_nonneg hu_lo) (S2_SA1_nonneg u v t))
    have ht2 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S2_gA2_M * evalMM u v t S2_SA2_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gA2_nonneg hu_hi) (S2_SA2_nonneg u v t))
    have ht3 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gA3_M * evalMM u v t S2_SA3_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gA3_nonneg hv_lo) (S2_SA3_nonneg u v t))
    have ht4 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gA4_M * evalMM u v t S2_SA4_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gA4_nonneg ht_lo) (S2_SA4_nonneg u v t))
    have ht5 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gA5_M * evalMM u v t S2_SA5_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gA5_nonneg hv_lt) (S2_SA5_nonneg u v t))
    have ht6 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gA6_M * evalMM u v t S2_SA6_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gA6_nonneg ht_lt) (S2_SA6_nonneg u v t))
    have ht7 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gA7_M * evalMM u v t S2_SA7_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gA7_nonneg hdet) (S2_SA7_nonneg u v t))
    have ht8 : 0 ≤ ((1801800 : ℤ) : ℝ) * (evalM u v t S2_gA8_M * evalMM u v t S2_SA8_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gA8_nonneg hu_lo hu_hi) (S2_SA8_nonneg u v t))
    have hval : evalMM u v t S2_rhsA_qs = ((1 : ℤ) : ℝ) * (evalM u v t S2_gA0_M * evalMM u v t S2_SA0_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gA1_M * evalMM u v t S2_SA1_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S2_gA2_M * evalMM u v t S2_SA2_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gA3_M * evalMM u v t S2_SA3_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gA4_M * evalMM u v t S2_SA4_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gA5_M * evalMM u v t S2_SA5_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gA6_M * evalMM u v t S2_SA6_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gA7_M * evalMM u v t S2_SA7_qs) + ((1801800 : ℤ) : ℝ) * (evalM u v t S2_gA8_M * evalMM u v t S2_SA8_qs) := by
      dsimp [S2_rhsA_qs]
      simp only [evalMM_append, evalMM_map_scaleM, evalMM_map_mulList]
    rw [hval]
    linarith only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]
  rw [← heq, hlhs] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs S2_Ctot_pos


private def S2_lhsB_qs : List (List Mon4) :=
  [scaleM (1153152000000) (poly1DToM S2_HB_cs), scaleM (1153152000000) (swapUVM (poly1DToM S2_HB_cs))] ++
  (S2_gP_base_qs.map (scaleM (-15))) ++
  ((S2_gP_base_qs.map swapUVM).map (scaleM (-15))) ++
  (S2_gR_base_qs.map (scaleM (-15))) ++
  ((S2_gR_base_qs.map swapUVM).map (scaleM (-15))) ++
  [scaleM (-(288288000000)) (poly1DToM S2_Ba_cs), scaleM (-(288288000000)) (swapUVM (poly1DToM S2_Ba_cs))] ++
  [scaleM (576576000000) (swapVTM (swapUVM (poly1DToM S2_Cb_cs)))] ++
  [[⟨0, 0, 0, -(3174570080127299677824000000)⟩]] ++
  (S2_P_base_qs.map (scaleM (-120))) ++
  ((S2_R_base_qs.map swapVTM).map (scaleM (-120))) ++
  ((S2_R_base_qs.map rotLeftM).map (scaleM (-120)))

private def S2_rhsB_qs : List (List Mon4) :=
  ((S2_SB0_qs.map (mulListM S2_gB0_M)).map (scaleM (50))) ++
  ((S2_SB1_qs.map (mulListM S2_gB1_M)).map (scaleM (90090000))) ++
  ((S2_SB2_qs.map (mulListM S2_gB2_M)).map (scaleM (90090000))) ++
  ((S2_SB3_qs.map (mulListM S2_gB3_M)).map (scaleM (90090000))) ++
  ((S2_SB4_qs.map (mulListM S2_gB4_M)).map (scaleM (2252250000))) ++
  ((S2_SB5_qs.map (mulListM S2_gB5_M)).map (scaleM (2252250000))) ++
  ((S2_SB6_qs.map (mulListM S2_gB6_M)).map (scaleM (2252250000))) ++
  ((S2_SB7_qs.map (mulListM S2_gB7_M)).map (scaleM (2252250000)))

private theorem S2_idB_ok :
    (S2_lhsB_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S2_rhsB_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S2_lhsB_qs.length ≤ 1024 ∧ S2_rhsB_qs.length ≤ 1024 ∧
    eqS (toSTreeM S2_lhsB_qs) (toSTreeM S2_rhsB_qs) = true := by decide +kernel

private lemma S2_idB_nonneg {u v t : ℝ}
    (hu_lo : (-(96 : ℝ) / 100) ≤ u) (hu_lt : u ≤ 1)
    (hv_lo : (-(96 : ℝ) / 100) ≤ v) (hv_lt : v ≤ 1)
    (ht_lo : (-(96 : ℝ) / 100) ≤ t) (ht_lt : t ≤ 1)
    (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ (S2_HB u - (S2_P_fn 1 u u + S2_P_fn u 1 u + S2_P_fn u u 1) -
        (S2_R_fn 1 u u + S2_R_fn u 1 u + S2_R_fn u u 1) - S2_Ba u) / 4 +
      (S2_HB v - (S2_P_fn 1 v v + S2_P_fn v 1 v + S2_P_fn v v 1) -
        (S2_R_fn 1 v v + S2_R_fn v 1 v + S2_R_fn v v 1) - S2_Ba v) / 4 +
      S2_Cb t - S2_cb -
      2 * (S2_P_fn u v t + S2_R_fn u t v + S2_R_fn v t u) := by
  have hok := S2_idB_ok
  have heq := evalMM_of_eqS hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2 u v t
  have hlhs : evalMM u v t S2_lhsB_qs =
      (S2_Ctot : ℝ) * ((S2_HB u - (S2_P_fn 1 u u + S2_P_fn u 1 u + S2_P_fn u u 1) -
        (S2_R_fn 1 u u + S2_R_fn u 1 u + S2_R_fn u u 1) - S2_Ba u) / 4 +
        (S2_HB v - (S2_P_fn 1 v v + S2_P_fn v 1 v + S2_P_fn v v 1) -
        (S2_R_fn 1 v v + S2_R_fn v 1 v + S2_R_fn v v 1) - S2_Ba v) / 4 +
        S2_Cb t - S2_cb -
        2 * (S2_P_fn u v t + S2_R_fn u t v + S2_R_fn v t u)) := by
    have hbu : (1153152000000 : ℝ) * evalM u v t (poly1DToM S2_HB_cs) = (S2_Ctot : ℝ) * (S2_HB u / 4) := by
      rw [← S2_HB_evalM u v t]
      have hsc : 4 * (1153152000000 : ℝ) * (S2_HB_den : ℝ) = (S2_Ctot : ℝ) := by unfold S2_HB_den S2_Ctot; norm_num
      rw [← hsc]; ring
    have hbv : (1153152000000 : ℝ) * evalM u v t (swapUVM (poly1DToM S2_HB_cs)) = (S2_Ctot : ℝ) * (S2_HB v / 4) := by
      rw [evalM_swapUVM, ← S2_HB_evalM v u t]
      have hsc : 4 * (1153152000000 : ℝ) * (S2_HB_den : ℝ) = (S2_Ctot : ℝ) := by unfold S2_HB_den S2_Ctot; norm_num
      rw [← hsc]; ring
    have hlu : ((-(288288000000 : ℤ) : ℝ)) * evalM u v t (poly1DToM S2_Ba_cs) = -(S2_Ctot : ℝ) * (S2_Ba u / 4) := by
      rw [← S2_Ba_evalM u v t]
      have hsc : 4 * (288288000000 : ℝ) * (S2_Ba_den : ℝ) = (S2_Ctot : ℝ) := by unfold S2_Ba_den S2_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hlv : ((-(288288000000 : ℤ) : ℝ)) * evalM u v t (swapUVM (poly1DToM S2_Ba_cs)) = -(S2_Ctot : ℝ) * (S2_Ba v / 4) := by
      rw [evalM_swapUVM, ← S2_Ba_evalM v u t]
      have hsc : 4 * (288288000000 : ℝ) * (S2_Ba_den : ℝ) = (S2_Ctot : ℝ) := by unfold S2_Ba_den S2_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hmt : (576576000000 : ℝ) * evalM u v t (swapVTM (swapUVM (poly1DToM S2_Cb_cs))) = (S2_Ctot : ℝ) * S2_Cb t := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S2_Cb_evalM t u v]
      have hsc : (576576000000 : ℝ) * (S2_Cb_den : ℝ) = (S2_Ctot : ℝ) := by unfold S2_Cb_den S2_Ctot; norm_num
      rw [← hsc]; ring
    have hcb'_raw : evalM u v t [⟨0, 0, 0, -(3174570080127299677824000000)⟩] = ((-(3174570080127299677824000000 : ℤ) : ℝ)) := by
      simp only [evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
    have hcb' : evalM u v t [⟨0, 0, 0, -(3174570080127299677824000000)⟩] = -(S2_Ctot : ℝ) * S2_cb := by
      rw [hcb'_raw]; unfold S2_Ctot S2_cb; norm_num
    dsimp [S2_lhsB_qs]
    simp only [evalMM_append, evalMM_cons, evalMM_nil, add_zero, evalM_scaleM, evalMM_map_scaleM,
      evalMM_map_swapUVM, evalMM_map_swapVTM, evalMM_map_rotLeftM,
      S2_gP_base_eq, S2_gR_base_eq, S2_P_base_eq, S2_R_base_eq]
    rw [hcb']
    push_cast at hlu hlv ⊢
    rw [hbu, hbv, hlu, hlv, hmt, S2_Ctot_eq]
    ring
  have hrhs : 0 ≤ evalMM u v t S2_rhsB_qs := by
    have ht0 : 0 ≤ ((50 : ℤ) : ℝ) * (evalM u v t S2_gB0_M * evalMM u v t S2_SB0_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gB0_nonneg) (S2_SB0_nonneg u v t))
    have ht1 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gB1_M * evalMM u v t S2_SB1_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gB1_nonneg hu_lo) (S2_SB1_nonneg u v t))
    have ht2 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gB2_M * evalMM u v t S2_SB2_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gB2_nonneg hv_lo) (S2_SB2_nonneg u v t))
    have ht3 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gB3_M * evalMM u v t S2_SB3_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gB3_nonneg ht_lo) (S2_SB3_nonneg u v t))
    have ht4 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gB4_M * evalMM u v t S2_SB4_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gB4_nonneg hu_lt) (S2_SB4_nonneg u v t))
    have ht5 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gB5_M * evalMM u v t S2_SB5_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gB5_nonneg hv_lt) (S2_SB5_nonneg u v t))
    have ht6 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gB6_M * evalMM u v t S2_SB6_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gB6_nonneg ht_lt) (S2_SB6_nonneg u v t))
    have ht7 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gB7_M * evalMM u v t S2_SB7_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gB7_nonneg hdet) (S2_SB7_nonneg u v t))
    have hval : evalMM u v t S2_rhsB_qs = ((50 : ℤ) : ℝ) * (evalM u v t S2_gB0_M * evalMM u v t S2_SB0_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gB1_M * evalMM u v t S2_SB1_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gB2_M * evalMM u v t S2_SB2_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gB3_M * evalMM u v t S2_SB3_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gB4_M * evalMM u v t S2_SB4_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gB5_M * evalMM u v t S2_SB5_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gB6_M * evalMM u v t S2_SB6_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gB7_M * evalMM u v t S2_SB7_qs) := by
      dsimp [S2_rhsB_qs]
      simp only [evalMM_append, evalMM_map_scaleM, evalMM_map_mulList]
    rw [hval]
    linarith only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  rw [← heq, hlhs] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs S2_Ctot_pos


private def S2_lhsG_qs : List (List Mon4) :=
  [scaleM (768768000000) (poly1DToM S2_HC_cs),
   scaleM (768768000000) (swapUVM (poly1DToM S2_HC_cs)),
   scaleM (768768000000) (swapVTM (swapUVM (poly1DToM S2_HC_cs)))] ++
  (S2_gR_base_qs.map (scaleM (-40))) ++
  ((S2_gR_base_qs.map swapUVM).map (scaleM (-40))) ++
  (((S2_gR_base_qs.map swapUVM).map swapVTM).map (scaleM (-40))) ++
  [scaleM (-(384384000000)) (poly1DToM S2_Cb_cs),
   scaleM (-(384384000000)) (swapUVM (poly1DToM S2_Cb_cs)),
   scaleM (-(384384000000)) (swapVTM (swapUVM (poly1DToM S2_Cb_cs)))] ++
  [[⟨0, 0, 0, -(45370974446357181928406100000)⟩]] ++
  (S2_R_base_qs.map (scaleM (-120))) ++
  ((S2_R_base_qs.map swapVTM).map (scaleM (-120))) ++
  ((S2_R_base_qs.map rotLeftM).map (scaleM (-120)))

private def S2_rhsG_qs : List (List Mon4) :=
  ((S2_SG0_qs.map (mulListM S2_gG0_M)).map (scaleM (50))) ++
  ((S2_SG1_qs.map (mulListM S2_gG1_M)).map (scaleM (90090000))) ++
  ((S2_SG2_qs.map (mulListM S2_gG2_M)).map (scaleM (90090000))) ++
  ((S2_SG3_qs.map (mulListM S2_gG3_M)).map (scaleM (90090000))) ++
  ((S2_SG4_qs.map (mulListM S2_gG4_M)).map (scaleM (2252250000))) ++
  ((S2_SG5_qs.map (mulListM S2_gG5_M)).map (scaleM (2252250000))) ++
  ((S2_SG6_qs.map (mulListM S2_gG6_M)).map (scaleM (2252250000))) ++
  ((S2_SG7_qs.map (mulListM S2_gG7_M)).map (scaleM (2252250000)))

private theorem S2_idG_ok :
    (S2_lhsG_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S2_rhsG_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S2_lhsG_qs.length ≤ 1024 ∧ S2_rhsG_qs.length ≤ 1024 ∧
    eqS (toSTreeM S2_lhsG_qs) (toSTreeM S2_rhsG_qs) = true := by decide +kernel

private lemma S2_idG_nonneg {u v t : ℝ}
    (hu_lo : (-(96 : ℝ) / 100) ≤ u) (hu_lt : u ≤ 1)
    (hv_lo : (-(96 : ℝ) / 100) ≤ v) (hv_lt : v ≤ 1)
    (ht_lo : (-(96 : ℝ) / 100) ≤ t) (ht_lt : t ≤ 1)
    (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ (S2_HC u - 2 * (S2_R_fn 1 u u + S2_R_fn u 1 u + S2_R_fn u u 1) - 2 * S2_Cb u) / 3 +
      (S2_HC v - 2 * (S2_R_fn 1 v v + S2_R_fn v 1 v + S2_R_fn v v 1) - 2 * S2_Cb v) / 3 +
      (S2_HC t - 2 * (S2_R_fn 1 t t + S2_R_fn t 1 t + S2_R_fn t t 1) - 2 * S2_Cb t) / 3 - S2_cg -
      2 * (S2_R_fn u v t + S2_R_fn u t v + S2_R_fn v t u) := by
  have hok := S2_idG_ok
  have heq := evalMM_of_eqS hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2 u v t
  have hlhs : evalMM u v t S2_lhsG_qs =
      (S2_Ctot : ℝ) * ((S2_HC u - 2 * (S2_R_fn 1 u u + S2_R_fn u 1 u + S2_R_fn u u 1) - 2 * S2_Cb u) / 3 +
        (S2_HC v - 2 * (S2_R_fn 1 v v + S2_R_fn v 1 v + S2_R_fn v v 1) - 2 * S2_Cb v) / 3 +
        (S2_HC t - 2 * (S2_R_fn 1 t t + S2_R_fn t 1 t + S2_R_fn t t 1) - 2 * S2_Cb t) / 3 - S2_cg -
        2 * (S2_R_fn u v t + S2_R_fn u t v + S2_R_fn v t u)) := by
    have hcu : (768768000000 : ℝ) * evalM u v t (poly1DToM S2_HC_cs) = (S2_Ctot : ℝ) * (S2_HC u / 3) := by
      rw [← S2_HC_evalM u v t]
      have hsc : 3 * (768768000000 : ℝ) * (S2_HC_den : ℝ) = (S2_Ctot : ℝ) := by unfold S2_HC_den S2_Ctot; norm_num
      rw [← hsc]; ring
    have hcv : (768768000000 : ℝ) * evalM u v t (swapUVM (poly1DToM S2_HC_cs)) = (S2_Ctot : ℝ) * (S2_HC v / 3) := by
      rw [evalM_swapUVM, ← S2_HC_evalM v u t]
      have hsc : 3 * (768768000000 : ℝ) * (S2_HC_den : ℝ) = (S2_Ctot : ℝ) := by unfold S2_HC_den S2_Ctot; norm_num
      rw [← hsc]; ring
    have hct : (768768000000 : ℝ) * evalM u v t (swapVTM (swapUVM (poly1DToM S2_HC_cs))) = (S2_Ctot : ℝ) * (S2_HC t / 3) := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S2_HC_evalM t u v]
      have hsc : 3 * (768768000000 : ℝ) * (S2_HC_den : ℝ) = (S2_Ctot : ℝ) := by unfold S2_HC_den S2_Ctot; norm_num
      rw [← hsc]; ring
    have hmu : ((-(384384000000 : ℤ) : ℝ)) * evalM u v t (poly1DToM S2_Cb_cs) = -(S2_Ctot : ℝ) * (2 * S2_Cb u / 3) := by
      rw [← S2_Cb_evalM u v t]
      have hsc : 3 * (192192000000 : ℝ) * (S2_Cb_den : ℝ) = (S2_Ctot : ℝ) := by unfold S2_Cb_den S2_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hmv : ((-(384384000000 : ℤ) : ℝ)) * evalM u v t (swapUVM (poly1DToM S2_Cb_cs)) = -(S2_Ctot : ℝ) * (2 * S2_Cb v / 3) := by
      rw [evalM_swapUVM, ← S2_Cb_evalM v u t]
      have hsc : 3 * (192192000000 : ℝ) * (S2_Cb_den : ℝ) = (S2_Ctot : ℝ) := by unfold S2_Cb_den S2_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hmt : ((-(384384000000 : ℤ) : ℝ)) * evalM u v t (swapVTM (swapUVM (poly1DToM S2_Cb_cs))) = -(S2_Ctot : ℝ) * (2 * S2_Cb t / 3) := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S2_Cb_evalM t u v]
      have hsc : 3 * (192192000000 : ℝ) * (S2_Cb_den : ℝ) = (S2_Ctot : ℝ) := by unfold S2_Cb_den S2_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hcg'_raw : evalM u v t [⟨0, 0, 0, -(45370974446357181928406100000)⟩] = ((-(45370974446357181928406100000 : ℤ) : ℝ)) := by
      simp only [evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
    have hcg' : evalM u v t [⟨0, 0, 0, -(45370974446357181928406100000)⟩] = -(S2_Ctot : ℝ) * S2_cg := by
      rw [hcg'_raw]; unfold S2_Ctot S2_cg; norm_num
    dsimp [S2_lhsG_qs]
    simp only [evalMM_append, evalMM_cons, evalMM_nil, add_zero, evalM_scaleM, evalMM_map_scaleM,
      evalMM_map_swapUVM, evalMM_map_swapVTM, evalMM_map_rotLeftM,
      S2_gR_base_eq, S2_R_base_eq]
    rw [hcg']
    push_cast at hmu hmv hmt ⊢
    rw [hcu, hcv, hct, hmu, hmv, hmt, S2_Ctot_eq]
    ring
  have hrhs : 0 ≤ evalMM u v t S2_rhsG_qs := by
    have ht0 : 0 ≤ ((50 : ℤ) : ℝ) * (evalM u v t S2_gG0_M * evalMM u v t S2_SG0_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gG0_nonneg) (S2_SG0_nonneg u v t))
    have ht1 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gG1_M * evalMM u v t S2_SG1_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gG1_nonneg hu_lo) (S2_SG1_nonneg u v t))
    have ht2 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gG2_M * evalMM u v t S2_SG2_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gG2_nonneg hv_lo) (S2_SG2_nonneg u v t))
    have ht3 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gG3_M * evalMM u v t S2_SG3_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gG3_nonneg ht_lo) (S2_SG3_nonneg u v t))
    have ht4 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gG4_M * evalMM u v t S2_SG4_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gG4_nonneg hu_lt) (S2_SG4_nonneg u v t))
    have ht5 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gG5_M * evalMM u v t S2_SG5_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gG5_nonneg hv_lt) (S2_SG5_nonneg u v t))
    have ht6 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gG6_M * evalMM u v t S2_SG6_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gG6_nonneg ht_lt) (S2_SG6_nonneg u v t))
    have ht7 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gG7_M * evalMM u v t S2_SG7_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S2_gG7_nonneg hdet) (S2_SG7_nonneg u v t))
    have hval : evalMM u v t S2_rhsG_qs = ((50 : ℤ) : ℝ) * (evalM u v t S2_gG0_M * evalMM u v t S2_SG0_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gG1_M * evalMM u v t S2_SG1_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gG2_M * evalMM u v t S2_SG2_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S2_gG3_M * evalMM u v t S2_SG3_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gG4_M * evalMM u v t S2_SG4_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gG5_M * evalMM u v t S2_SG5_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gG6_M * evalMM u v t S2_SG6_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S2_gG7_M * evalMM u v t S2_SG7_qs) := by
      dsimp [S2_rhsG_qs]
      simp only [evalMM_append, evalMM_map_scaleM, evalMM_map_mulList]
    rw [hval]
    linarith only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  rw [← heq, hlhs] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs S2_Ctot_pos


private theorem S2_tri_distinct :
    (∀ y ∈ TA_set, y.1 = 0 ∧ y.2.1 = 1 ∧ y.1 ≠ y.2.1 ∧ y.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2) ∧
    (∀ y ∈ TB_set, y.1 ≠ y.2.1 ∧ y.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2) ∧
    (∀ y ∈ TG_set, y.1 ≠ y.2.1 ∧ y.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2) := by decide +kernel

lemma S2_slab_holds (X : Points 7) (hcfg : Configuration X) (hM601 : M601)
    (p q : Fin 7) (hpq : p < q)
    (hlo : (-(96 : ℝ) / 100) ≤ ⟪X p, X q⟫) (hhi : ⟪X p, X q⟫ ≤ (-(94 : ℝ) / 100))
    (hmin : ∀ i j : Fin 7, i < j → ⟪X p, X q⟫ ≤ ⟪X i, X j⟫) :
    (41 : ℝ) / 4 < Energy (dot rieszTwo) X := by
  have hb := slab_points_bounds X hcfg p q hpq (-(96 : ℝ) / 100) (-(94 : ℝ) / 100)
    (by norm_num) hlo hhi hmin
  rcases hb with ⟨hUnit, hsym, hdiag, h01, hpair, hdet⟩
  set σ := pairPerm p q
  set Y : Points 7 := X ∘ σ
  set u : Fin 7 → Fin 7 → ℝ := fun i j => ⟪Y i, Y j⟫
  have hid := m604_sum_id S2_HA S2_HB S2_HC S2_Ba S2_Cb S2_P_fn S2_R_fn
    S2_P_sym S2_R_sym u hsym hdiag S2_ca S2_cb S2_cg S2_e S2_hconst
  have htd := S2_tri_distinct
  have hdA : 0 ≤ ∑ y ∈ TA_set,
      ((S2_HA (u y.1 y.2.1) - 2 * (S2_P_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) +
        S2_P_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) + S2_P_fn (u y.1 y.2.1) (u y.1 y.2.1) 1)) / 5 +
        S2_Ba (u y.1 y.2.2) + S2_Ba (u y.2.1 y.2.2) - S2_ca -
        2 * (S2_P_fn (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) +
          S2_P_fn (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          S2_R_fn (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    refine Finset.sum_nonneg fun y hy => ?_
    rcases htd.1 y hy with ⟨h0, h1, h12, h13, h23⟩
    have huv01 : (-(96 : ℝ) / 100) ≤ u y.1 y.2.1 ∧ u y.1 y.2.1 ≤ (-(94 : ℝ) / 100) := by
      simpa [h0, h1] using h01
    have hp13 := hpair y.1 y.2.2 h13
    have hp23 := hpair y.2.1 y.2.2 h23
    exact S2_idA_nonneg huv01.1 huv01.2 hp13.1 hp13.2.le hp23.1 hp23.2.le (hdet y.1 y.2.1 y.2.2 h12 h13 h23)
  have hdB : 0 ≤ ∑ y ∈ TB_set,
      ((S2_HB (u y.1 y.2.1) - (S2_P_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) +
          S2_P_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) + S2_P_fn (u y.1 y.2.1) (u y.1 y.2.1) 1) -
          (S2_R_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) + S2_R_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) +
            S2_R_fn (u y.1 y.2.1) (u y.1 y.2.1) 1) - S2_Ba (u y.1 y.2.1)) / 4 +
        (S2_HB (u y.1 y.2.2) - (S2_P_fn 1 (u y.1 y.2.2) (u y.1 y.2.2) +
          S2_P_fn (u y.1 y.2.2) 1 (u y.1 y.2.2) + S2_P_fn (u y.1 y.2.2) (u y.1 y.2.2) 1) -
          (S2_R_fn 1 (u y.1 y.2.2) (u y.1 y.2.2) + S2_R_fn (u y.1 y.2.2) 1 (u y.1 y.2.2) +
            S2_R_fn (u y.1 y.2.2) (u y.1 y.2.2) 1) - S2_Ba (u y.1 y.2.2)) / 4 +
        S2_Cb (u y.2.1 y.2.2) - S2_cb -
        2 * (S2_P_fn (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) +
          S2_R_fn (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          S2_R_fn (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    refine Finset.sum_nonneg fun y hy => ?_
    rcases htd.2.1 y hy with ⟨h12, h13, h23⟩
    have hp12 := hpair y.1 y.2.1 h12
    have hp13 := hpair y.1 y.2.2 h13
    have hp23 := hpair y.2.1 y.2.2 h23
    exact S2_idB_nonneg hp12.1 hp12.2.le hp13.1 hp13.2.le hp23.1 hp23.2.le (hdet y.1 y.2.1 y.2.2 h12 h13 h23)
  have hdG : 0 ≤ ∑ y ∈ TG_set,
      ((S2_HC (u y.1 y.2.1) - 2 * (S2_R_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) +
          S2_R_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) + S2_R_fn (u y.1 y.2.1) (u y.1 y.2.1) 1) - 2 * S2_Cb (u y.1 y.2.1)) / 3 +
        (S2_HC (u y.1 y.2.2) - 2 * (S2_R_fn 1 (u y.1 y.2.2) (u y.1 y.2.2) +
          S2_R_fn (u y.1 y.2.2) 1 (u y.1 y.2.2) + S2_R_fn (u y.1 y.2.2) (u y.1 y.2.2) 1) - 2 * S2_Cb (u y.1 y.2.2)) / 3 +
        (S2_HC (u y.2.1 y.2.2) - 2 * (S2_R_fn 1 (u y.2.1 y.2.2) (u y.2.1 y.2.2) +
          S2_R_fn (u y.2.1 y.2.2) 1 (u y.2.1 y.2.2) + S2_R_fn (u y.2.1 y.2.2) (u y.2.1 y.2.2) 1) - 2 * S2_Cb (u y.2.1 y.2.2)) / 3 -
        S2_cg -
        2 * (S2_R_fn (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) +
          S2_R_fn (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          S2_R_fn (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    refine Finset.sum_nonneg fun y hy => ?_
    rcases htd.2.2 y hy with ⟨h12, h13, h23⟩
    have hp12 := hpair y.1 y.2.1 h12
    have hp13 := hpair y.1 y.2.2 h13
    have hp23 := hpair y.2.1 y.2.2 h23
    exact S2_idG_nonneg hp12.1 hp12.2.le hp13.1 hp13.2.le hp23.1 hp23.2.le (hdet y.1 y.2.1 y.2.2 h12 h13 h23)
  have hSP : 0 ≤ ∑ c ∈ ({0, 1} : Finset (Fin 7)), ∑ j : Fin 7, ∑ l : Fin 7, S2_P_fn (u c j) (u c l) (u j l) :=
    Finset.sum_nonneg fun c _ => S2_P_center_nonneg hM601 hUnit c
  have hSR : 0 ≤ ∑ c ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), ∑ j : Fin 7, ∑ l : Fin 7, S2_R_fn (u c j) (u c l) (u j l) :=
    Finset.sum_nonneg fun c _ => S2_R_center_nonneg hM601 hUnit c
  have hsum : S2_e ≤ S2_HA (u 0 1) + (∑ pq ∈ B_pairs, S2_HB (u pq.1 pq.2)) + (∑ pq ∈ G_pairs, S2_HC (u pq.1 pq.2)) := by
    linarith only [hid, hdA, hdB, hdG, hSP, hSR]
  have hegt : (41 : ℝ) / 4 < S2_e := by unfold S2_e; norm_num
  exact slab_conclude X p q (-(96 : ℝ) / 100) (-(94 : ℝ) / 100) S2_e hegt
    S2_HA S2_HB S2_HC S2_HA_le S2_HB_le S2_HC_le h01 hpair hsum

end Sphere.Work.M604
