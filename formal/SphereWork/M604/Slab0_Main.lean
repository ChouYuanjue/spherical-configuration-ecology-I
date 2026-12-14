import SphereWork.M604.Slab0_Min
import SphereWork.M604.Slab0_SA0_Data
import SphereWork.M604.Slab0_SA0_R0
import SphereWork.M604.Slab0_SA0_R1
import SphereWork.M604.Slab0_SA0_R2
import SphereWork.M604.Slab0_SA0_R3
import SphereWork.M604.Slab0_SA0_R4
import SphereWork.M604.Slab0_SA0_R5
import SphereWork.M604.Slab0_SA0_R6
import SphereWork.M604.Slab0_SA0_R7
import SphereWork.M604.Slab0_SA0
import SphereWork.M604.Slab0_SA1
import SphereWork.M604.Slab0_SA2
import SphereWork.M604.Slab0_SA3
import SphereWork.M604.Slab0_SA4
import SphereWork.M604.Slab0_SB0_Data
import SphereWork.M604.Slab0_SB0_R0
import SphereWork.M604.Slab0_SB0_R1
import SphereWork.M604.Slab0_SB0_R2
import SphereWork.M604.Slab0_SB0_R3
import SphereWork.M604.Slab0_SB0_R4
import SphereWork.M604.Slab0_SB0_R5
import SphereWork.M604.Slab0_SB0_R6
import SphereWork.M604.Slab0_SB0_R7
import SphereWork.M604.Slab0_SB0
import SphereWork.M604.Slab0_SB1
import SphereWork.M604.Slab0_SB2
import SphereWork.M604.Slab0_SB3
import SphereWork.M604.Slab0_SB4
import SphereWork.M604.Slab0_SG0_Data
import SphereWork.M604.Slab0_SG0_R0
import SphereWork.M604.Slab0_SG0_R1
import SphereWork.M604.Slab0_SG0_R2
import SphereWork.M604.Slab0_SG0_R3
import SphereWork.M604.Slab0_SG0_R4
import SphereWork.M604.Slab0_SG0_R5
import SphereWork.M604.Slab0_SG0_R6
import SphereWork.M604.Slab0_SG0_R7
import SphereWork.M604.Slab0_SG0
import SphereWork.M604.Slab0_SG1
import SphereWork.M604.Slab0_SG2
import SphereWork.M604.Slab0_SG3
import SphereWork.M604.Slab0_SG4

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

private def S0_gP_base_0 : List Mon4 := [⟨0, 0, 0, 159069758050341234846750000⟩, ⟨1, 0, 0, 168089572982726350956000000⟩, ⟨2, 0, 0, -255040993377067708710900000⟩, ⟨3, 0, 0, 1694098471266462023162400000⟩, ⟨4, 0, 0, 531008186258268728509500000⟩, ⟨5, 0, 0, 1753569350652954204770400000⟩, ⟨6, 0, 0, 3489344970263586932097600000⟩, ⟨7, 0, 0, 1408691319996540358178400000⟩, ⟨8, 0, 0, -1924946621515000998164250000⟩, ⟨9, 0, 0, -2279592465316106500560000000⟩, ⟨10, 0, 0, -573447179176749134357100000⟩]
private def S0_gP_base_qs : List (List Mon4) := [S0_gP_base_0]
private def S0_gR_base_0 : List Mon4 := [⟨0, 0, 0, 94595443214221028379300000⟩, ⟨1, 0, 0, 78356704664551034521800000⟩, ⟨2, 0, 0, -730508774130582895498050000⟩, ⟨3, 0, 0, 685238309595688899250200000⟩, ⟨4, 0, 0, 1366749318340110561456600000⟩, ⟨5, 0, 0, 142603050235767293772600000⟩, ⟨6, 0, 0, -584619686496694637688900000⟩, ⟨7, 0, 0, 304809496860001883950200000⟩, ⟨8, 0, 0, 690490655827426763809500000⟩, ⟨9, 0, 0, 312624941186731091318400000⟩, ⟨10, 0, 0, 54292420683036544158150000⟩]
private def S0_gR_base_qs : List (List Mon4) := [S0_gR_base_0]

private theorem S0_gP_ok :
    (((S0_P_base_qs.map eval1XXM ++ S0_P_base_qs.map evalX1XM ++ S0_P_base_qs.map evalXX1M).all
        fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      (S0_gP_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide ((S0_P_base_qs.map eval1XXM ++ S0_P_base_qs.map evalX1XM ++ S0_P_base_qs.map evalXX1M).length ≤ 1024) &&
      decide (S0_gP_base_qs.length ≤ 1024) &&
      eqS (toSTreeM (S0_P_base_qs.map eval1XXM ++ S0_P_base_qs.map evalX1XM ++ S0_P_base_qs.map evalXX1M))
          (toSTreeM S0_gP_base_qs)) = true := by decide +kernel

private theorem S0_gR_ok :
    (((S0_R_base_qs.map eval1XXM ++ S0_R_base_qs.map evalX1XM ++ S0_R_base_qs.map evalXX1M).all
        fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      (S0_gR_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide ((S0_R_base_qs.map eval1XXM ++ S0_R_base_qs.map evalX1XM ++ S0_R_base_qs.map evalXX1M).length ≤ 1024) &&
      decide (S0_gR_base_qs.length ≤ 1024) &&
      eqS (toSTreeM (S0_R_base_qs.map eval1XXM ++ S0_R_base_qs.map evalX1XM ++ S0_R_base_qs.map evalXX1M))
          (toSTreeM S0_gR_base_qs)) = true := by decide +kernel

private lemma S0_gP_base_eq (u v t : ℝ) :
    evalMM u v t S0_gP_base_qs =
      (S0_Cbase : ℝ) * (S0_P_fn 1 u u + S0_P_fn u 1 u + S0_P_fn u u 1) := by
  have h := S0_gP_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have heq := evalMM_of_eqS h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 u v t
  rw [← heq]
  simp only [evalMM_append, evalMM_map_eval1XXM, evalMM_map_evalX1XM, evalMM_map_evalXX1M, S0_P_base_eq]
  ring

private lemma S0_gR_base_eq (u v t : ℝ) :
    evalMM u v t S0_gR_base_qs =
      (S0_Cbase : ℝ) * (S0_R_fn 1 u u + S0_R_fn u 1 u + S0_R_fn u u 1) := by
  have h := S0_gR_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have heq := evalMM_of_eqS h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 u v t
  rw [← heq]
  simp only [evalMM_append, evalMM_map_eval1XXM, evalMM_map_evalX1XM, evalMM_map_evalXX1M, S0_R_base_eq]
  ring

private def S0_gA0_M : List Mon4 := [⟨0, 0, 0, 1⟩]

private lemma S0_gA0_nonneg {u v t : ℝ} :
    0 ≤ evalM u v t S0_gA0_M := by
  have heq : evalM u v t S0_gA0_M = 1 := by
    simp only [evalM, S0_gA0_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]; norm_num

private def S0_gA1_M : List Mon4 := [⟨0, 0, 0, 99⟩, ⟨1, 0, 0, 100⟩]

private lemma S0_gA1_nonneg {u v t : ℝ} (hu_lo : (-(99 : ℝ) / 100) ≤ u) :
    0 ≤ evalM u v t S0_gA1_M := by
  have heq : evalM u v t S0_gA1_M = (100 : ℝ) * u + (99 : ℝ) := by
    simp only [evalM, S0_gA1_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lo]

private def S0_gA2_M : List Mon4 := [⟨0, 0, 0, -49⟩, ⟨1, 0, 0, -50⟩]

private lemma S0_gA2_nonneg {u v t : ℝ} (hu_hi : u ≤ (-(98 : ℝ) / 100)) :
    0 ≤ evalM u v t S0_gA2_M := by
  have heq : evalM u v t S0_gA2_M = -(50 : ℝ) * u + (-(49 : ℝ)) := by
    simp only [evalM, S0_gA2_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_hi]

private def S0_gA3_M : List Mon4 := [⟨0, 0, 0, 99⟩, ⟨0, 1, 0, 100⟩]

private lemma S0_gA3_nonneg {u v t : ℝ} (hv_lo : (-(99 : ℝ) / 100) ≤ v) :
    0 ≤ evalM u v t S0_gA3_M := by
  have heq : evalM u v t S0_gA3_M = (100 : ℝ) * v + (99 : ℝ) := by
    simp only [evalM, S0_gA3_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lo]

private def S0_gA4_M : List Mon4 := [⟨0, 0, 0, 99⟩, ⟨0, 0, 1, 100⟩]

private lemma S0_gA4_nonneg {u v t : ℝ} (ht_lo : (-(99 : ℝ) / 100) ≤ t) :
    0 ≤ evalM u v t S0_gA4_M := by
  have heq : evalM u v t S0_gA4_M = (100 : ℝ) * t + (99 : ℝ) := by
    simp only [evalM, S0_gA4_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lo]

private def S0_gA5_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩]

private lemma S0_gA5_nonneg {u v t : ℝ} (hv_lt : v ≤ 1) :
    0 ≤ evalM u v t S0_gA5_M := by
  have heq : evalM u v t S0_gA5_M = 1 - v := by
    simp only [evalM, S0_gA5_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lt]

private def S0_gA6_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩]

private lemma S0_gA6_nonneg {u v t : ℝ} (ht_lt : t ≤ 1) :
    0 ≤ evalM u v t S0_gA6_M := by
  have heq : evalM u v t S0_gA6_M = 1 - t := by
    simp only [evalM, S0_gA6_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lt]

private def S0_gA7_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 2, -1⟩, ⟨0, 2, 0, -1⟩, ⟨1, 1, 1, 2⟩, ⟨2, 0, 0, -1⟩]

private lemma S0_gA7_nonneg {u v t : ℝ} (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ evalM u v t S0_gA7_M := by
  have heq : evalM u v t S0_gA7_M = 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t := by
    simp only [evalM, S0_gA7_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hdet]

private def S0_gA8_M : List Mon4 := [⟨0, 0, 0, -4851⟩, ⟨1, 0, 0, -9850⟩, ⟨2, 0, 0, -5000⟩]

private lemma S0_gA8_nonneg {u v t : ℝ} (hu_lo : (-(99 : ℝ) / 100) ≤ u) (hu_hi : u ≤ (-(98 : ℝ) / 100)) :
    0 ≤ evalM u v t S0_gA8_M := by
  have heq : evalM u v t S0_gA8_M = (5000 : ℝ) * ((u - (-(99 : ℝ) / 100)) * (-(98 : ℝ) / 100 - u)) := by
    simp only [evalM, S0_gA8_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]
  exact mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hu_lo) (sub_nonneg.mpr hu_hi))

private def S0_gB0_M : List Mon4 := [⟨0, 0, 0, 1⟩]

private lemma S0_gB0_nonneg {u v t : ℝ} :
    0 ≤ evalM u v t S0_gB0_M := by
  have heq : evalM u v t S0_gB0_M = 1 := by
    simp only [evalM, S0_gB0_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]; norm_num

private def S0_gB1_M : List Mon4 := [⟨0, 0, 0, 99⟩, ⟨1, 0, 0, 100⟩]

private lemma S0_gB1_nonneg {u v t : ℝ} (hu_lo : (-(99 : ℝ) / 100) ≤ u) :
    0 ≤ evalM u v t S0_gB1_M := by
  have heq : evalM u v t S0_gB1_M = (100 : ℝ) * u + (99 : ℝ) := by
    simp only [evalM, S0_gB1_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lo]

private def S0_gB2_M : List Mon4 := [⟨0, 0, 0, 99⟩, ⟨0, 1, 0, 100⟩]

private lemma S0_gB2_nonneg {u v t : ℝ} (hv_lo : (-(99 : ℝ) / 100) ≤ v) :
    0 ≤ evalM u v t S0_gB2_M := by
  have heq : evalM u v t S0_gB2_M = (100 : ℝ) * v + (99 : ℝ) := by
    simp only [evalM, S0_gB2_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lo]

private def S0_gB3_M : List Mon4 := [⟨0, 0, 0, 99⟩, ⟨0, 0, 1, 100⟩]

private lemma S0_gB3_nonneg {u v t : ℝ} (ht_lo : (-(99 : ℝ) / 100) ≤ t) :
    0 ≤ evalM u v t S0_gB3_M := by
  have heq : evalM u v t S0_gB3_M = (100 : ℝ) * t + (99 : ℝ) := by
    simp only [evalM, S0_gB3_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lo]

private def S0_gB4_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩]

private lemma S0_gB4_nonneg {u v t : ℝ} (hu_lt : u ≤ 1) :
    0 ≤ evalM u v t S0_gB4_M := by
  have heq : evalM u v t S0_gB4_M = 1 - u := by
    simp only [evalM, S0_gB4_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lt]

private def S0_gB5_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩]

private lemma S0_gB5_nonneg {u v t : ℝ} (hv_lt : v ≤ 1) :
    0 ≤ evalM u v t S0_gB5_M := by
  have heq : evalM u v t S0_gB5_M = 1 - v := by
    simp only [evalM, S0_gB5_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lt]

private def S0_gB6_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩]

private lemma S0_gB6_nonneg {u v t : ℝ} (ht_lt : t ≤ 1) :
    0 ≤ evalM u v t S0_gB6_M := by
  have heq : evalM u v t S0_gB6_M = 1 - t := by
    simp only [evalM, S0_gB6_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lt]

private def S0_gB7_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 2, -1⟩, ⟨0, 2, 0, -1⟩, ⟨1, 1, 1, 2⟩, ⟨2, 0, 0, -1⟩]

private lemma S0_gB7_nonneg {u v t : ℝ} (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ evalM u v t S0_gB7_M := by
  have heq : evalM u v t S0_gB7_M = 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t := by
    simp only [evalM, S0_gB7_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hdet]

private def S0_gG0_M : List Mon4 := [⟨0, 0, 0, 1⟩]

private lemma S0_gG0_nonneg {u v t : ℝ} :
    0 ≤ evalM u v t S0_gG0_M := by
  have heq : evalM u v t S0_gG0_M = 1 := by
    simp only [evalM, S0_gG0_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]; norm_num

private def S0_gG1_M : List Mon4 := [⟨0, 0, 0, 99⟩, ⟨1, 0, 0, 100⟩]

private lemma S0_gG1_nonneg {u v t : ℝ} (hu_lo : (-(99 : ℝ) / 100) ≤ u) :
    0 ≤ evalM u v t S0_gG1_M := by
  have heq : evalM u v t S0_gG1_M = (100 : ℝ) * u + (99 : ℝ) := by
    simp only [evalM, S0_gG1_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lo]

private def S0_gG2_M : List Mon4 := [⟨0, 0, 0, 99⟩, ⟨0, 1, 0, 100⟩]

private lemma S0_gG2_nonneg {u v t : ℝ} (hv_lo : (-(99 : ℝ) / 100) ≤ v) :
    0 ≤ evalM u v t S0_gG2_M := by
  have heq : evalM u v t S0_gG2_M = (100 : ℝ) * v + (99 : ℝ) := by
    simp only [evalM, S0_gG2_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lo]

private def S0_gG3_M : List Mon4 := [⟨0, 0, 0, 99⟩, ⟨0, 0, 1, 100⟩]

private lemma S0_gG3_nonneg {u v t : ℝ} (ht_lo : (-(99 : ℝ) / 100) ≤ t) :
    0 ≤ evalM u v t S0_gG3_M := by
  have heq : evalM u v t S0_gG3_M = (100 : ℝ) * t + (99 : ℝ) := by
    simp only [evalM, S0_gG3_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lo]

private def S0_gG4_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩]

private lemma S0_gG4_nonneg {u v t : ℝ} (hu_lt : u ≤ 1) :
    0 ≤ evalM u v t S0_gG4_M := by
  have heq : evalM u v t S0_gG4_M = 1 - u := by
    simp only [evalM, S0_gG4_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lt]

private def S0_gG5_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩]

private lemma S0_gG5_nonneg {u v t : ℝ} (hv_lt : v ≤ 1) :
    0 ≤ evalM u v t S0_gG5_M := by
  have heq : evalM u v t S0_gG5_M = 1 - v := by
    simp only [evalM, S0_gG5_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lt]

private def S0_gG6_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩]

private lemma S0_gG6_nonneg {u v t : ℝ} (ht_lt : t ≤ 1) :
    0 ≤ evalM u v t S0_gG6_M := by
  have heq : evalM u v t S0_gG6_M = 1 - t := by
    simp only [evalM, S0_gG6_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lt]

private def S0_gG7_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 2, -1⟩, ⟨0, 2, 0, -1⟩, ⟨1, 1, 1, 2⟩, ⟨2, 0, 0, -1⟩]

private lemma S0_gG7_nonneg {u v t : ℝ} (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ evalM u v t S0_gG7_M := by
  have heq : evalM u v t S0_gG7_M = 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t := by
    simp only [evalM, S0_gG7_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hdet]

private noncomputable def S0_ca : ℝ := (624344861213305 : ℝ) / (9007199254740992 : ℝ)
private noncomputable def S0_cb : ℝ := (5881420456344843 : ℝ) / (72057594037927936 : ℝ)
private noncomputable def S0_cg : ℝ := (9894975242770292901 : ℝ) / (9223372036854775808 : ℝ)
private noncomputable def S0_e : ℝ := (2885202953777237 : ℝ) / (281474976710656 : ℝ)

private theorem S0_sum111_ok :
    (S0_P_base_qs.map sumCoeffM).sum = 1390281456695318496909600000 ∧
    (S0_R_base_qs.map sumCoeffM).sum = 804877293326752522476600000 := by decide +kernel

private lemma S0_hconst :
    5 * S0_ca + 20 * S0_cb + 10 * S0_cg =
      S0_e + 2 * S0_P_fn 1 1 1 + 5 * S0_R_fn 1 1 1 := by
  have h111 := S0_sum111_ok
  have hP1 : (S0_Cbase : ℝ) * S0_P_fn 1 1 1 = (1390281456695318496909600000 : ℝ) := by
    rw [← S0_P_base_eq 1 1 1, ← evalMM_sumCoeff]; exact_mod_cast h111.1
  have hR1 : (S0_Cbase : ℝ) * S0_R_fn 1 1 1 = (804877293326752522476600000 : ℝ) := by
    rw [← S0_R_base_eq 1 1 1, ← evalMM_sumCoeff]; exact_mod_cast h111.2
  have hCb : (S0_Cbase : ℝ) ≠ 0 := S0_Cbase_pos.ne'
  apply mul_left_cancel₀ hCb
  have hL : (S0_Cbase : ℝ) * (5 * S0_ca + 20 * S0_cb + 10 * S0_cg) =
      (S0_Cbase : ℝ) * S0_e + 2 * (1390281456695318496909600000 : ℝ) + 5 * (804877293326752522476600000 : ℝ) := by
    unfold S0_Cbase S0_ca S0_cb S0_cg S0_e; norm_num
  rw [hL, mul_add, mul_add, mul_left_comm (S0_Cbase : ℝ) 2, hP1, mul_left_comm (S0_Cbase : ℝ) 5, hR1]


private def S0_lhsA_qs : List (List Mon4) :=
  [scaleM (461260800000) (poly1DToM S0_HA_cs)] ++
  (S0_gP_base_qs.map (scaleM (-24))) ++
  [scaleM (2306304000000) (swapUVM (poly1DToM S0_Ba_cs))] ++
  [scaleM (2306304000000) (swapVTM (swapUVM (poly1DToM S0_Ba_cs)))] ++
  [[⟨0, 0, 0, -(11519432406365521397760000000)⟩]] ++
  (S0_P_base_qs.map (scaleM (-120))) ++
  ((S0_P_base_qs.map swapVTM).map (scaleM (-120))) ++
  ((S0_R_base_qs.map rotLeftM).map (scaleM (-120)))

private def S0_rhsA_qs : List (List Mon4) :=
  ((S0_SA0_qs.map (mulListM S0_gA0_M)).map (scaleM (1))) ++
  ((S0_SA1_qs.map (mulListM S0_gA1_M)).map (scaleM (90090000))) ++
  ((S0_SA2_qs.map (mulListM S0_gA2_M)).map (scaleM (180180000))) ++
  ((S0_SA3_qs.map (mulListM S0_gA3_M)).map (scaleM (90090000))) ++
  ((S0_SA4_qs.map (mulListM S0_gA4_M)).map (scaleM (90090000))) ++
  ((S0_SA5_qs.map (mulListM S0_gA5_M)).map (scaleM (9009000000))) ++
  ((S0_SA6_qs.map (mulListM S0_gA6_M)).map (scaleM (9009000000))) ++
  ((S0_SA7_qs.map (mulListM S0_gA7_M)).map (scaleM (9009000000))) ++
  ((S0_SA8_qs.map (mulListM S0_gA8_M)).map (scaleM (1801800)))

private theorem S0_idA_ok :
    (S0_lhsA_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S0_rhsA_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S0_lhsA_qs.length ≤ 1024 ∧ S0_rhsA_qs.length ≤ 1024 ∧
    eqS (toSTreeM S0_lhsA_qs) (toSTreeM S0_rhsA_qs) = true := by decide +kernel

private lemma S0_idA_nonneg {u v t : ℝ}
    (hu_lo : (-(99 : ℝ) / 100) ≤ u) (hu_hi : u ≤ (-(98 : ℝ) / 100))
    (hv_lo : (-(99 : ℝ) / 100) ≤ v) (hv_lt : v ≤ 1)
    (ht_lo : (-(99 : ℝ) / 100) ≤ t) (ht_lt : t ≤ 1)
    (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ (S0_HA u - 2 * (S0_P_fn 1 u u + S0_P_fn u 1 u + S0_P_fn u u 1)) / 5 +
      S0_Ba v + S0_Ba t - S0_ca -
      2 * (S0_P_fn u v t + S0_P_fn u t v + S0_R_fn v t u) := by
  have hok := S0_idA_ok
  have heq := evalMM_of_eqS hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2 u v t
  have hlhs : evalMM u v t S0_lhsA_qs =
      (S0_Ctot : ℝ) * ((S0_HA u - 2 * (S0_P_fn 1 u u + S0_P_fn u 1 u + S0_P_fn u u 1)) / 5 +
        S0_Ba v + S0_Ba t - S0_ca -
        2 * (S0_P_fn u v t + S0_P_fn u t v + S0_R_fn v t u)) := by
    have hha : (461260800000 : ℝ) * evalM u v t (poly1DToM S0_HA_cs) = (S0_Ctot : ℝ) * (S0_HA u / 5) := by
      rw [← S0_HA_evalM u v t]
      have hsc : 5 * (461260800000 : ℝ) * (S0_HA_den : ℝ) = (S0_Ctot : ℝ) := by
        unfold S0_HA_den S0_Ctot; norm_num
      rw [← hsc]; ring
    have hbv : (2306304000000 : ℝ) * evalM u v t (swapUVM (poly1DToM S0_Ba_cs)) = (S0_Ctot : ℝ) * S0_Ba v := by
      rw [evalM_swapUVM, ← S0_Ba_evalM v u t]
      have hsc : (2306304000000 : ℝ) * (S0_Ba_den : ℝ) = (S0_Ctot : ℝ) := by unfold S0_Ba_den S0_Ctot; norm_num
      rw [← hsc]; ring
    have hbt : (2306304000000 : ℝ) * evalM u v t (swapVTM (swapUVM (poly1DToM S0_Ba_cs))) = (S0_Ctot : ℝ) * S0_Ba t := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S0_Ba_evalM t u v]
      have hsc : (2306304000000 : ℝ) * (S0_Ba_den : ℝ) = (S0_Ctot : ℝ) := by unfold S0_Ba_den S0_Ctot; norm_num
      rw [← hsc]; ring
    have hca'_raw : evalM u v t [⟨0, 0, 0, -(11519432406365521397760000000)⟩] = ((-(11519432406365521397760000000 : ℤ) : ℝ)) := by
      simp only [evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
    have hca' : evalM u v t [⟨0, 0, 0, -(11519432406365521397760000000)⟩] = -(S0_Ctot : ℝ) * S0_ca := by
      rw [hca'_raw]; unfold S0_Ctot S0_ca; norm_num
    dsimp [S0_lhsA_qs]
    simp only [evalMM_append, evalMM_cons, evalMM_nil, add_zero, evalM_scaleM, evalMM_map_scaleM,
      evalMM_map_swapVTM, evalMM_map_rotLeftM,
      S0_gP_base_eq, S0_P_base_eq, S0_R_base_eq]
    rw [hca']
    push_cast
    rw [hha, hbv, hbt, S0_Ctot_eq]
    ring
  have hrhs : 0 ≤ evalMM u v t S0_rhsA_qs := by
    have ht0 : 0 ≤ ((1 : ℤ) : ℝ) * (evalM u v t S0_gA0_M * evalMM u v t S0_SA0_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gA0_nonneg) (S0_SA0_nonneg u v t))
    have ht1 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gA1_M * evalMM u v t S0_SA1_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gA1_nonneg hu_lo) (S0_SA1_nonneg u v t))
    have ht2 : 0 ≤ ((180180000 : ℤ) : ℝ) * (evalM u v t S0_gA2_M * evalMM u v t S0_SA2_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gA2_nonneg hu_hi) (S0_SA2_nonneg u v t))
    have ht3 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gA3_M * evalMM u v t S0_SA3_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gA3_nonneg hv_lo) (S0_SA3_nonneg u v t))
    have ht4 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gA4_M * evalMM u v t S0_SA4_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gA4_nonneg ht_lo) (S0_SA4_nonneg u v t))
    have ht5 : 0 ≤ ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gA5_M * evalMM u v t S0_SA5_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gA5_nonneg hv_lt) (S0_SA5_nonneg u v t))
    have ht6 : 0 ≤ ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gA6_M * evalMM u v t S0_SA6_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gA6_nonneg ht_lt) (S0_SA6_nonneg u v t))
    have ht7 : 0 ≤ ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gA7_M * evalMM u v t S0_SA7_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gA7_nonneg hdet) (S0_SA7_nonneg u v t))
    have ht8 : 0 ≤ ((1801800 : ℤ) : ℝ) * (evalM u v t S0_gA8_M * evalMM u v t S0_SA8_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gA8_nonneg hu_lo hu_hi) (S0_SA8_nonneg u v t))
    have hval : evalMM u v t S0_rhsA_qs = ((1 : ℤ) : ℝ) * (evalM u v t S0_gA0_M * evalMM u v t S0_SA0_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gA1_M * evalMM u v t S0_SA1_qs) + ((180180000 : ℤ) : ℝ) * (evalM u v t S0_gA2_M * evalMM u v t S0_SA2_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gA3_M * evalMM u v t S0_SA3_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gA4_M * evalMM u v t S0_SA4_qs) + ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gA5_M * evalMM u v t S0_SA5_qs) + ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gA6_M * evalMM u v t S0_SA6_qs) + ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gA7_M * evalMM u v t S0_SA7_qs) + ((1801800 : ℤ) : ℝ) * (evalM u v t S0_gA8_M * evalMM u v t S0_SA8_qs) := by
      dsimp [S0_rhsA_qs]
      simp only [evalMM_append, evalMM_map_scaleM, evalMM_map_mulList]
    rw [hval]
    linarith only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]
  rw [← heq, hlhs] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs S0_Ctot_pos


private def S0_lhsB_qs : List (List Mon4) :=
  [scaleM (4612608000000) (poly1DToM S0_HB_cs), scaleM (4612608000000) (swapUVM (poly1DToM S0_HB_cs))] ++
  (S0_gP_base_qs.map (scaleM (-15))) ++
  ((S0_gP_base_qs.map swapUVM).map (scaleM (-15))) ++
  (S0_gR_base_qs.map (scaleM (-15))) ++
  ((S0_gR_base_qs.map swapUVM).map (scaleM (-15))) ++
  [scaleM (-(576576000000)) (poly1DToM S0_Ba_cs), scaleM (-(576576000000)) (swapUVM (poly1DToM S0_Ba_cs))] ++
  [scaleM (2306304000000) (swapVTM (swapUVM (poly1DToM S0_Cb_cs)))] ++
  [[⟨0, 0, 0, -(13564343524149936790272000000)⟩]] ++
  (S0_P_base_qs.map (scaleM (-120))) ++
  ((S0_R_base_qs.map swapVTM).map (scaleM (-120))) ++
  ((S0_R_base_qs.map rotLeftM).map (scaleM (-120)))

private def S0_rhsB_qs : List (List Mon4) :=
  ((S0_SB0_qs.map (mulListM S0_gB0_M)).map (scaleM (100))) ++
  ((S0_SB1_qs.map (mulListM S0_gB1_M)).map (scaleM (90090000))) ++
  ((S0_SB2_qs.map (mulListM S0_gB2_M)).map (scaleM (90090000))) ++
  ((S0_SB3_qs.map (mulListM S0_gB3_M)).map (scaleM (90090000))) ++
  ((S0_SB4_qs.map (mulListM S0_gB4_M)).map (scaleM (9009000000))) ++
  ((S0_SB5_qs.map (mulListM S0_gB5_M)).map (scaleM (9009000000))) ++
  ((S0_SB6_qs.map (mulListM S0_gB6_M)).map (scaleM (9009000000))) ++
  ((S0_SB7_qs.map (mulListM S0_gB7_M)).map (scaleM (9009000000)))

private theorem S0_idB_ok :
    (S0_lhsB_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S0_rhsB_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S0_lhsB_qs.length ≤ 1024 ∧ S0_rhsB_qs.length ≤ 1024 ∧
    eqS (toSTreeM S0_lhsB_qs) (toSTreeM S0_rhsB_qs) = true := by decide +kernel

private lemma S0_idB_nonneg {u v t : ℝ}
    (hu_lo : (-(99 : ℝ) / 100) ≤ u) (hu_lt : u ≤ 1)
    (hv_lo : (-(99 : ℝ) / 100) ≤ v) (hv_lt : v ≤ 1)
    (ht_lo : (-(99 : ℝ) / 100) ≤ t) (ht_lt : t ≤ 1)
    (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ (S0_HB u - (S0_P_fn 1 u u + S0_P_fn u 1 u + S0_P_fn u u 1) -
        (S0_R_fn 1 u u + S0_R_fn u 1 u + S0_R_fn u u 1) - S0_Ba u) / 4 +
      (S0_HB v - (S0_P_fn 1 v v + S0_P_fn v 1 v + S0_P_fn v v 1) -
        (S0_R_fn 1 v v + S0_R_fn v 1 v + S0_R_fn v v 1) - S0_Ba v) / 4 +
      S0_Cb t - S0_cb -
      2 * (S0_P_fn u v t + S0_R_fn u t v + S0_R_fn v t u) := by
  have hok := S0_idB_ok
  have heq := evalMM_of_eqS hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2 u v t
  have hlhs : evalMM u v t S0_lhsB_qs =
      (S0_Ctot : ℝ) * ((S0_HB u - (S0_P_fn 1 u u + S0_P_fn u 1 u + S0_P_fn u u 1) -
        (S0_R_fn 1 u u + S0_R_fn u 1 u + S0_R_fn u u 1) - S0_Ba u) / 4 +
        (S0_HB v - (S0_P_fn 1 v v + S0_P_fn v 1 v + S0_P_fn v v 1) -
        (S0_R_fn 1 v v + S0_R_fn v 1 v + S0_R_fn v v 1) - S0_Ba v) / 4 +
        S0_Cb t - S0_cb -
        2 * (S0_P_fn u v t + S0_R_fn u t v + S0_R_fn v t u)) := by
    have hbu : (4612608000000 : ℝ) * evalM u v t (poly1DToM S0_HB_cs) = (S0_Ctot : ℝ) * (S0_HB u / 4) := by
      rw [← S0_HB_evalM u v t]
      have hsc : 4 * (4612608000000 : ℝ) * (S0_HB_den : ℝ) = (S0_Ctot : ℝ) := by unfold S0_HB_den S0_Ctot; norm_num
      rw [← hsc]; ring
    have hbv : (4612608000000 : ℝ) * evalM u v t (swapUVM (poly1DToM S0_HB_cs)) = (S0_Ctot : ℝ) * (S0_HB v / 4) := by
      rw [evalM_swapUVM, ← S0_HB_evalM v u t]
      have hsc : 4 * (4612608000000 : ℝ) * (S0_HB_den : ℝ) = (S0_Ctot : ℝ) := by unfold S0_HB_den S0_Ctot; norm_num
      rw [← hsc]; ring
    have hlu : ((-(576576000000 : ℤ) : ℝ)) * evalM u v t (poly1DToM S0_Ba_cs) = -(S0_Ctot : ℝ) * (S0_Ba u / 4) := by
      rw [← S0_Ba_evalM u v t]
      have hsc : 4 * (576576000000 : ℝ) * (S0_Ba_den : ℝ) = (S0_Ctot : ℝ) := by unfold S0_Ba_den S0_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hlv : ((-(576576000000 : ℤ) : ℝ)) * evalM u v t (swapUVM (poly1DToM S0_Ba_cs)) = -(S0_Ctot : ℝ) * (S0_Ba v / 4) := by
      rw [evalM_swapUVM, ← S0_Ba_evalM v u t]
      have hsc : 4 * (576576000000 : ℝ) * (S0_Ba_den : ℝ) = (S0_Ctot : ℝ) := by unfold S0_Ba_den S0_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hmt : (2306304000000 : ℝ) * evalM u v t (swapVTM (swapUVM (poly1DToM S0_Cb_cs))) = (S0_Ctot : ℝ) * S0_Cb t := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S0_Cb_evalM t u v]
      have hsc : (2306304000000 : ℝ) * (S0_Cb_den : ℝ) = (S0_Ctot : ℝ) := by unfold S0_Cb_den S0_Ctot; norm_num
      rw [← hsc]; ring
    have hcb'_raw : evalM u v t [⟨0, 0, 0, -(13564343524149936790272000000)⟩] = ((-(13564343524149936790272000000 : ℤ) : ℝ)) := by
      simp only [evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
    have hcb' : evalM u v t [⟨0, 0, 0, -(13564343524149936790272000000)⟩] = -(S0_Ctot : ℝ) * S0_cb := by
      rw [hcb'_raw]; unfold S0_Ctot S0_cb; norm_num
    dsimp [S0_lhsB_qs]
    simp only [evalMM_append, evalMM_cons, evalMM_nil, add_zero, evalM_scaleM, evalMM_map_scaleM,
      evalMM_map_swapUVM, evalMM_map_swapVTM, evalMM_map_rotLeftM,
      S0_gP_base_eq, S0_gR_base_eq, S0_P_base_eq, S0_R_base_eq]
    rw [hcb']
    push_cast at hlu hlv ⊢
    rw [hbu, hbv, hlu, hlv, hmt, S0_Ctot_eq]
    ring
  have hrhs : 0 ≤ evalMM u v t S0_rhsB_qs := by
    have ht0 : 0 ≤ ((100 : ℤ) : ℝ) * (evalM u v t S0_gB0_M * evalMM u v t S0_SB0_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gB0_nonneg) (S0_SB0_nonneg u v t))
    have ht1 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gB1_M * evalMM u v t S0_SB1_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gB1_nonneg hu_lo) (S0_SB1_nonneg u v t))
    have ht2 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gB2_M * evalMM u v t S0_SB2_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gB2_nonneg hv_lo) (S0_SB2_nonneg u v t))
    have ht3 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gB3_M * evalMM u v t S0_SB3_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gB3_nonneg ht_lo) (S0_SB3_nonneg u v t))
    have ht4 : 0 ≤ ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gB4_M * evalMM u v t S0_SB4_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gB4_nonneg hu_lt) (S0_SB4_nonneg u v t))
    have ht5 : 0 ≤ ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gB5_M * evalMM u v t S0_SB5_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gB5_nonneg hv_lt) (S0_SB5_nonneg u v t))
    have ht6 : 0 ≤ ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gB6_M * evalMM u v t S0_SB6_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gB6_nonneg ht_lt) (S0_SB6_nonneg u v t))
    have ht7 : 0 ≤ ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gB7_M * evalMM u v t S0_SB7_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gB7_nonneg hdet) (S0_SB7_nonneg u v t))
    have hval : evalMM u v t S0_rhsB_qs = ((100 : ℤ) : ℝ) * (evalM u v t S0_gB0_M * evalMM u v t S0_SB0_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gB1_M * evalMM u v t S0_SB1_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gB2_M * evalMM u v t S0_SB2_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gB3_M * evalMM u v t S0_SB3_qs) + ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gB4_M * evalMM u v t S0_SB4_qs) + ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gB5_M * evalMM u v t S0_SB5_qs) + ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gB6_M * evalMM u v t S0_SB6_qs) + ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gB7_M * evalMM u v t S0_SB7_qs) := by
      dsimp [S0_rhsB_qs]
      simp only [evalMM_append, evalMM_map_scaleM, evalMM_map_mulList]
    rw [hval]
    linarith only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  rw [← heq, hlhs] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs S0_Ctot_pos


private def S0_lhsG_qs : List (List Mon4) :=
  [scaleM (6150144000000) (poly1DToM S0_HC_cs),
   scaleM (6150144000000) (swapUVM (poly1DToM S0_HC_cs)),
   scaleM (6150144000000) (swapVTM (swapUVM (poly1DToM S0_HC_cs)))] ++
  (S0_gR_base_qs.map (scaleM (-40))) ++
  ((S0_gR_base_qs.map swapUVM).map (scaleM (-40))) ++
  (((S0_gR_base_qs.map swapUVM).map swapVTM).map (scaleM (-40))) ++
  [scaleM (-(1537536000000)) (poly1DToM S0_Cb_cs),
   scaleM (-(1537536000000)) (swapUVM (poly1DToM S0_Cb_cs)),
   scaleM (-(1537536000000)) (swapVTM (swapUVM (poly1DToM S0_Cb_cs)))] ++
  [[⟨0, 0, 0, -(178287663924235137490218000000)⟩]] ++
  (S0_R_base_qs.map (scaleM (-120))) ++
  ((S0_R_base_qs.map swapVTM).map (scaleM (-120))) ++
  ((S0_R_base_qs.map rotLeftM).map (scaleM (-120)))

private def S0_rhsG_qs : List (List Mon4) :=
  ((S0_SG0_qs.map (mulListM S0_gG0_M)).map (scaleM (50))) ++
  ((S0_SG1_qs.map (mulListM S0_gG1_M)).map (scaleM (90090000))) ++
  ((S0_SG2_qs.map (mulListM S0_gG2_M)).map (scaleM (90090000))) ++
  ((S0_SG3_qs.map (mulListM S0_gG3_M)).map (scaleM (90090000))) ++
  ((S0_SG4_qs.map (mulListM S0_gG4_M)).map (scaleM (9009000000))) ++
  ((S0_SG5_qs.map (mulListM S0_gG5_M)).map (scaleM (9009000000))) ++
  ((S0_SG6_qs.map (mulListM S0_gG6_M)).map (scaleM (9009000000))) ++
  ((S0_SG7_qs.map (mulListM S0_gG7_M)).map (scaleM (9009000000)))

private theorem S0_idG_ok :
    (S0_lhsG_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S0_rhsG_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S0_lhsG_qs.length ≤ 1024 ∧ S0_rhsG_qs.length ≤ 1024 ∧
    eqS (toSTreeM S0_lhsG_qs) (toSTreeM S0_rhsG_qs) = true := by decide +kernel

private lemma S0_idG_nonneg {u v t : ℝ}
    (hu_lo : (-(99 : ℝ) / 100) ≤ u) (hu_lt : u ≤ 1)
    (hv_lo : (-(99 : ℝ) / 100) ≤ v) (hv_lt : v ≤ 1)
    (ht_lo : (-(99 : ℝ) / 100) ≤ t) (ht_lt : t ≤ 1)
    (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ (S0_HC u - 2 * (S0_R_fn 1 u u + S0_R_fn u 1 u + S0_R_fn u u 1) - 2 * S0_Cb u) / 3 +
      (S0_HC v - 2 * (S0_R_fn 1 v v + S0_R_fn v 1 v + S0_R_fn v v 1) - 2 * S0_Cb v) / 3 +
      (S0_HC t - 2 * (S0_R_fn 1 t t + S0_R_fn t 1 t + S0_R_fn t t 1) - 2 * S0_Cb t) / 3 - S0_cg -
      2 * (S0_R_fn u v t + S0_R_fn u t v + S0_R_fn v t u) := by
  have hok := S0_idG_ok
  have heq := evalMM_of_eqS hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2 u v t
  have hlhs : evalMM u v t S0_lhsG_qs =
      (S0_Ctot : ℝ) * ((S0_HC u - 2 * (S0_R_fn 1 u u + S0_R_fn u 1 u + S0_R_fn u u 1) - 2 * S0_Cb u) / 3 +
        (S0_HC v - 2 * (S0_R_fn 1 v v + S0_R_fn v 1 v + S0_R_fn v v 1) - 2 * S0_Cb v) / 3 +
        (S0_HC t - 2 * (S0_R_fn 1 t t + S0_R_fn t 1 t + S0_R_fn t t 1) - 2 * S0_Cb t) / 3 - S0_cg -
        2 * (S0_R_fn u v t + S0_R_fn u t v + S0_R_fn v t u)) := by
    have hcu : (6150144000000 : ℝ) * evalM u v t (poly1DToM S0_HC_cs) = (S0_Ctot : ℝ) * (S0_HC u / 3) := by
      rw [← S0_HC_evalM u v t]
      have hsc : 3 * (6150144000000 : ℝ) * (S0_HC_den : ℝ) = (S0_Ctot : ℝ) := by unfold S0_HC_den S0_Ctot; norm_num
      rw [← hsc]; ring
    have hcv : (6150144000000 : ℝ) * evalM u v t (swapUVM (poly1DToM S0_HC_cs)) = (S0_Ctot : ℝ) * (S0_HC v / 3) := by
      rw [evalM_swapUVM, ← S0_HC_evalM v u t]
      have hsc : 3 * (6150144000000 : ℝ) * (S0_HC_den : ℝ) = (S0_Ctot : ℝ) := by unfold S0_HC_den S0_Ctot; norm_num
      rw [← hsc]; ring
    have hct : (6150144000000 : ℝ) * evalM u v t (swapVTM (swapUVM (poly1DToM S0_HC_cs))) = (S0_Ctot : ℝ) * (S0_HC t / 3) := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S0_HC_evalM t u v]
      have hsc : 3 * (6150144000000 : ℝ) * (S0_HC_den : ℝ) = (S0_Ctot : ℝ) := by unfold S0_HC_den S0_Ctot; norm_num
      rw [← hsc]; ring
    have hmu : ((-(1537536000000 : ℤ) : ℝ)) * evalM u v t (poly1DToM S0_Cb_cs) = -(S0_Ctot : ℝ) * (2 * S0_Cb u / 3) := by
      rw [← S0_Cb_evalM u v t]
      have hsc : 3 * (768768000000 : ℝ) * (S0_Cb_den : ℝ) = (S0_Ctot : ℝ) := by unfold S0_Cb_den S0_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hmv : ((-(1537536000000 : ℤ) : ℝ)) * evalM u v t (swapUVM (poly1DToM S0_Cb_cs)) = -(S0_Ctot : ℝ) * (2 * S0_Cb v / 3) := by
      rw [evalM_swapUVM, ← S0_Cb_evalM v u t]
      have hsc : 3 * (768768000000 : ℝ) * (S0_Cb_den : ℝ) = (S0_Ctot : ℝ) := by unfold S0_Cb_den S0_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hmt : ((-(1537536000000 : ℤ) : ℝ)) * evalM u v t (swapVTM (swapUVM (poly1DToM S0_Cb_cs))) = -(S0_Ctot : ℝ) * (2 * S0_Cb t / 3) := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S0_Cb_evalM t u v]
      have hsc : 3 * (768768000000 : ℝ) * (S0_Cb_den : ℝ) = (S0_Ctot : ℝ) := by unfold S0_Cb_den S0_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hcg'_raw : evalM u v t [⟨0, 0, 0, -(178287663924235137490218000000)⟩] = ((-(178287663924235137490218000000 : ℤ) : ℝ)) := by
      simp only [evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
    have hcg' : evalM u v t [⟨0, 0, 0, -(178287663924235137490218000000)⟩] = -(S0_Ctot : ℝ) * S0_cg := by
      rw [hcg'_raw]; unfold S0_Ctot S0_cg; norm_num
    dsimp [S0_lhsG_qs]
    simp only [evalMM_append, evalMM_cons, evalMM_nil, add_zero, evalM_scaleM, evalMM_map_scaleM,
      evalMM_map_swapUVM, evalMM_map_swapVTM, evalMM_map_rotLeftM,
      S0_gR_base_eq, S0_R_base_eq]
    rw [hcg']
    push_cast at hmu hmv hmt ⊢
    rw [hcu, hcv, hct, hmu, hmv, hmt, S0_Ctot_eq]
    ring
  have hrhs : 0 ≤ evalMM u v t S0_rhsG_qs := by
    have ht0 : 0 ≤ ((50 : ℤ) : ℝ) * (evalM u v t S0_gG0_M * evalMM u v t S0_SG0_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gG0_nonneg) (S0_SG0_nonneg u v t))
    have ht1 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gG1_M * evalMM u v t S0_SG1_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gG1_nonneg hu_lo) (S0_SG1_nonneg u v t))
    have ht2 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gG2_M * evalMM u v t S0_SG2_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gG2_nonneg hv_lo) (S0_SG2_nonneg u v t))
    have ht3 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gG3_M * evalMM u v t S0_SG3_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gG3_nonneg ht_lo) (S0_SG3_nonneg u v t))
    have ht4 : 0 ≤ ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gG4_M * evalMM u v t S0_SG4_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gG4_nonneg hu_lt) (S0_SG4_nonneg u v t))
    have ht5 : 0 ≤ ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gG5_M * evalMM u v t S0_SG5_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gG5_nonneg hv_lt) (S0_SG5_nonneg u v t))
    have ht6 : 0 ≤ ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gG6_M * evalMM u v t S0_SG6_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gG6_nonneg ht_lt) (S0_SG6_nonneg u v t))
    have ht7 : 0 ≤ ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gG7_M * evalMM u v t S0_SG7_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S0_gG7_nonneg hdet) (S0_SG7_nonneg u v t))
    have hval : evalMM u v t S0_rhsG_qs = ((50 : ℤ) : ℝ) * (evalM u v t S0_gG0_M * evalMM u v t S0_SG0_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gG1_M * evalMM u v t S0_SG1_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gG2_M * evalMM u v t S0_SG2_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S0_gG3_M * evalMM u v t S0_SG3_qs) + ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gG4_M * evalMM u v t S0_SG4_qs) + ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gG5_M * evalMM u v t S0_SG5_qs) + ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gG6_M * evalMM u v t S0_SG6_qs) + ((9009000000 : ℤ) : ℝ) * (evalM u v t S0_gG7_M * evalMM u v t S0_SG7_qs) := by
      dsimp [S0_rhsG_qs]
      simp only [evalMM_append, evalMM_map_scaleM, evalMM_map_mulList]
    rw [hval]
    linarith only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  rw [← heq, hlhs] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs S0_Ctot_pos


private theorem S0_tri_distinct :
    (∀ y ∈ TA_set, y.1 = 0 ∧ y.2.1 = 1 ∧ y.1 ≠ y.2.1 ∧ y.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2) ∧
    (∀ y ∈ TB_set, y.1 ≠ y.2.1 ∧ y.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2) ∧
    (∀ y ∈ TG_set, y.1 ≠ y.2.1 ∧ y.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2) := by decide +kernel

lemma S0_slab_holds (X : Points 7) (hcfg : Configuration X) (hM601 : M601)
    (p q : Fin 7) (hpq : p < q)
    (hlo : (-(99 : ℝ) / 100) ≤ ⟪X p, X q⟫) (hhi : ⟪X p, X q⟫ ≤ (-(98 : ℝ) / 100))
    (hmin : ∀ i j : Fin 7, i < j → ⟪X p, X q⟫ ≤ ⟪X i, X j⟫) :
    (41 : ℝ) / 4 < Energy (dot rieszTwo) X := by
  have hb := slab_points_bounds X hcfg p q hpq (-(99 : ℝ) / 100) (-(98 : ℝ) / 100)
    (by norm_num) hlo hhi hmin
  rcases hb with ⟨hUnit, hsym, hdiag, h01, hpair, hdet⟩
  set σ := pairPerm p q
  set Y : Points 7 := X ∘ σ
  set u : Fin 7 → Fin 7 → ℝ := fun i j => ⟪Y i, Y j⟫
  have hid := m604_sum_id S0_HA S0_HB S0_HC S0_Ba S0_Cb S0_P_fn S0_R_fn
    S0_P_sym S0_R_sym u hsym hdiag S0_ca S0_cb S0_cg S0_e S0_hconst
  have htd := S0_tri_distinct
  have hdA : 0 ≤ ∑ y ∈ TA_set,
      ((S0_HA (u y.1 y.2.1) - 2 * (S0_P_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) +
        S0_P_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) + S0_P_fn (u y.1 y.2.1) (u y.1 y.2.1) 1)) / 5 +
        S0_Ba (u y.1 y.2.2) + S0_Ba (u y.2.1 y.2.2) - S0_ca -
        2 * (S0_P_fn (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) +
          S0_P_fn (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          S0_R_fn (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    refine Finset.sum_nonneg fun y hy => ?_
    rcases htd.1 y hy with ⟨h0, h1, h12, h13, h23⟩
    have huv01 : (-(99 : ℝ) / 100) ≤ u y.1 y.2.1 ∧ u y.1 y.2.1 ≤ (-(98 : ℝ) / 100) := by
      simpa [h0, h1] using h01
    have hp13 := hpair y.1 y.2.2 h13
    have hp23 := hpair y.2.1 y.2.2 h23
    exact S0_idA_nonneg huv01.1 huv01.2 hp13.1 hp13.2.le hp23.1 hp23.2.le (hdet y.1 y.2.1 y.2.2 h12 h13 h23)
  have hdB : 0 ≤ ∑ y ∈ TB_set,
      ((S0_HB (u y.1 y.2.1) - (S0_P_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) +
          S0_P_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) + S0_P_fn (u y.1 y.2.1) (u y.1 y.2.1) 1) -
          (S0_R_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) + S0_R_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) +
            S0_R_fn (u y.1 y.2.1) (u y.1 y.2.1) 1) - S0_Ba (u y.1 y.2.1)) / 4 +
        (S0_HB (u y.1 y.2.2) - (S0_P_fn 1 (u y.1 y.2.2) (u y.1 y.2.2) +
          S0_P_fn (u y.1 y.2.2) 1 (u y.1 y.2.2) + S0_P_fn (u y.1 y.2.2) (u y.1 y.2.2) 1) -
          (S0_R_fn 1 (u y.1 y.2.2) (u y.1 y.2.2) + S0_R_fn (u y.1 y.2.2) 1 (u y.1 y.2.2) +
            S0_R_fn (u y.1 y.2.2) (u y.1 y.2.2) 1) - S0_Ba (u y.1 y.2.2)) / 4 +
        S0_Cb (u y.2.1 y.2.2) - S0_cb -
        2 * (S0_P_fn (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) +
          S0_R_fn (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          S0_R_fn (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    refine Finset.sum_nonneg fun y hy => ?_
    rcases htd.2.1 y hy with ⟨h12, h13, h23⟩
    have hp12 := hpair y.1 y.2.1 h12
    have hp13 := hpair y.1 y.2.2 h13
    have hp23 := hpair y.2.1 y.2.2 h23
    exact S0_idB_nonneg hp12.1 hp12.2.le hp13.1 hp13.2.le hp23.1 hp23.2.le (hdet y.1 y.2.1 y.2.2 h12 h13 h23)
  have hdG : 0 ≤ ∑ y ∈ TG_set,
      ((S0_HC (u y.1 y.2.1) - 2 * (S0_R_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) +
          S0_R_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) + S0_R_fn (u y.1 y.2.1) (u y.1 y.2.1) 1) - 2 * S0_Cb (u y.1 y.2.1)) / 3 +
        (S0_HC (u y.1 y.2.2) - 2 * (S0_R_fn 1 (u y.1 y.2.2) (u y.1 y.2.2) +
          S0_R_fn (u y.1 y.2.2) 1 (u y.1 y.2.2) + S0_R_fn (u y.1 y.2.2) (u y.1 y.2.2) 1) - 2 * S0_Cb (u y.1 y.2.2)) / 3 +
        (S0_HC (u y.2.1 y.2.2) - 2 * (S0_R_fn 1 (u y.2.1 y.2.2) (u y.2.1 y.2.2) +
          S0_R_fn (u y.2.1 y.2.2) 1 (u y.2.1 y.2.2) + S0_R_fn (u y.2.1 y.2.2) (u y.2.1 y.2.2) 1) - 2 * S0_Cb (u y.2.1 y.2.2)) / 3 -
        S0_cg -
        2 * (S0_R_fn (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) +
          S0_R_fn (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          S0_R_fn (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    refine Finset.sum_nonneg fun y hy => ?_
    rcases htd.2.2 y hy with ⟨h12, h13, h23⟩
    have hp12 := hpair y.1 y.2.1 h12
    have hp13 := hpair y.1 y.2.2 h13
    have hp23 := hpair y.2.1 y.2.2 h23
    exact S0_idG_nonneg hp12.1 hp12.2.le hp13.1 hp13.2.le hp23.1 hp23.2.le (hdet y.1 y.2.1 y.2.2 h12 h13 h23)
  have hSP : 0 ≤ ∑ c ∈ ({0, 1} : Finset (Fin 7)), ∑ j : Fin 7, ∑ l : Fin 7, S0_P_fn (u c j) (u c l) (u j l) :=
    Finset.sum_nonneg fun c _ => S0_P_center_nonneg hM601 hUnit c
  have hSR : 0 ≤ ∑ c ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), ∑ j : Fin 7, ∑ l : Fin 7, S0_R_fn (u c j) (u c l) (u j l) :=
    Finset.sum_nonneg fun c _ => S0_R_center_nonneg hM601 hUnit c
  have hsum : S0_e ≤ S0_HA (u 0 1) + (∑ pq ∈ B_pairs, S0_HB (u pq.1 pq.2)) + (∑ pq ∈ G_pairs, S0_HC (u pq.1 pq.2)) := by
    linarith only [hid, hdA, hdB, hdG, hSP, hSR]
  have hegt : (41 : ℝ) / 4 < S0_e := by unfold S0_e; norm_num
  exact slab_conclude X p q (-(99 : ℝ) / 100) (-(98 : ℝ) / 100) S0_e hegt
    S0_HA S0_HB S0_HC S0_HA_le S0_HB_le S0_HC_le h01 hpair hsum

end Sphere.Work.M604
