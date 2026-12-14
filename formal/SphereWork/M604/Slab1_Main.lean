import SphereWork.M604.Slab1_Min
import SphereWork.M604.Slab1_SA0_Data
import SphereWork.M604.Slab1_SA0_R0
import SphereWork.M604.Slab1_SA0_R1
import SphereWork.M604.Slab1_SA0_R2
import SphereWork.M604.Slab1_SA0_R3
import SphereWork.M604.Slab1_SA0_R4
import SphereWork.M604.Slab1_SA0_R5
import SphereWork.M604.Slab1_SA0_R6
import SphereWork.M604.Slab1_SA0_R7
import SphereWork.M604.Slab1_SA0
import SphereWork.M604.Slab1_SA1
import SphereWork.M604.Slab1_SA2
import SphereWork.M604.Slab1_SA3
import SphereWork.M604.Slab1_SA4
import SphereWork.M604.Slab1_SB0_Data
import SphereWork.M604.Slab1_SB0_R0
import SphereWork.M604.Slab1_SB0_R1
import SphereWork.M604.Slab1_SB0_R2
import SphereWork.M604.Slab1_SB0_R3
import SphereWork.M604.Slab1_SB0_R4
import SphereWork.M604.Slab1_SB0_R5
import SphereWork.M604.Slab1_SB0_R6
import SphereWork.M604.Slab1_SB0_R7
import SphereWork.M604.Slab1_SB0
import SphereWork.M604.Slab1_SB1
import SphereWork.M604.Slab1_SB2
import SphereWork.M604.Slab1_SB3
import SphereWork.M604.Slab1_SB4
import SphereWork.M604.Slab1_SG0_Data
import SphereWork.M604.Slab1_SG0_R0
import SphereWork.M604.Slab1_SG0_R1
import SphereWork.M604.Slab1_SG0_R2
import SphereWork.M604.Slab1_SG0_R3
import SphereWork.M604.Slab1_SG0_R4
import SphereWork.M604.Slab1_SG0_R5
import SphereWork.M604.Slab1_SG0_R6
import SphereWork.M604.Slab1_SG0_R7
import SphereWork.M604.Slab1_SG0
import SphereWork.M604.Slab1_SG1
import SphereWork.M604.Slab1_SG2
import SphereWork.M604.Slab1_SG3
import SphereWork.M604.Slab1_SG4

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

private def S1_gP_base_0 : List Mon4 := [⟨0, 0, 0, 15893633009007155414512500⟩, ⟨1, 0, 0, 16405990961090468712975000⟩, ⟨2, 0, 0, -157267302576446686236112500⟩, ⟨3, 0, 0, 345896824720895413765800000⟩, ⟨4, 0, 0, 218387617076784374193975000⟩, ⟨5, 0, 0, 657521905220014951566450000⟩, ⟨6, 0, 0, 896462231120275089570300000⟩, ⟨7, 0, 0, 653762913783541079317800000⟩, ⟨8, 0, 0, -239214661692852080873137500⟩, ⟨9, 0, 0, -643293011864919673482225000⟩, ⟨10, 0, 0, -186505410137980092496837500⟩]
private def S1_gP_base_qs : List (List Mon4) := [S1_gP_base_0]
private def S1_gR_base_0 : List Mon4 := [⟨0, 0, 0, 21247872468205972151062500⟩, ⟨1, 0, 0, 5727862966620603033225000⟩, ⟨2, 0, 0, -181187416917646765926300000⟩, ⟨3, 0, 0, 178598619024972462566250000⟩, ⟨4, 0, 0, 337407951614270370533700000⟩, ⟨5, 0, 0, 12620462149465657386900000⟩, ⟨6, 0, 0, -166485420575768575356075000⟩, ⟨7, 0, 0, 91179743822444811083550000⟩, ⟨8, 0, 0, 192243422311598097827887500⟩, ⟨9, 0, 0, 74376314512411652415675000⟩, ⟨10, 0, 0, 8112580269290236214475000⟩]
private def S1_gR_base_qs : List (List Mon4) := [S1_gR_base_0]

private theorem S1_gP_ok :
    (((S1_P_base_qs.map eval1XXM ++ S1_P_base_qs.map evalX1XM ++ S1_P_base_qs.map evalXX1M).all
        fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      (S1_gP_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide ((S1_P_base_qs.map eval1XXM ++ S1_P_base_qs.map evalX1XM ++ S1_P_base_qs.map evalXX1M).length ≤ 1024) &&
      decide (S1_gP_base_qs.length ≤ 1024) &&
      eqS (toSTreeM (S1_P_base_qs.map eval1XXM ++ S1_P_base_qs.map evalX1XM ++ S1_P_base_qs.map evalXX1M))
          (toSTreeM S1_gP_base_qs)) = true := by decide +kernel

private theorem S1_gR_ok :
    (((S1_R_base_qs.map eval1XXM ++ S1_R_base_qs.map evalX1XM ++ S1_R_base_qs.map evalXX1M).all
        fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      (S1_gR_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide ((S1_R_base_qs.map eval1XXM ++ S1_R_base_qs.map evalX1XM ++ S1_R_base_qs.map evalXX1M).length ≤ 1024) &&
      decide (S1_gR_base_qs.length ≤ 1024) &&
      eqS (toSTreeM (S1_R_base_qs.map eval1XXM ++ S1_R_base_qs.map evalX1XM ++ S1_R_base_qs.map evalXX1M))
          (toSTreeM S1_gR_base_qs)) = true := by decide +kernel

private lemma S1_gP_base_eq (u v t : ℝ) :
    evalMM u v t S1_gP_base_qs =
      (S1_Cbase : ℝ) * (S1_P_fn 1 u u + S1_P_fn u 1 u + S1_P_fn u u 1) := by
  have h := S1_gP_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have heq := evalMM_of_eqS h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 u v t
  rw [← heq]
  simp only [evalMM_append, evalMM_map_eval1XXM, evalMM_map_evalX1XM, evalMM_map_evalXX1M, S1_P_base_eq]
  ring

private lemma S1_gR_base_eq (u v t : ℝ) :
    evalMM u v t S1_gR_base_qs =
      (S1_Cbase : ℝ) * (S1_R_fn 1 u u + S1_R_fn u 1 u + S1_R_fn u u 1) := by
  have h := S1_gR_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have heq := evalMM_of_eqS h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 u v t
  rw [← heq]
  simp only [evalMM_append, evalMM_map_eval1XXM, evalMM_map_evalX1XM, evalMM_map_evalXX1M, S1_R_base_eq]
  ring

private def S1_gA0_M : List Mon4 := [⟨0, 0, 0, 1⟩]

private lemma S1_gA0_nonneg {u v t : ℝ} :
    0 ≤ evalM u v t S1_gA0_M := by
  have heq : evalM u v t S1_gA0_M = 1 := by
    simp only [evalM, S1_gA0_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]; norm_num

private def S1_gA1_M : List Mon4 := [⟨0, 0, 0, 49⟩, ⟨1, 0, 0, 50⟩]

private lemma S1_gA1_nonneg {u v t : ℝ} (hu_lo : (-(98 : ℝ) / 100) ≤ u) :
    0 ≤ evalM u v t S1_gA1_M := by
  have heq : evalM u v t S1_gA1_M = (50 : ℝ) * u + (49 : ℝ) := by
    simp only [evalM, S1_gA1_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lo]

private def S1_gA2_M : List Mon4 := [⟨0, 0, 0, -24⟩, ⟨1, 0, 0, -25⟩]

private lemma S1_gA2_nonneg {u v t : ℝ} (hu_hi : u ≤ (-(96 : ℝ) / 100)) :
    0 ≤ evalM u v t S1_gA2_M := by
  have heq : evalM u v t S1_gA2_M = -(25 : ℝ) * u + (-(24 : ℝ)) := by
    simp only [evalM, S1_gA2_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_hi]

private def S1_gA3_M : List Mon4 := [⟨0, 0, 0, 49⟩, ⟨0, 1, 0, 50⟩]

private lemma S1_gA3_nonneg {u v t : ℝ} (hv_lo : (-(98 : ℝ) / 100) ≤ v) :
    0 ≤ evalM u v t S1_gA3_M := by
  have heq : evalM u v t S1_gA3_M = (50 : ℝ) * v + (49 : ℝ) := by
    simp only [evalM, S1_gA3_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lo]

private def S1_gA4_M : List Mon4 := [⟨0, 0, 0, 49⟩, ⟨0, 0, 1, 50⟩]

private lemma S1_gA4_nonneg {u v t : ℝ} (ht_lo : (-(98 : ℝ) / 100) ≤ t) :
    0 ≤ evalM u v t S1_gA4_M := by
  have heq : evalM u v t S1_gA4_M = (50 : ℝ) * t + (49 : ℝ) := by
    simp only [evalM, S1_gA4_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lo]

private def S1_gA5_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩]

private lemma S1_gA5_nonneg {u v t : ℝ} (hv_lt : v ≤ 1) :
    0 ≤ evalM u v t S1_gA5_M := by
  have heq : evalM u v t S1_gA5_M = 1 - v := by
    simp only [evalM, S1_gA5_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lt]

private def S1_gA6_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩]

private lemma S1_gA6_nonneg {u v t : ℝ} (ht_lt : t ≤ 1) :
    0 ≤ evalM u v t S1_gA6_M := by
  have heq : evalM u v t S1_gA6_M = 1 - t := by
    simp only [evalM, S1_gA6_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lt]

private def S1_gA7_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 2, -1⟩, ⟨0, 2, 0, -1⟩, ⟨1, 1, 1, 2⟩, ⟨2, 0, 0, -1⟩]

private lemma S1_gA7_nonneg {u v t : ℝ} (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ evalM u v t S1_gA7_M := by
  have heq : evalM u v t S1_gA7_M = 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t := by
    simp only [evalM, S1_gA7_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hdet]

private def S1_gA8_M : List Mon4 := [⟨0, 0, 0, -1176⟩, ⟨1, 0, 0, -2425⟩, ⟨2, 0, 0, -1250⟩]

private lemma S1_gA8_nonneg {u v t : ℝ} (hu_lo : (-(98 : ℝ) / 100) ≤ u) (hu_hi : u ≤ (-(96 : ℝ) / 100)) :
    0 ≤ evalM u v t S1_gA8_M := by
  have heq : evalM u v t S1_gA8_M = (1250 : ℝ) * ((u - (-(98 : ℝ) / 100)) * (-(96 : ℝ) / 100 - u)) := by
    simp only [evalM, S1_gA8_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]
  exact mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hu_lo) (sub_nonneg.mpr hu_hi))

private def S1_gB0_M : List Mon4 := [⟨0, 0, 0, 1⟩]

private lemma S1_gB0_nonneg {u v t : ℝ} :
    0 ≤ evalM u v t S1_gB0_M := by
  have heq : evalM u v t S1_gB0_M = 1 := by
    simp only [evalM, S1_gB0_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]; norm_num

private def S1_gB1_M : List Mon4 := [⟨0, 0, 0, 49⟩, ⟨1, 0, 0, 50⟩]

private lemma S1_gB1_nonneg {u v t : ℝ} (hu_lo : (-(98 : ℝ) / 100) ≤ u) :
    0 ≤ evalM u v t S1_gB1_M := by
  have heq : evalM u v t S1_gB1_M = (50 : ℝ) * u + (49 : ℝ) := by
    simp only [evalM, S1_gB1_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lo]

private def S1_gB2_M : List Mon4 := [⟨0, 0, 0, 49⟩, ⟨0, 1, 0, 50⟩]

private lemma S1_gB2_nonneg {u v t : ℝ} (hv_lo : (-(98 : ℝ) / 100) ≤ v) :
    0 ≤ evalM u v t S1_gB2_M := by
  have heq : evalM u v t S1_gB2_M = (50 : ℝ) * v + (49 : ℝ) := by
    simp only [evalM, S1_gB2_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lo]

private def S1_gB3_M : List Mon4 := [⟨0, 0, 0, 49⟩, ⟨0, 0, 1, 50⟩]

private lemma S1_gB3_nonneg {u v t : ℝ} (ht_lo : (-(98 : ℝ) / 100) ≤ t) :
    0 ≤ evalM u v t S1_gB3_M := by
  have heq : evalM u v t S1_gB3_M = (50 : ℝ) * t + (49 : ℝ) := by
    simp only [evalM, S1_gB3_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lo]

private def S1_gB4_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩]

private lemma S1_gB4_nonneg {u v t : ℝ} (hu_lt : u ≤ 1) :
    0 ≤ evalM u v t S1_gB4_M := by
  have heq : evalM u v t S1_gB4_M = 1 - u := by
    simp only [evalM, S1_gB4_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lt]

private def S1_gB5_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩]

private lemma S1_gB5_nonneg {u v t : ℝ} (hv_lt : v ≤ 1) :
    0 ≤ evalM u v t S1_gB5_M := by
  have heq : evalM u v t S1_gB5_M = 1 - v := by
    simp only [evalM, S1_gB5_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lt]

private def S1_gB6_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩]

private lemma S1_gB6_nonneg {u v t : ℝ} (ht_lt : t ≤ 1) :
    0 ≤ evalM u v t S1_gB6_M := by
  have heq : evalM u v t S1_gB6_M = 1 - t := by
    simp only [evalM, S1_gB6_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lt]

private def S1_gB7_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 2, -1⟩, ⟨0, 2, 0, -1⟩, ⟨1, 1, 1, 2⟩, ⟨2, 0, 0, -1⟩]

private lemma S1_gB7_nonneg {u v t : ℝ} (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ evalM u v t S1_gB7_M := by
  have heq : evalM u v t S1_gB7_M = 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t := by
    simp only [evalM, S1_gB7_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hdet]

private def S1_gG0_M : List Mon4 := [⟨0, 0, 0, 1⟩]

private lemma S1_gG0_nonneg {u v t : ℝ} :
    0 ≤ evalM u v t S1_gG0_M := by
  have heq : evalM u v t S1_gG0_M = 1 := by
    simp only [evalM, S1_gG0_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]; norm_num

private def S1_gG1_M : List Mon4 := [⟨0, 0, 0, 49⟩, ⟨1, 0, 0, 50⟩]

private lemma S1_gG1_nonneg {u v t : ℝ} (hu_lo : (-(98 : ℝ) / 100) ≤ u) :
    0 ≤ evalM u v t S1_gG1_M := by
  have heq : evalM u v t S1_gG1_M = (50 : ℝ) * u + (49 : ℝ) := by
    simp only [evalM, S1_gG1_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lo]

private def S1_gG2_M : List Mon4 := [⟨0, 0, 0, 49⟩, ⟨0, 1, 0, 50⟩]

private lemma S1_gG2_nonneg {u v t : ℝ} (hv_lo : (-(98 : ℝ) / 100) ≤ v) :
    0 ≤ evalM u v t S1_gG2_M := by
  have heq : evalM u v t S1_gG2_M = (50 : ℝ) * v + (49 : ℝ) := by
    simp only [evalM, S1_gG2_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lo]

private def S1_gG3_M : List Mon4 := [⟨0, 0, 0, 49⟩, ⟨0, 0, 1, 50⟩]

private lemma S1_gG3_nonneg {u v t : ℝ} (ht_lo : (-(98 : ℝ) / 100) ≤ t) :
    0 ≤ evalM u v t S1_gG3_M := by
  have heq : evalM u v t S1_gG3_M = (50 : ℝ) * t + (49 : ℝ) := by
    simp only [evalM, S1_gG3_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lo]

private def S1_gG4_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩]

private lemma S1_gG4_nonneg {u v t : ℝ} (hu_lt : u ≤ 1) :
    0 ≤ evalM u v t S1_gG4_M := by
  have heq : evalM u v t S1_gG4_M = 1 - u := by
    simp only [evalM, S1_gG4_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lt]

private def S1_gG5_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩]

private lemma S1_gG5_nonneg {u v t : ℝ} (hv_lt : v ≤ 1) :
    0 ≤ evalM u v t S1_gG5_M := by
  have heq : evalM u v t S1_gG5_M = 1 - v := by
    simp only [evalM, S1_gG5_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lt]

private def S1_gG6_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩]

private lemma S1_gG6_nonneg {u v t : ℝ} (ht_lt : t ≤ 1) :
    0 ≤ evalM u v t S1_gG6_M := by
  have heq : evalM u v t S1_gG6_M = 1 - t := by
    simp only [evalM, S1_gG6_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lt]

private def S1_gG7_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 2, -1⟩, ⟨0, 2, 0, -1⟩, ⟨1, 1, 1, 2⟩, ⟨2, 0, 0, -1⟩]

private lemma S1_gG7_nonneg {u v t : ℝ} (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ evalM u v t S1_gG7_M := by
  have heq : evalM u v t S1_gG7_M = 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t := by
    simp only [evalM, S1_gG7_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hdet]

private noncomputable def S1_ca : ℝ := (8981047109624391 : ℝ) / (72057594037927936 : ℝ)
private noncomputable def S1_cb : ℝ := (5562595980953477 : ℝ) / (72057594037927936 : ℝ)
private noncomputable def S1_cg : ℝ := (10130477929953262315 : ℝ) / (9223372036854775808 : ℝ)
private noncomputable def S1_e : ℝ := (2885146658781895 : ℝ) / (281474976710656 : ℝ)

private theorem S1_sum111_ok :
    (S1_P_base_qs.map sumCoeffM).sum = 526016909873136666484500000 ∧
    (S1_R_base_qs.map sumCoeffM).sum = 191280663881954840643450000 := by decide +kernel

private lemma S1_hconst :
    5 * S1_ca + 20 * S1_cb + 10 * S1_cg =
      S1_e + 2 * S1_P_fn 1 1 1 + 5 * S1_R_fn 1 1 1 := by
  have h111 := S1_sum111_ok
  have hP1 : (S1_Cbase : ℝ) * S1_P_fn 1 1 1 = (526016909873136666484500000 : ℝ) := by
    rw [← S1_P_base_eq 1 1 1, ← evalMM_sumCoeff]; exact_mod_cast h111.1
  have hR1 : (S1_Cbase : ℝ) * S1_R_fn 1 1 1 = (191280663881954840643450000 : ℝ) := by
    rw [← S1_R_base_eq 1 1 1, ← evalMM_sumCoeff]; exact_mod_cast h111.2
  have hCb : (S1_Cbase : ℝ) ≠ 0 := S1_Cbase_pos.ne'
  apply mul_left_cancel₀ hCb
  have hL : (S1_Cbase : ℝ) * (5 * S1_ca + 20 * S1_cb + 10 * S1_cg) =
      (S1_Cbase : ℝ) * S1_e + 2 * (526016909873136666484500000 : ℝ) + 5 * (191280663881954840643450000 : ℝ) := by
    unfold S1_Cbase S1_ca S1_cb S1_cg S1_e; norm_num
  rw [hL, mul_add, mul_add, mul_left_comm (S1_Cbase : ℝ) 2, hP1, mul_left_comm (S1_Cbase : ℝ) 5, hR1]


private def S1_lhsA_qs : List (List Mon4) :=
  [scaleM (922521600000) (poly1DToM S1_HA_cs)] ++
  (S1_gP_base_qs.map (scaleM (-24))) ++
  [scaleM (576576000000) (swapUVM (poly1DToM S1_Ba_cs))] ++
  [scaleM (576576000000) (swapVTM (swapUVM (poly1DToM S1_Ba_cs)))] ++
  [[⟨0, 0, 0, -(5178256218278792865216000000)⟩]] ++
  (S1_P_base_qs.map (scaleM (-120))) ++
  ((S1_P_base_qs.map swapVTM).map (scaleM (-120))) ++
  ((S1_R_base_qs.map rotLeftM).map (scaleM (-120)))

private def S1_rhsA_qs : List (List Mon4) :=
  ((S1_SA0_qs.map (mulListM S1_gA0_M)).map (scaleM (2))) ++
  ((S1_SA1_qs.map (mulListM S1_gA1_M)).map (scaleM (90090000))) ++
  ((S1_SA2_qs.map (mulListM S1_gA2_M)).map (scaleM (90090000))) ++
  ((S1_SA3_qs.map (mulListM S1_gA3_M)).map (scaleM (45045000))) ++
  ((S1_SA4_qs.map (mulListM S1_gA4_M)).map (scaleM (45045000))) ++
  ((S1_SA5_qs.map (mulListM S1_gA5_M)).map (scaleM (2252250000))) ++
  ((S1_SA6_qs.map (mulListM S1_gA6_M)).map (scaleM (2252250000))) ++
  ((S1_SA7_qs.map (mulListM S1_gA7_M)).map (scaleM (18018000000))) ++
  ((S1_SA8_qs.map (mulListM S1_gA8_M)).map (scaleM (1801800)))

private theorem S1_idA_ok :
    (S1_lhsA_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S1_rhsA_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S1_lhsA_qs.length ≤ 1024 ∧ S1_rhsA_qs.length ≤ 1024 ∧
    eqS (toSTreeM S1_lhsA_qs) (toSTreeM S1_rhsA_qs) = true := by decide +kernel

private lemma S1_idA_nonneg {u v t : ℝ}
    (hu_lo : (-(98 : ℝ) / 100) ≤ u) (hu_hi : u ≤ (-(96 : ℝ) / 100))
    (hv_lo : (-(98 : ℝ) / 100) ≤ v) (hv_lt : v ≤ 1)
    (ht_lo : (-(98 : ℝ) / 100) ≤ t) (ht_lt : t ≤ 1)
    (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ (S1_HA u - 2 * (S1_P_fn 1 u u + S1_P_fn u 1 u + S1_P_fn u u 1)) / 5 +
      S1_Ba v + S1_Ba t - S1_ca -
      2 * (S1_P_fn u v t + S1_P_fn u t v + S1_R_fn v t u) := by
  have hok := S1_idA_ok
  have heq := evalMM_of_eqS hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2 u v t
  have hlhs : evalMM u v t S1_lhsA_qs =
      (S1_Ctot : ℝ) * ((S1_HA u - 2 * (S1_P_fn 1 u u + S1_P_fn u 1 u + S1_P_fn u u 1)) / 5 +
        S1_Ba v + S1_Ba t - S1_ca -
        2 * (S1_P_fn u v t + S1_P_fn u t v + S1_R_fn v t u)) := by
    have hha : (922521600000 : ℝ) * evalM u v t (poly1DToM S1_HA_cs) = (S1_Ctot : ℝ) * (S1_HA u / 5) := by
      rw [← S1_HA_evalM u v t]
      have hsc : 5 * (922521600000 : ℝ) * (S1_HA_den : ℝ) = (S1_Ctot : ℝ) := by
        unfold S1_HA_den S1_Ctot; norm_num
      rw [← hsc]; ring
    have hbv : (576576000000 : ℝ) * evalM u v t (swapUVM (poly1DToM S1_Ba_cs)) = (S1_Ctot : ℝ) * S1_Ba v := by
      rw [evalM_swapUVM, ← S1_Ba_evalM v u t]
      have hsc : (576576000000 : ℝ) * (S1_Ba_den : ℝ) = (S1_Ctot : ℝ) := by unfold S1_Ba_den S1_Ctot; norm_num
      rw [← hsc]; ring
    have hbt : (576576000000 : ℝ) * evalM u v t (swapVTM (swapUVM (poly1DToM S1_Ba_cs))) = (S1_Ctot : ℝ) * S1_Ba t := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S1_Ba_evalM t u v]
      have hsc : (576576000000 : ℝ) * (S1_Ba_den : ℝ) = (S1_Ctot : ℝ) := by unfold S1_Ba_den S1_Ctot; norm_num
      rw [← hsc]; ring
    have hca'_raw : evalM u v t [⟨0, 0, 0, -(5178256218278792865216000000)⟩] = ((-(5178256218278792865216000000 : ℤ) : ℝ)) := by
      simp only [evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
    have hca' : evalM u v t [⟨0, 0, 0, -(5178256218278792865216000000)⟩] = -(S1_Ctot : ℝ) * S1_ca := by
      rw [hca'_raw]; unfold S1_Ctot S1_ca; norm_num
    dsimp [S1_lhsA_qs]
    simp only [evalMM_append, evalMM_cons, evalMM_nil, add_zero, evalM_scaleM, evalMM_map_scaleM,
      evalMM_map_swapVTM, evalMM_map_rotLeftM,
      S1_gP_base_eq, S1_P_base_eq, S1_R_base_eq]
    rw [hca']
    push_cast
    rw [hha, hbv, hbt, S1_Ctot_eq]
    ring
  have hrhs : 0 ≤ evalMM u v t S1_rhsA_qs := by
    have ht0 : 0 ≤ ((2 : ℤ) : ℝ) * (evalM u v t S1_gA0_M * evalMM u v t S1_SA0_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gA0_nonneg) (S1_SA0_nonneg u v t))
    have ht1 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S1_gA1_M * evalMM u v t S1_SA1_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gA1_nonneg hu_lo) (S1_SA1_nonneg u v t))
    have ht2 : 0 ≤ ((90090000 : ℤ) : ℝ) * (evalM u v t S1_gA2_M * evalMM u v t S1_SA2_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gA2_nonneg hu_hi) (S1_SA2_nonneg u v t))
    have ht3 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gA3_M * evalMM u v t S1_SA3_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gA3_nonneg hv_lo) (S1_SA3_nonneg u v t))
    have ht4 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gA4_M * evalMM u v t S1_SA4_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gA4_nonneg ht_lo) (S1_SA4_nonneg u v t))
    have ht5 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gA5_M * evalMM u v t S1_SA5_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gA5_nonneg hv_lt) (S1_SA5_nonneg u v t))
    have ht6 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gA6_M * evalMM u v t S1_SA6_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gA6_nonneg ht_lt) (S1_SA6_nonneg u v t))
    have ht7 : 0 ≤ ((18018000000 : ℤ) : ℝ) * (evalM u v t S1_gA7_M * evalMM u v t S1_SA7_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gA7_nonneg hdet) (S1_SA7_nonneg u v t))
    have ht8 : 0 ≤ ((1801800 : ℤ) : ℝ) * (evalM u v t S1_gA8_M * evalMM u v t S1_SA8_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gA8_nonneg hu_lo hu_hi) (S1_SA8_nonneg u v t))
    have hval : evalMM u v t S1_rhsA_qs = ((2 : ℤ) : ℝ) * (evalM u v t S1_gA0_M * evalMM u v t S1_SA0_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S1_gA1_M * evalMM u v t S1_SA1_qs) + ((90090000 : ℤ) : ℝ) * (evalM u v t S1_gA2_M * evalMM u v t S1_SA2_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gA3_M * evalMM u v t S1_SA3_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gA4_M * evalMM u v t S1_SA4_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gA5_M * evalMM u v t S1_SA5_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gA6_M * evalMM u v t S1_SA6_qs) + ((18018000000 : ℤ) : ℝ) * (evalM u v t S1_gA7_M * evalMM u v t S1_SA7_qs) + ((1801800 : ℤ) : ℝ) * (evalM u v t S1_gA8_M * evalMM u v t S1_SA8_qs) := by
      dsimp [S1_rhsA_qs]
      simp only [evalMM_append, evalMM_map_scaleM, evalMM_map_mulList]
    rw [hval]
    linarith only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]
  rw [← heq, hlhs] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs S1_Ctot_pos


private def S1_lhsB_qs : List (List Mon4) :=
  [scaleM (1153152000000) (poly1DToM S1_HB_cs), scaleM (1153152000000) (swapUVM (poly1DToM S1_HB_cs))] ++
  (S1_gP_base_qs.map (scaleM (-15))) ++
  ((S1_gP_base_qs.map swapUVM).map (scaleM (-15))) ++
  (S1_gR_base_qs.map (scaleM (-15))) ++
  ((S1_gR_base_qs.map swapUVM).map (scaleM (-15))) ++
  [scaleM (-(144144000000)) (poly1DToM S1_Ba_cs), scaleM (-(144144000000)) (swapUVM (poly1DToM S1_Ba_cs))] ++
  [scaleM (1153152000000) (swapVTM (swapUVM (poly1DToM S1_Cb_cs)))] ++
  [[⟨0, 0, 0, -(3207259340314231954752000000)⟩]] ++
  (S1_P_base_qs.map (scaleM (-120))) ++
  ((S1_R_base_qs.map swapVTM).map (scaleM (-120))) ++
  ((S1_R_base_qs.map rotLeftM).map (scaleM (-120)))

private def S1_rhsB_qs : List (List Mon4) :=
  ((S1_SB0_qs.map (mulListM S1_gB0_M)).map (scaleM (25))) ++
  ((S1_SB1_qs.map (mulListM S1_gB1_M)).map (scaleM (45045000))) ++
  ((S1_SB2_qs.map (mulListM S1_gB2_M)).map (scaleM (45045000))) ++
  ((S1_SB3_qs.map (mulListM S1_gB3_M)).map (scaleM (45045000))) ++
  ((S1_SB4_qs.map (mulListM S1_gB4_M)).map (scaleM (2252250000))) ++
  ((S1_SB5_qs.map (mulListM S1_gB5_M)).map (scaleM (2252250000))) ++
  ((S1_SB6_qs.map (mulListM S1_gB6_M)).map (scaleM (2252250000))) ++
  ((S1_SB7_qs.map (mulListM S1_gB7_M)).map (scaleM (2252250000)))

private theorem S1_idB_ok :
    (S1_lhsB_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S1_rhsB_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S1_lhsB_qs.length ≤ 1024 ∧ S1_rhsB_qs.length ≤ 1024 ∧
    eqS (toSTreeM S1_lhsB_qs) (toSTreeM S1_rhsB_qs) = true := by decide +kernel

private lemma S1_idB_nonneg {u v t : ℝ}
    (hu_lo : (-(98 : ℝ) / 100) ≤ u) (hu_lt : u ≤ 1)
    (hv_lo : (-(98 : ℝ) / 100) ≤ v) (hv_lt : v ≤ 1)
    (ht_lo : (-(98 : ℝ) / 100) ≤ t) (ht_lt : t ≤ 1)
    (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ (S1_HB u - (S1_P_fn 1 u u + S1_P_fn u 1 u + S1_P_fn u u 1) -
        (S1_R_fn 1 u u + S1_R_fn u 1 u + S1_R_fn u u 1) - S1_Ba u) / 4 +
      (S1_HB v - (S1_P_fn 1 v v + S1_P_fn v 1 v + S1_P_fn v v 1) -
        (S1_R_fn 1 v v + S1_R_fn v 1 v + S1_R_fn v v 1) - S1_Ba v) / 4 +
      S1_Cb t - S1_cb -
      2 * (S1_P_fn u v t + S1_R_fn u t v + S1_R_fn v t u) := by
  have hok := S1_idB_ok
  have heq := evalMM_of_eqS hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2 u v t
  have hlhs : evalMM u v t S1_lhsB_qs =
      (S1_Ctot : ℝ) * ((S1_HB u - (S1_P_fn 1 u u + S1_P_fn u 1 u + S1_P_fn u u 1) -
        (S1_R_fn 1 u u + S1_R_fn u 1 u + S1_R_fn u u 1) - S1_Ba u) / 4 +
        (S1_HB v - (S1_P_fn 1 v v + S1_P_fn v 1 v + S1_P_fn v v 1) -
        (S1_R_fn 1 v v + S1_R_fn v 1 v + S1_R_fn v v 1) - S1_Ba v) / 4 +
        S1_Cb t - S1_cb -
        2 * (S1_P_fn u v t + S1_R_fn u t v + S1_R_fn v t u)) := by
    have hbu : (1153152000000 : ℝ) * evalM u v t (poly1DToM S1_HB_cs) = (S1_Ctot : ℝ) * (S1_HB u / 4) := by
      rw [← S1_HB_evalM u v t]
      have hsc : 4 * (1153152000000 : ℝ) * (S1_HB_den : ℝ) = (S1_Ctot : ℝ) := by unfold S1_HB_den S1_Ctot; norm_num
      rw [← hsc]; ring
    have hbv : (1153152000000 : ℝ) * evalM u v t (swapUVM (poly1DToM S1_HB_cs)) = (S1_Ctot : ℝ) * (S1_HB v / 4) := by
      rw [evalM_swapUVM, ← S1_HB_evalM v u t]
      have hsc : 4 * (1153152000000 : ℝ) * (S1_HB_den : ℝ) = (S1_Ctot : ℝ) := by unfold S1_HB_den S1_Ctot; norm_num
      rw [← hsc]; ring
    have hlu : ((-(144144000000 : ℤ) : ℝ)) * evalM u v t (poly1DToM S1_Ba_cs) = -(S1_Ctot : ℝ) * (S1_Ba u / 4) := by
      rw [← S1_Ba_evalM u v t]
      have hsc : 4 * (144144000000 : ℝ) * (S1_Ba_den : ℝ) = (S1_Ctot : ℝ) := by unfold S1_Ba_den S1_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hlv : ((-(144144000000 : ℤ) : ℝ)) * evalM u v t (swapUVM (poly1DToM S1_Ba_cs)) = -(S1_Ctot : ℝ) * (S1_Ba v / 4) := by
      rw [evalM_swapUVM, ← S1_Ba_evalM v u t]
      have hsc : 4 * (144144000000 : ℝ) * (S1_Ba_den : ℝ) = (S1_Ctot : ℝ) := by unfold S1_Ba_den S1_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hmt : (1153152000000 : ℝ) * evalM u v t (swapVTM (swapUVM (poly1DToM S1_Cb_cs))) = (S1_Ctot : ℝ) * S1_Cb t := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S1_Cb_evalM t u v]
      have hsc : (1153152000000 : ℝ) * (S1_Cb_den : ℝ) = (S1_Ctot : ℝ) := by unfold S1_Cb_den S1_Ctot; norm_num
      rw [← hsc]; ring
    have hcb'_raw : evalM u v t [⟨0, 0, 0, -(3207259340314231954752000000)⟩] = ((-(3207259340314231954752000000 : ℤ) : ℝ)) := by
      simp only [evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
    have hcb' : evalM u v t [⟨0, 0, 0, -(3207259340314231954752000000)⟩] = -(S1_Ctot : ℝ) * S1_cb := by
      rw [hcb'_raw]; unfold S1_Ctot S1_cb; norm_num
    dsimp [S1_lhsB_qs]
    simp only [evalMM_append, evalMM_cons, evalMM_nil, add_zero, evalM_scaleM, evalMM_map_scaleM,
      evalMM_map_swapUVM, evalMM_map_swapVTM, evalMM_map_rotLeftM,
      S1_gP_base_eq, S1_gR_base_eq, S1_P_base_eq, S1_R_base_eq]
    rw [hcb']
    push_cast at hlu hlv ⊢
    rw [hbu, hbv, hlu, hlv, hmt, S1_Ctot_eq]
    ring
  have hrhs : 0 ≤ evalMM u v t S1_rhsB_qs := by
    have ht0 : 0 ≤ ((25 : ℤ) : ℝ) * (evalM u v t S1_gB0_M * evalMM u v t S1_SB0_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gB0_nonneg) (S1_SB0_nonneg u v t))
    have ht1 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gB1_M * evalMM u v t S1_SB1_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gB1_nonneg hu_lo) (S1_SB1_nonneg u v t))
    have ht2 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gB2_M * evalMM u v t S1_SB2_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gB2_nonneg hv_lo) (S1_SB2_nonneg u v t))
    have ht3 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gB3_M * evalMM u v t S1_SB3_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gB3_nonneg ht_lo) (S1_SB3_nonneg u v t))
    have ht4 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gB4_M * evalMM u v t S1_SB4_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gB4_nonneg hu_lt) (S1_SB4_nonneg u v t))
    have ht5 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gB5_M * evalMM u v t S1_SB5_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gB5_nonneg hv_lt) (S1_SB5_nonneg u v t))
    have ht6 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gB6_M * evalMM u v t S1_SB6_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gB6_nonneg ht_lt) (S1_SB6_nonneg u v t))
    have ht7 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gB7_M * evalMM u v t S1_SB7_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gB7_nonneg hdet) (S1_SB7_nonneg u v t))
    have hval : evalMM u v t S1_rhsB_qs = ((25 : ℤ) : ℝ) * (evalM u v t S1_gB0_M * evalMM u v t S1_SB0_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gB1_M * evalMM u v t S1_SB1_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gB2_M * evalMM u v t S1_SB2_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gB3_M * evalMM u v t S1_SB3_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gB4_M * evalMM u v t S1_SB4_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gB5_M * evalMM u v t S1_SB5_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gB6_M * evalMM u v t S1_SB6_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gB7_M * evalMM u v t S1_SB7_qs) := by
      dsimp [S1_rhsB_qs]
      simp only [evalMM_append, evalMM_map_scaleM, evalMM_map_mulList]
    rw [hval]
    linarith only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  rw [← heq, hlhs] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs S1_Ctot_pos


private def S1_lhsG_qs : List (List Mon4) :=
  [scaleM (768768000000) (poly1DToM S1_HC_cs),
   scaleM (768768000000) (swapUVM (poly1DToM S1_HC_cs)),
   scaleM (768768000000) (swapVTM (swapUVM (poly1DToM S1_HC_cs)))] ++
  (S1_gR_base_qs.map (scaleM (-40))) ++
  ((S1_gR_base_qs.map swapUVM).map (scaleM (-40))) ++
  (((S1_gR_base_qs.map swapUVM).map swapVTM).map (scaleM (-40))) ++
  [scaleM (-(768768000000)) (poly1DToM S1_Cb_cs),
   scaleM (-(768768000000)) (swapUVM (poly1DToM S1_Cb_cs)),
   scaleM (-(768768000000)) (swapVTM (swapUVM (poly1DToM S1_Cb_cs)))] ++
  [[⟨0, 0, 0, -(45632737835474470097917500000)⟩]] ++
  (S1_R_base_qs.map (scaleM (-120))) ++
  ((S1_R_base_qs.map swapVTM).map (scaleM (-120))) ++
  ((S1_R_base_qs.map rotLeftM).map (scaleM (-120)))

private def S1_rhsG_qs : List (List Mon4) :=
  ((S1_SG0_qs.map (mulListM S1_gG0_M)).map (scaleM (25))) ++
  ((S1_SG1_qs.map (mulListM S1_gG1_M)).map (scaleM (45045000))) ++
  ((S1_SG2_qs.map (mulListM S1_gG2_M)).map (scaleM (45045000))) ++
  ((S1_SG3_qs.map (mulListM S1_gG3_M)).map (scaleM (45045000))) ++
  ((S1_SG4_qs.map (mulListM S1_gG4_M)).map (scaleM (2252250000))) ++
  ((S1_SG5_qs.map (mulListM S1_gG5_M)).map (scaleM (2252250000))) ++
  ((S1_SG6_qs.map (mulListM S1_gG6_M)).map (scaleM (2252250000))) ++
  ((S1_SG7_qs.map (mulListM S1_gG7_M)).map (scaleM (2252250000)))

private theorem S1_idG_ok :
    (S1_lhsG_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S1_rhsG_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S1_lhsG_qs.length ≤ 1024 ∧ S1_rhsG_qs.length ≤ 1024 ∧
    eqS (toSTreeM S1_lhsG_qs) (toSTreeM S1_rhsG_qs) = true := by decide +kernel

private lemma S1_idG_nonneg {u v t : ℝ}
    (hu_lo : (-(98 : ℝ) / 100) ≤ u) (hu_lt : u ≤ 1)
    (hv_lo : (-(98 : ℝ) / 100) ≤ v) (hv_lt : v ≤ 1)
    (ht_lo : (-(98 : ℝ) / 100) ≤ t) (ht_lt : t ≤ 1)
    (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ (S1_HC u - 2 * (S1_R_fn 1 u u + S1_R_fn u 1 u + S1_R_fn u u 1) - 2 * S1_Cb u) / 3 +
      (S1_HC v - 2 * (S1_R_fn 1 v v + S1_R_fn v 1 v + S1_R_fn v v 1) - 2 * S1_Cb v) / 3 +
      (S1_HC t - 2 * (S1_R_fn 1 t t + S1_R_fn t 1 t + S1_R_fn t t 1) - 2 * S1_Cb t) / 3 - S1_cg -
      2 * (S1_R_fn u v t + S1_R_fn u t v + S1_R_fn v t u) := by
  have hok := S1_idG_ok
  have heq := evalMM_of_eqS hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2 u v t
  have hlhs : evalMM u v t S1_lhsG_qs =
      (S1_Ctot : ℝ) * ((S1_HC u - 2 * (S1_R_fn 1 u u + S1_R_fn u 1 u + S1_R_fn u u 1) - 2 * S1_Cb u) / 3 +
        (S1_HC v - 2 * (S1_R_fn 1 v v + S1_R_fn v 1 v + S1_R_fn v v 1) - 2 * S1_Cb v) / 3 +
        (S1_HC t - 2 * (S1_R_fn 1 t t + S1_R_fn t 1 t + S1_R_fn t t 1) - 2 * S1_Cb t) / 3 - S1_cg -
        2 * (S1_R_fn u v t + S1_R_fn u t v + S1_R_fn v t u)) := by
    have hcu : (768768000000 : ℝ) * evalM u v t (poly1DToM S1_HC_cs) = (S1_Ctot : ℝ) * (S1_HC u / 3) := by
      rw [← S1_HC_evalM u v t]
      have hsc : 3 * (768768000000 : ℝ) * (S1_HC_den : ℝ) = (S1_Ctot : ℝ) := by unfold S1_HC_den S1_Ctot; norm_num
      rw [← hsc]; ring
    have hcv : (768768000000 : ℝ) * evalM u v t (swapUVM (poly1DToM S1_HC_cs)) = (S1_Ctot : ℝ) * (S1_HC v / 3) := by
      rw [evalM_swapUVM, ← S1_HC_evalM v u t]
      have hsc : 3 * (768768000000 : ℝ) * (S1_HC_den : ℝ) = (S1_Ctot : ℝ) := by unfold S1_HC_den S1_Ctot; norm_num
      rw [← hsc]; ring
    have hct : (768768000000 : ℝ) * evalM u v t (swapVTM (swapUVM (poly1DToM S1_HC_cs))) = (S1_Ctot : ℝ) * (S1_HC t / 3) := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S1_HC_evalM t u v]
      have hsc : 3 * (768768000000 : ℝ) * (S1_HC_den : ℝ) = (S1_Ctot : ℝ) := by unfold S1_HC_den S1_Ctot; norm_num
      rw [← hsc]; ring
    have hmu : ((-(768768000000 : ℤ) : ℝ)) * evalM u v t (poly1DToM S1_Cb_cs) = -(S1_Ctot : ℝ) * (2 * S1_Cb u / 3) := by
      rw [← S1_Cb_evalM u v t]
      have hsc : 3 * (384384000000 : ℝ) * (S1_Cb_den : ℝ) = (S1_Ctot : ℝ) := by unfold S1_Cb_den S1_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hmv : ((-(768768000000 : ℤ) : ℝ)) * evalM u v t (swapUVM (poly1DToM S1_Cb_cs)) = -(S1_Ctot : ℝ) * (2 * S1_Cb v / 3) := by
      rw [evalM_swapUVM, ← S1_Cb_evalM v u t]
      have hsc : 3 * (384384000000 : ℝ) * (S1_Cb_den : ℝ) = (S1_Ctot : ℝ) := by unfold S1_Cb_den S1_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hmt : ((-(768768000000 : ℤ) : ℝ)) * evalM u v t (swapVTM (swapUVM (poly1DToM S1_Cb_cs))) = -(S1_Ctot : ℝ) * (2 * S1_Cb t / 3) := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S1_Cb_evalM t u v]
      have hsc : 3 * (384384000000 : ℝ) * (S1_Cb_den : ℝ) = (S1_Ctot : ℝ) := by unfold S1_Cb_den S1_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hcg'_raw : evalM u v t [⟨0, 0, 0, -(45632737835474470097917500000)⟩] = ((-(45632737835474470097917500000 : ℤ) : ℝ)) := by
      simp only [evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
    have hcg' : evalM u v t [⟨0, 0, 0, -(45632737835474470097917500000)⟩] = -(S1_Ctot : ℝ) * S1_cg := by
      rw [hcg'_raw]; unfold S1_Ctot S1_cg; norm_num
    dsimp [S1_lhsG_qs]
    simp only [evalMM_append, evalMM_cons, evalMM_nil, add_zero, evalM_scaleM, evalMM_map_scaleM,
      evalMM_map_swapUVM, evalMM_map_swapVTM, evalMM_map_rotLeftM,
      S1_gR_base_eq, S1_R_base_eq]
    rw [hcg']
    push_cast at hmu hmv hmt ⊢
    rw [hcu, hcv, hct, hmu, hmv, hmt, S1_Ctot_eq]
    ring
  have hrhs : 0 ≤ evalMM u v t S1_rhsG_qs := by
    have ht0 : 0 ≤ ((25 : ℤ) : ℝ) * (evalM u v t S1_gG0_M * evalMM u v t S1_SG0_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gG0_nonneg) (S1_SG0_nonneg u v t))
    have ht1 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gG1_M * evalMM u v t S1_SG1_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gG1_nonneg hu_lo) (S1_SG1_nonneg u v t))
    have ht2 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gG2_M * evalMM u v t S1_SG2_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gG2_nonneg hv_lo) (S1_SG2_nonneg u v t))
    have ht3 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gG3_M * evalMM u v t S1_SG3_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gG3_nonneg ht_lo) (S1_SG3_nonneg u v t))
    have ht4 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gG4_M * evalMM u v t S1_SG4_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gG4_nonneg hu_lt) (S1_SG4_nonneg u v t))
    have ht5 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gG5_M * evalMM u v t S1_SG5_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gG5_nonneg hv_lt) (S1_SG5_nonneg u v t))
    have ht6 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gG6_M * evalMM u v t S1_SG6_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gG6_nonneg ht_lt) (S1_SG6_nonneg u v t))
    have ht7 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gG7_M * evalMM u v t S1_SG7_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S1_gG7_nonneg hdet) (S1_SG7_nonneg u v t))
    have hval : evalMM u v t S1_rhsG_qs = ((25 : ℤ) : ℝ) * (evalM u v t S1_gG0_M * evalMM u v t S1_SG0_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gG1_M * evalMM u v t S1_SG1_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gG2_M * evalMM u v t S1_SG2_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S1_gG3_M * evalMM u v t S1_SG3_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gG4_M * evalMM u v t S1_SG4_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gG5_M * evalMM u v t S1_SG5_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gG6_M * evalMM u v t S1_SG6_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S1_gG7_M * evalMM u v t S1_SG7_qs) := by
      dsimp [S1_rhsG_qs]
      simp only [evalMM_append, evalMM_map_scaleM, evalMM_map_mulList]
    rw [hval]
    linarith only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  rw [← heq, hlhs] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs S1_Ctot_pos


private theorem S1_tri_distinct :
    (∀ y ∈ TA_set, y.1 = 0 ∧ y.2.1 = 1 ∧ y.1 ≠ y.2.1 ∧ y.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2) ∧
    (∀ y ∈ TB_set, y.1 ≠ y.2.1 ∧ y.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2) ∧
    (∀ y ∈ TG_set, y.1 ≠ y.2.1 ∧ y.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2) := by decide +kernel

lemma S1_slab_holds (X : Points 7) (hcfg : Configuration X) (hM601 : M601)
    (p q : Fin 7) (hpq : p < q)
    (hlo : (-(98 : ℝ) / 100) ≤ ⟪X p, X q⟫) (hhi : ⟪X p, X q⟫ ≤ (-(96 : ℝ) / 100))
    (hmin : ∀ i j : Fin 7, i < j → ⟪X p, X q⟫ ≤ ⟪X i, X j⟫) :
    (41 : ℝ) / 4 < Energy (dot rieszTwo) X := by
  have hb := slab_points_bounds X hcfg p q hpq (-(98 : ℝ) / 100) (-(96 : ℝ) / 100)
    (by norm_num) hlo hhi hmin
  rcases hb with ⟨hUnit, hsym, hdiag, h01, hpair, hdet⟩
  set σ := pairPerm p q
  set Y : Points 7 := X ∘ σ
  set u : Fin 7 → Fin 7 → ℝ := fun i j => ⟪Y i, Y j⟫
  have hid := m604_sum_id S1_HA S1_HB S1_HC S1_Ba S1_Cb S1_P_fn S1_R_fn
    S1_P_sym S1_R_sym u hsym hdiag S1_ca S1_cb S1_cg S1_e S1_hconst
  have htd := S1_tri_distinct
  have hdA : 0 ≤ ∑ y ∈ TA_set,
      ((S1_HA (u y.1 y.2.1) - 2 * (S1_P_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) +
        S1_P_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) + S1_P_fn (u y.1 y.2.1) (u y.1 y.2.1) 1)) / 5 +
        S1_Ba (u y.1 y.2.2) + S1_Ba (u y.2.1 y.2.2) - S1_ca -
        2 * (S1_P_fn (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) +
          S1_P_fn (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          S1_R_fn (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    refine Finset.sum_nonneg fun y hy => ?_
    rcases htd.1 y hy with ⟨h0, h1, h12, h13, h23⟩
    have huv01 : (-(98 : ℝ) / 100) ≤ u y.1 y.2.1 ∧ u y.1 y.2.1 ≤ (-(96 : ℝ) / 100) := by
      simpa [h0, h1] using h01
    have hp13 := hpair y.1 y.2.2 h13
    have hp23 := hpair y.2.1 y.2.2 h23
    exact S1_idA_nonneg huv01.1 huv01.2 hp13.1 hp13.2.le hp23.1 hp23.2.le (hdet y.1 y.2.1 y.2.2 h12 h13 h23)
  have hdB : 0 ≤ ∑ y ∈ TB_set,
      ((S1_HB (u y.1 y.2.1) - (S1_P_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) +
          S1_P_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) + S1_P_fn (u y.1 y.2.1) (u y.1 y.2.1) 1) -
          (S1_R_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) + S1_R_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) +
            S1_R_fn (u y.1 y.2.1) (u y.1 y.2.1) 1) - S1_Ba (u y.1 y.2.1)) / 4 +
        (S1_HB (u y.1 y.2.2) - (S1_P_fn 1 (u y.1 y.2.2) (u y.1 y.2.2) +
          S1_P_fn (u y.1 y.2.2) 1 (u y.1 y.2.2) + S1_P_fn (u y.1 y.2.2) (u y.1 y.2.2) 1) -
          (S1_R_fn 1 (u y.1 y.2.2) (u y.1 y.2.2) + S1_R_fn (u y.1 y.2.2) 1 (u y.1 y.2.2) +
            S1_R_fn (u y.1 y.2.2) (u y.1 y.2.2) 1) - S1_Ba (u y.1 y.2.2)) / 4 +
        S1_Cb (u y.2.1 y.2.2) - S1_cb -
        2 * (S1_P_fn (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) +
          S1_R_fn (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          S1_R_fn (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    refine Finset.sum_nonneg fun y hy => ?_
    rcases htd.2.1 y hy with ⟨h12, h13, h23⟩
    have hp12 := hpair y.1 y.2.1 h12
    have hp13 := hpair y.1 y.2.2 h13
    have hp23 := hpair y.2.1 y.2.2 h23
    exact S1_idB_nonneg hp12.1 hp12.2.le hp13.1 hp13.2.le hp23.1 hp23.2.le (hdet y.1 y.2.1 y.2.2 h12 h13 h23)
  have hdG : 0 ≤ ∑ y ∈ TG_set,
      ((S1_HC (u y.1 y.2.1) - 2 * (S1_R_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) +
          S1_R_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) + S1_R_fn (u y.1 y.2.1) (u y.1 y.2.1) 1) - 2 * S1_Cb (u y.1 y.2.1)) / 3 +
        (S1_HC (u y.1 y.2.2) - 2 * (S1_R_fn 1 (u y.1 y.2.2) (u y.1 y.2.2) +
          S1_R_fn (u y.1 y.2.2) 1 (u y.1 y.2.2) + S1_R_fn (u y.1 y.2.2) (u y.1 y.2.2) 1) - 2 * S1_Cb (u y.1 y.2.2)) / 3 +
        (S1_HC (u y.2.1 y.2.2) - 2 * (S1_R_fn 1 (u y.2.1 y.2.2) (u y.2.1 y.2.2) +
          S1_R_fn (u y.2.1 y.2.2) 1 (u y.2.1 y.2.2) + S1_R_fn (u y.2.1 y.2.2) (u y.2.1 y.2.2) 1) - 2 * S1_Cb (u y.2.1 y.2.2)) / 3 -
        S1_cg -
        2 * (S1_R_fn (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) +
          S1_R_fn (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          S1_R_fn (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    refine Finset.sum_nonneg fun y hy => ?_
    rcases htd.2.2 y hy with ⟨h12, h13, h23⟩
    have hp12 := hpair y.1 y.2.1 h12
    have hp13 := hpair y.1 y.2.2 h13
    have hp23 := hpair y.2.1 y.2.2 h23
    exact S1_idG_nonneg hp12.1 hp12.2.le hp13.1 hp13.2.le hp23.1 hp23.2.le (hdet y.1 y.2.1 y.2.2 h12 h13 h23)
  have hSP : 0 ≤ ∑ c ∈ ({0, 1} : Finset (Fin 7)), ∑ j : Fin 7, ∑ l : Fin 7, S1_P_fn (u c j) (u c l) (u j l) :=
    Finset.sum_nonneg fun c _ => S1_P_center_nonneg hM601 hUnit c
  have hSR : 0 ≤ ∑ c ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), ∑ j : Fin 7, ∑ l : Fin 7, S1_R_fn (u c j) (u c l) (u j l) :=
    Finset.sum_nonneg fun c _ => S1_R_center_nonneg hM601 hUnit c
  have hsum : S1_e ≤ S1_HA (u 0 1) + (∑ pq ∈ B_pairs, S1_HB (u pq.1 pq.2)) + (∑ pq ∈ G_pairs, S1_HC (u pq.1 pq.2)) := by
    linarith only [hid, hdA, hdB, hdG, hSP, hSR]
  have hegt : (41 : ℝ) / 4 < S1_e := by unfold S1_e; norm_num
  exact slab_conclude X p q (-(98 : ℝ) / 100) (-(96 : ℝ) / 100) S1_e hegt
    S1_HA S1_HB S1_HC S1_HA_le S1_HB_le S1_HC_le h01 hpair hsum

end Sphere.Work.M604
