import SphereWork.M604.Slab3_Min
import SphereWork.M604.Slab3_SA0_Data
import SphereWork.M604.Slab3_SA0_R0
import SphereWork.M604.Slab3_SA0_R1
import SphereWork.M604.Slab3_SA0_R2
import SphereWork.M604.Slab3_SA0_R3
import SphereWork.M604.Slab3_SA0_R4
import SphereWork.M604.Slab3_SA0_R5
import SphereWork.M604.Slab3_SA0_R6
import SphereWork.M604.Slab3_SA0_R7
import SphereWork.M604.Slab3_SA0
import SphereWork.M604.Slab3_SA1
import SphereWork.M604.Slab3_SA2
import SphereWork.M604.Slab3_SA3
import SphereWork.M604.Slab3_SA4
import SphereWork.M604.Slab3_SB0_Data
import SphereWork.M604.Slab3_SB0_R0
import SphereWork.M604.Slab3_SB0_R1
import SphereWork.M604.Slab3_SB0_R2
import SphereWork.M604.Slab3_SB0_R3
import SphereWork.M604.Slab3_SB0_R4
import SphereWork.M604.Slab3_SB0_R5
import SphereWork.M604.Slab3_SB0_R6
import SphereWork.M604.Slab3_SB0_R7
import SphereWork.M604.Slab3_SB0
import SphereWork.M604.Slab3_SB1
import SphereWork.M604.Slab3_SB2
import SphereWork.M604.Slab3_SB3
import SphereWork.M604.Slab3_SB4
import SphereWork.M604.Slab3_SG0_Data
import SphereWork.M604.Slab3_SG0_R0
import SphereWork.M604.Slab3_SG0_R1
import SphereWork.M604.Slab3_SG0_R2
import SphereWork.M604.Slab3_SG0_R3
import SphereWork.M604.Slab3_SG0_R4
import SphereWork.M604.Slab3_SG0_R5
import SphereWork.M604.Slab3_SG0_R6
import SphereWork.M604.Slab3_SG0_R7
import SphereWork.M604.Slab3_SG0
import SphereWork.M604.Slab3_SG1
import SphereWork.M604.Slab3_SG2
import SphereWork.M604.Slab3_SG3
import SphereWork.M604.Slab3_SG4

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

private def S3_gP_base_0 : List Mon4 := [⟨0, 0, 0, -17831931980270336916487500⟩, ⟨1, 0, 0, 75299867108766330630600000⟩, ⟨2, 0, 0, -211763363185356799416600000⟩, ⟨3, 0, 0, 166398227563637006737800000⟩, ⟨4, 0, 0, 383058676093356036398625000⟩, ⟨5, 0, 0, 827905689152591073624600000⟩, ⟨6, 0, 0, 715823597810879828320050000⟩, ⟨7, 0, 0, 709677461427173766727200000⟩, ⟨8, 0, 0, -102454875419816663981737500⟩, ⟨9, 0, 0, -515241109416724650359400000⟩, ⟨10, 0, 0, -82308473492932948511250000⟩]
private def S3_gP_base_qs : List (List Mon4) := [S3_gP_base_0]
private def S3_gR_base_0 : List Mon4 := [⟨0, 0, 0, 25962131235730333343700000⟩, ⟨1, 0, 0, 20745661779248720339025000⟩, ⟨2, 0, 0, -142882385836517806854375000⟩, ⟨3, 0, 0, 155479871651470860769275000⟩, ⟨4, 0, 0, 270039549569431650095587500⟩, ⟨5, 0, 0, 48840118429332912406725000⟩, ⟨6, 0, 0, -76680432282003163801687500⟩, ⟨7, 0, 0, 53288859262701252215025000⟩, ⟨8, 0, 0, 76970858611386199322362500⟩, ⟨9, 0, 0, 14574806444477543614350000⟩, ⟨10, 0, 0, 6836647781950431507562500⟩]
private def S3_gR_base_qs : List (List Mon4) := [S3_gR_base_0]

private theorem S3_gP_ok :
    (((S3_P_base_qs.map eval1XXM ++ S3_P_base_qs.map evalX1XM ++ S3_P_base_qs.map evalXX1M).all
        fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      (S3_gP_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide ((S3_P_base_qs.map eval1XXM ++ S3_P_base_qs.map evalX1XM ++ S3_P_base_qs.map evalXX1M).length ≤ 1024) &&
      decide (S3_gP_base_qs.length ≤ 1024) &&
      eqS (toSTreeM (S3_P_base_qs.map eval1XXM ++ S3_P_base_qs.map evalX1XM ++ S3_P_base_qs.map evalXX1M))
          (toSTreeM S3_gP_base_qs)) = true := by decide +kernel

private theorem S3_gR_ok :
    (((S3_R_base_qs.map eval1XXM ++ S3_R_base_qs.map evalX1XM ++ S3_R_base_qs.map evalXX1M).all
        fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      (S3_gR_base_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide ((S3_R_base_qs.map eval1XXM ++ S3_R_base_qs.map evalX1XM ++ S3_R_base_qs.map evalXX1M).length ≤ 1024) &&
      decide (S3_gR_base_qs.length ≤ 1024) &&
      eqS (toSTreeM (S3_R_base_qs.map eval1XXM ++ S3_R_base_qs.map evalX1XM ++ S3_R_base_qs.map evalXX1M))
          (toSTreeM S3_gR_base_qs)) = true := by decide +kernel

private lemma S3_gP_base_eq (u v t : ℝ) :
    evalMM u v t S3_gP_base_qs =
      (S3_Cbase : ℝ) * (S3_P_fn 1 u u + S3_P_fn u 1 u + S3_P_fn u u 1) := by
  have h := S3_gP_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have heq := evalMM_of_eqS h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 u v t
  rw [← heq]
  simp only [evalMM_append, evalMM_map_eval1XXM, evalMM_map_evalX1XM, evalMM_map_evalXX1M, S3_P_base_eq]
  ring

private lemma S3_gR_base_eq (u v t : ℝ) :
    evalMM u v t S3_gR_base_qs =
      (S3_Cbase : ℝ) * (S3_R_fn 1 u u + S3_R_fn u 1 u + S3_R_fn u u 1) := by
  have h := S3_gR_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have heq := evalMM_of_eqS h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 u v t
  rw [← heq]
  simp only [evalMM_append, evalMM_map_eval1XXM, evalMM_map_evalX1XM, evalMM_map_evalXX1M, S3_R_base_eq]
  ring

private def S3_gA0_M : List Mon4 := [⟨0, 0, 0, 1⟩]

private lemma S3_gA0_nonneg {u v t : ℝ} :
    0 ≤ evalM u v t S3_gA0_M := by
  have heq : evalM u v t S3_gA0_M = 1 := by
    simp only [evalM, S3_gA0_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]; norm_num

private def S3_gA1_M : List Mon4 := [⟨0, 0, 0, 47⟩, ⟨1, 0, 0, 50⟩]

private lemma S3_gA1_nonneg {u v t : ℝ} (hu_lo : (-(94 : ℝ) / 100) ≤ u) :
    0 ≤ evalM u v t S3_gA1_M := by
  have heq : evalM u v t S3_gA1_M = (50 : ℝ) * u + (47 : ℝ) := by
    simp only [evalM, S3_gA1_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lo]

private def S3_gA2_M : List Mon4 := [⟨0, 0, 0, -93⟩, ⟨1, 0, 0, -100⟩]

private lemma S3_gA2_nonneg {u v t : ℝ} (hu_hi : u ≤ (-(93 : ℝ) / 100)) :
    0 ≤ evalM u v t S3_gA2_M := by
  have heq : evalM u v t S3_gA2_M = -(100 : ℝ) * u + (-(93 : ℝ)) := by
    simp only [evalM, S3_gA2_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_hi]

private def S3_gA3_M : List Mon4 := [⟨0, 0, 0, 47⟩, ⟨0, 1, 0, 50⟩]

private lemma S3_gA3_nonneg {u v t : ℝ} (hv_lo : (-(94 : ℝ) / 100) ≤ v) :
    0 ≤ evalM u v t S3_gA3_M := by
  have heq : evalM u v t S3_gA3_M = (50 : ℝ) * v + (47 : ℝ) := by
    simp only [evalM, S3_gA3_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lo]

private def S3_gA4_M : List Mon4 := [⟨0, 0, 0, 47⟩, ⟨0, 0, 1, 50⟩]

private lemma S3_gA4_nonneg {u v t : ℝ} (ht_lo : (-(94 : ℝ) / 100) ≤ t) :
    0 ≤ evalM u v t S3_gA4_M := by
  have heq : evalM u v t S3_gA4_M = (50 : ℝ) * t + (47 : ℝ) := by
    simp only [evalM, S3_gA4_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lo]

private def S3_gA5_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩]

private lemma S3_gA5_nonneg {u v t : ℝ} (hv_lt : v ≤ 1) :
    0 ≤ evalM u v t S3_gA5_M := by
  have heq : evalM u v t S3_gA5_M = 1 - v := by
    simp only [evalM, S3_gA5_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lt]

private def S3_gA6_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩]

private lemma S3_gA6_nonneg {u v t : ℝ} (ht_lt : t ≤ 1) :
    0 ≤ evalM u v t S3_gA6_M := by
  have heq : evalM u v t S3_gA6_M = 1 - t := by
    simp only [evalM, S3_gA6_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lt]

private def S3_gA7_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 2, -1⟩, ⟨0, 2, 0, -1⟩, ⟨1, 1, 1, 2⟩, ⟨2, 0, 0, -1⟩]

private lemma S3_gA7_nonneg {u v t : ℝ} (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ evalM u v t S3_gA7_M := by
  have heq : evalM u v t S3_gA7_M = 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t := by
    simp only [evalM, S3_gA7_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hdet]

private def S3_gA8_M : List Mon4 := [⟨0, 0, 0, -4371⟩, ⟨1, 0, 0, -9350⟩, ⟨2, 0, 0, -5000⟩]

private lemma S3_gA8_nonneg {u v t : ℝ} (hu_lo : (-(94 : ℝ) / 100) ≤ u) (hu_hi : u ≤ (-(93 : ℝ) / 100)) :
    0 ≤ evalM u v t S3_gA8_M := by
  have heq : evalM u v t S3_gA8_M = (5000 : ℝ) * ((u - (-(94 : ℝ) / 100)) * (-(93 : ℝ) / 100 - u)) := by
    simp only [evalM, S3_gA8_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]
  exact mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hu_lo) (sub_nonneg.mpr hu_hi))

private def S3_gB0_M : List Mon4 := [⟨0, 0, 0, 1⟩]

private lemma S3_gB0_nonneg {u v t : ℝ} :
    0 ≤ evalM u v t S3_gB0_M := by
  have heq : evalM u v t S3_gB0_M = 1 := by
    simp only [evalM, S3_gB0_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]; norm_num

private def S3_gB1_M : List Mon4 := [⟨0, 0, 0, 47⟩, ⟨1, 0, 0, 50⟩]

private lemma S3_gB1_nonneg {u v t : ℝ} (hu_lo : (-(94 : ℝ) / 100) ≤ u) :
    0 ≤ evalM u v t S3_gB1_M := by
  have heq : evalM u v t S3_gB1_M = (50 : ℝ) * u + (47 : ℝ) := by
    simp only [evalM, S3_gB1_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lo]

private def S3_gB2_M : List Mon4 := [⟨0, 0, 0, 47⟩, ⟨0, 1, 0, 50⟩]

private lemma S3_gB2_nonneg {u v t : ℝ} (hv_lo : (-(94 : ℝ) / 100) ≤ v) :
    0 ≤ evalM u v t S3_gB2_M := by
  have heq : evalM u v t S3_gB2_M = (50 : ℝ) * v + (47 : ℝ) := by
    simp only [evalM, S3_gB2_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lo]

private def S3_gB3_M : List Mon4 := [⟨0, 0, 0, 47⟩, ⟨0, 0, 1, 50⟩]

private lemma S3_gB3_nonneg {u v t : ℝ} (ht_lo : (-(94 : ℝ) / 100) ≤ t) :
    0 ≤ evalM u v t S3_gB3_M := by
  have heq : evalM u v t S3_gB3_M = (50 : ℝ) * t + (47 : ℝ) := by
    simp only [evalM, S3_gB3_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lo]

private def S3_gB4_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩]

private lemma S3_gB4_nonneg {u v t : ℝ} (hu_lt : u ≤ 1) :
    0 ≤ evalM u v t S3_gB4_M := by
  have heq : evalM u v t S3_gB4_M = 1 - u := by
    simp only [evalM, S3_gB4_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lt]

private def S3_gB5_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩]

private lemma S3_gB5_nonneg {u v t : ℝ} (hv_lt : v ≤ 1) :
    0 ≤ evalM u v t S3_gB5_M := by
  have heq : evalM u v t S3_gB5_M = 1 - v := by
    simp only [evalM, S3_gB5_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lt]

private def S3_gB6_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩]

private lemma S3_gB6_nonneg {u v t : ℝ} (ht_lt : t ≤ 1) :
    0 ≤ evalM u v t S3_gB6_M := by
  have heq : evalM u v t S3_gB6_M = 1 - t := by
    simp only [evalM, S3_gB6_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lt]

private def S3_gB7_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 2, -1⟩, ⟨0, 2, 0, -1⟩, ⟨1, 1, 1, 2⟩, ⟨2, 0, 0, -1⟩]

private lemma S3_gB7_nonneg {u v t : ℝ} (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ evalM u v t S3_gB7_M := by
  have heq : evalM u v t S3_gB7_M = 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t := by
    simp only [evalM, S3_gB7_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hdet]

private def S3_gG0_M : List Mon4 := [⟨0, 0, 0, 1⟩]

private lemma S3_gG0_nonneg {u v t : ℝ} :
    0 ≤ evalM u v t S3_gG0_M := by
  have heq : evalM u v t S3_gG0_M = 1 := by
    simp only [evalM, S3_gG0_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  rw [heq]; norm_num

private def S3_gG1_M : List Mon4 := [⟨0, 0, 0, 47⟩, ⟨1, 0, 0, 50⟩]

private lemma S3_gG1_nonneg {u v t : ℝ} (hu_lo : (-(94 : ℝ) / 100) ≤ u) :
    0 ≤ evalM u v t S3_gG1_M := by
  have heq : evalM u v t S3_gG1_M = (50 : ℝ) * u + (47 : ℝ) := by
    simp only [evalM, S3_gG1_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lo]

private def S3_gG2_M : List Mon4 := [⟨0, 0, 0, 47⟩, ⟨0, 1, 0, 50⟩]

private lemma S3_gG2_nonneg {u v t : ℝ} (hv_lo : (-(94 : ℝ) / 100) ≤ v) :
    0 ≤ evalM u v t S3_gG2_M := by
  have heq : evalM u v t S3_gG2_M = (50 : ℝ) * v + (47 : ℝ) := by
    simp only [evalM, S3_gG2_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lo]

private def S3_gG3_M : List Mon4 := [⟨0, 0, 0, 47⟩, ⟨0, 0, 1, 50⟩]

private lemma S3_gG3_nonneg {u v t : ℝ} (ht_lo : (-(94 : ℝ) / 100) ≤ t) :
    0 ≤ evalM u v t S3_gG3_M := by
  have heq : evalM u v t S3_gG3_M = (50 : ℝ) * t + (47 : ℝ) := by
    simp only [evalM, S3_gG3_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lo]

private def S3_gG4_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩]

private lemma S3_gG4_nonneg {u v t : ℝ} (hu_lt : u ≤ 1) :
    0 ≤ evalM u v t S3_gG4_M := by
  have heq : evalM u v t S3_gG4_M = 1 - u := by
    simp only [evalM, S3_gG4_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hu_lt]

private def S3_gG5_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩]

private lemma S3_gG5_nonneg {u v t : ℝ} (hv_lt : v ≤ 1) :
    0 ≤ evalM u v t S3_gG5_M := by
  have heq : evalM u v t S3_gG5_M = 1 - v := by
    simp only [evalM, S3_gG5_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hv_lt]

private def S3_gG6_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 1, -1⟩]

private lemma S3_gG6_nonneg {u v t : ℝ} (ht_lt : t ≤ 1) :
    0 ≤ evalM u v t S3_gG6_M := by
  have heq : evalM u v t S3_gG6_M = 1 - t := by
    simp only [evalM, S3_gG6_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, ht_lt]

private def S3_gG7_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 2, -1⟩, ⟨0, 2, 0, -1⟩, ⟨1, 1, 1, 2⟩, ⟨2, 0, 0, -1⟩]

private lemma S3_gG7_nonneg {u v t : ℝ} (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ evalM u v t S3_gG7_M := by
  have heq : evalM u v t S3_gG7_M = 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t := by
    simp only [evalM, S3_gG7_M, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
  linarith only [heq, hdet]

private noncomputable def S3_ca : ℝ := (2756211974545949 : ℝ) / (18014398509481984 : ℝ)
private noncomputable def S3_cb : ℝ := (2452008047394817 : ℝ) / (36028797018963968 : ℝ)
private noncomputable def S3_cg : ℝ := (51147037851940229459 : ℝ) / (46116860184273879040 : ℝ)
private noncomputable def S3_e : ℝ := (721286664695475 : ℝ) / (70368744177664 : ℝ)

private theorem S3_sum111_ok :
    (S3_P_base_qs.map sumCoeffM).sum = 649521255220434214417800000 ∧
    (S3_R_base_qs.map sumCoeffM).sum = 151058562215736310985850000 := by decide +kernel

private lemma S3_hconst :
    5 * S3_ca + 20 * S3_cb + 10 * S3_cg =
      S3_e + 2 * S3_P_fn 1 1 1 + 5 * S3_R_fn 1 1 1 := by
  have h111 := S3_sum111_ok
  have hP1 : (S3_Cbase : ℝ) * S3_P_fn 1 1 1 = (649521255220434214417800000 : ℝ) := by
    rw [← S3_P_base_eq 1 1 1, ← evalMM_sumCoeff]; exact_mod_cast h111.1
  have hR1 : (S3_Cbase : ℝ) * S3_R_fn 1 1 1 = (151058562215736310985850000 : ℝ) := by
    rw [← S3_R_base_eq 1 1 1, ← evalMM_sumCoeff]; exact_mod_cast h111.2
  have hCb : (S3_Cbase : ℝ) ≠ 0 := S3_Cbase_pos.ne'
  apply mul_left_cancel₀ hCb
  have hL : (S3_Cbase : ℝ) * (5 * S3_ca + 20 * S3_cb + 10 * S3_cg) =
      (S3_Cbase : ℝ) * S3_e + 2 * (649521255220434214417800000 : ℝ) + 5 * (151058562215736310985850000 : ℝ) := by
    unfold S3_Cbase S3_ca S3_cb S3_cg S3_e; norm_num
  rw [hL, mul_add, mul_add, mul_left_comm (S3_Cbase : ℝ) 2, hP1, mul_left_comm (S3_Cbase : ℝ) 5, hR1]


private def S3_lhsA_qs : List (List Mon4) :=
  [scaleM (461260800000) (poly1DToM S3_HA_cs)] ++
  (S3_gP_base_qs.map (scaleM (-24))) ++
  [scaleM (288288000000) (swapUVM (poly1DToM S3_Ba_cs))] ++
  [scaleM (288288000000) (swapVTM (swapUVM (poly1DToM S3_Ba_cs)))] ++
  [[⟨0, 0, 0, -(6356662701743220362496000000)⟩]] ++
  (S3_P_base_qs.map (scaleM (-120))) ++
  ((S3_P_base_qs.map swapVTM).map (scaleM (-120))) ++
  ((S3_R_base_qs.map rotLeftM).map (scaleM (-120)))

private def S3_rhsA_qs : List (List Mon4) :=
  ((S3_SA0_qs.map (mulListM S3_gA0_M)).map (scaleM (1))) ++
  ((S3_SA1_qs.map (mulListM S3_gA1_M)).map (scaleM (45045000))) ++
  ((S3_SA2_qs.map (mulListM S3_gA2_M)).map (scaleM (22522500))) ++
  ((S3_SA3_qs.map (mulListM S3_gA3_M)).map (scaleM (45045000))) ++
  ((S3_SA4_qs.map (mulListM S3_gA4_M)).map (scaleM (45045000))) ++
  ((S3_SA5_qs.map (mulListM S3_gA5_M)).map (scaleM (2252250000))) ++
  ((S3_SA6_qs.map (mulListM S3_gA6_M)).map (scaleM (2252250000))) ++
  ((S3_SA7_qs.map (mulListM S3_gA7_M)).map (scaleM (2252250000))) ++
  ((S3_SA8_qs.map (mulListM S3_gA8_M)).map (scaleM (450450)))

private theorem S3_idA_ok :
    (S3_lhsA_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S3_rhsA_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S3_lhsA_qs.length ≤ 1024 ∧ S3_rhsA_qs.length ≤ 1024 ∧
    eqS (toSTreeM S3_lhsA_qs) (toSTreeM S3_rhsA_qs) = true := by decide +kernel

private lemma S3_idA_nonneg {u v t : ℝ}
    (hu_lo : (-(94 : ℝ) / 100) ≤ u) (hu_hi : u ≤ (-(93 : ℝ) / 100))
    (hv_lo : (-(94 : ℝ) / 100) ≤ v) (hv_lt : v ≤ 1)
    (ht_lo : (-(94 : ℝ) / 100) ≤ t) (ht_lt : t ≤ 1)
    (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ (S3_HA u - 2 * (S3_P_fn 1 u u + S3_P_fn u 1 u + S3_P_fn u u 1)) / 5 +
      S3_Ba v + S3_Ba t - S3_ca -
      2 * (S3_P_fn u v t + S3_P_fn u t v + S3_R_fn v t u) := by
  have hok := S3_idA_ok
  have heq := evalMM_of_eqS hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2 u v t
  have hlhs : evalMM u v t S3_lhsA_qs =
      (S3_Ctot : ℝ) * ((S3_HA u - 2 * (S3_P_fn 1 u u + S3_P_fn u 1 u + S3_P_fn u u 1)) / 5 +
        S3_Ba v + S3_Ba t - S3_ca -
        2 * (S3_P_fn u v t + S3_P_fn u t v + S3_R_fn v t u)) := by
    have hha : (461260800000 : ℝ) * evalM u v t (poly1DToM S3_HA_cs) = (S3_Ctot : ℝ) * (S3_HA u / 5) := by
      rw [← S3_HA_evalM u v t]
      have hsc : 5 * (461260800000 : ℝ) * (S3_HA_den : ℝ) = (S3_Ctot : ℝ) := by
        unfold S3_HA_den S3_Ctot; norm_num
      rw [← hsc]; ring
    have hbv : (288288000000 : ℝ) * evalM u v t (swapUVM (poly1DToM S3_Ba_cs)) = (S3_Ctot : ℝ) * S3_Ba v := by
      rw [evalM_swapUVM, ← S3_Ba_evalM v u t]
      have hsc : (288288000000 : ℝ) * (S3_Ba_den : ℝ) = (S3_Ctot : ℝ) := by unfold S3_Ba_den S3_Ctot; norm_num
      rw [← hsc]; ring
    have hbt : (288288000000 : ℝ) * evalM u v t (swapVTM (swapUVM (poly1DToM S3_Ba_cs))) = (S3_Ctot : ℝ) * S3_Ba t := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S3_Ba_evalM t u v]
      have hsc : (288288000000 : ℝ) * (S3_Ba_den : ℝ) = (S3_Ctot : ℝ) := by unfold S3_Ba_den S3_Ctot; norm_num
      rw [← hsc]; ring
    have hca'_raw : evalM u v t [⟨0, 0, 0, -(6356662701743220362496000000)⟩] = ((-(6356662701743220362496000000 : ℤ) : ℝ)) := by
      simp only [evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
    have hca' : evalM u v t [⟨0, 0, 0, -(6356662701743220362496000000)⟩] = -(S3_Ctot : ℝ) * S3_ca := by
      rw [hca'_raw]; unfold S3_Ctot S3_ca; norm_num
    dsimp [S3_lhsA_qs]
    simp only [evalMM_append, evalMM_cons, evalMM_nil, add_zero, evalM_scaleM, evalMM_map_scaleM,
      evalMM_map_swapVTM, evalMM_map_rotLeftM,
      S3_gP_base_eq, S3_P_base_eq, S3_R_base_eq]
    rw [hca']
    push_cast
    rw [hha, hbv, hbt, S3_Ctot_eq]
    ring
  have hrhs : 0 ≤ evalMM u v t S3_rhsA_qs := by
    have ht0 : 0 ≤ ((1 : ℤ) : ℝ) * (evalM u v t S3_gA0_M * evalMM u v t S3_SA0_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gA0_nonneg) (S3_SA0_nonneg u v t))
    have ht1 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gA1_M * evalMM u v t S3_SA1_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gA1_nonneg hu_lo) (S3_SA1_nonneg u v t))
    have ht2 : 0 ≤ ((22522500 : ℤ) : ℝ) * (evalM u v t S3_gA2_M * evalMM u v t S3_SA2_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gA2_nonneg hu_hi) (S3_SA2_nonneg u v t))
    have ht3 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gA3_M * evalMM u v t S3_SA3_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gA3_nonneg hv_lo) (S3_SA3_nonneg u v t))
    have ht4 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gA4_M * evalMM u v t S3_SA4_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gA4_nonneg ht_lo) (S3_SA4_nonneg u v t))
    have ht5 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gA5_M * evalMM u v t S3_SA5_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gA5_nonneg hv_lt) (S3_SA5_nonneg u v t))
    have ht6 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gA6_M * evalMM u v t S3_SA6_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gA6_nonneg ht_lt) (S3_SA6_nonneg u v t))
    have ht7 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gA7_M * evalMM u v t S3_SA7_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gA7_nonneg hdet) (S3_SA7_nonneg u v t))
    have ht8 : 0 ≤ ((450450 : ℤ) : ℝ) * (evalM u v t S3_gA8_M * evalMM u v t S3_SA8_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gA8_nonneg hu_lo hu_hi) (S3_SA8_nonneg u v t))
    have hval : evalMM u v t S3_rhsA_qs = ((1 : ℤ) : ℝ) * (evalM u v t S3_gA0_M * evalMM u v t S3_SA0_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gA1_M * evalMM u v t S3_SA1_qs) + ((22522500 : ℤ) : ℝ) * (evalM u v t S3_gA2_M * evalMM u v t S3_SA2_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gA3_M * evalMM u v t S3_SA3_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gA4_M * evalMM u v t S3_SA4_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gA5_M * evalMM u v t S3_SA5_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gA6_M * evalMM u v t S3_SA6_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gA7_M * evalMM u v t S3_SA7_qs) + ((450450 : ℤ) : ℝ) * (evalM u v t S3_gA8_M * evalMM u v t S3_SA8_qs) := by
      dsimp [S3_rhsA_qs]
      simp only [evalMM_append, evalMM_map_scaleM, evalMM_map_mulList]
    rw [hval]
    linarith only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]
  rw [← heq, hlhs] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs S3_Ctot_pos


private def S3_lhsB_qs : List (List Mon4) :=
  [scaleM (1153152000000) (poly1DToM S3_HB_cs), scaleM (1153152000000) (swapUVM (poly1DToM S3_HB_cs))] ++
  (S3_gP_base_qs.map (scaleM (-15))) ++
  ((S3_gP_base_qs.map swapUVM).map (scaleM (-15))) ++
  (S3_gR_base_qs.map (scaleM (-15))) ++
  ((S3_gR_base_qs.map swapUVM).map (scaleM (-15))) ++
  [scaleM (-(72072000000)) (poly1DToM S3_Ba_cs), scaleM (-(72072000000)) (swapUVM (poly1DToM S3_Ba_cs))] ++
  [scaleM (576576000000) (swapVTM (swapUVM (poly1DToM S3_Cb_cs)))] ++
  [[⟨0, 0, 0, -(2827537983869428013184000000)⟩]] ++
  (S3_P_base_qs.map (scaleM (-120))) ++
  ((S3_R_base_qs.map swapVTM).map (scaleM (-120))) ++
  ((S3_R_base_qs.map rotLeftM).map (scaleM (-120)))

private def S3_rhsB_qs : List (List Mon4) :=
  ((S3_SB0_qs.map (mulListM S3_gB0_M)).map (scaleM (50))) ++
  ((S3_SB1_qs.map (mulListM S3_gB1_M)).map (scaleM (45045000))) ++
  ((S3_SB2_qs.map (mulListM S3_gB2_M)).map (scaleM (45045000))) ++
  ((S3_SB3_qs.map (mulListM S3_gB3_M)).map (scaleM (45045000))) ++
  ((S3_SB4_qs.map (mulListM S3_gB4_M)).map (scaleM (2252250000))) ++
  ((S3_SB5_qs.map (mulListM S3_gB5_M)).map (scaleM (2252250000))) ++
  ((S3_SB6_qs.map (mulListM S3_gB6_M)).map (scaleM (2252250000))) ++
  ((S3_SB7_qs.map (mulListM S3_gB7_M)).map (scaleM (2252250000)))

private theorem S3_idB_ok :
    (S3_lhsB_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S3_rhsB_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S3_lhsB_qs.length ≤ 1024 ∧ S3_rhsB_qs.length ≤ 1024 ∧
    eqS (toSTreeM S3_lhsB_qs) (toSTreeM S3_rhsB_qs) = true := by decide +kernel

private lemma S3_idB_nonneg {u v t : ℝ}
    (hu_lo : (-(94 : ℝ) / 100) ≤ u) (hu_lt : u ≤ 1)
    (hv_lo : (-(94 : ℝ) / 100) ≤ v) (hv_lt : v ≤ 1)
    (ht_lo : (-(94 : ℝ) / 100) ≤ t) (ht_lt : t ≤ 1)
    (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ (S3_HB u - (S3_P_fn 1 u u + S3_P_fn u 1 u + S3_P_fn u u 1) -
        (S3_R_fn 1 u u + S3_R_fn u 1 u + S3_R_fn u u 1) - S3_Ba u) / 4 +
      (S3_HB v - (S3_P_fn 1 v v + S3_P_fn v 1 v + S3_P_fn v v 1) -
        (S3_R_fn 1 v v + S3_R_fn v 1 v + S3_R_fn v v 1) - S3_Ba v) / 4 +
      S3_Cb t - S3_cb -
      2 * (S3_P_fn u v t + S3_R_fn u t v + S3_R_fn v t u) := by
  have hok := S3_idB_ok
  have heq := evalMM_of_eqS hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2 u v t
  have hlhs : evalMM u v t S3_lhsB_qs =
      (S3_Ctot : ℝ) * ((S3_HB u - (S3_P_fn 1 u u + S3_P_fn u 1 u + S3_P_fn u u 1) -
        (S3_R_fn 1 u u + S3_R_fn u 1 u + S3_R_fn u u 1) - S3_Ba u) / 4 +
        (S3_HB v - (S3_P_fn 1 v v + S3_P_fn v 1 v + S3_P_fn v v 1) -
        (S3_R_fn 1 v v + S3_R_fn v 1 v + S3_R_fn v v 1) - S3_Ba v) / 4 +
        S3_Cb t - S3_cb -
        2 * (S3_P_fn u v t + S3_R_fn u t v + S3_R_fn v t u)) := by
    have hbu : (1153152000000 : ℝ) * evalM u v t (poly1DToM S3_HB_cs) = (S3_Ctot : ℝ) * (S3_HB u / 4) := by
      rw [← S3_HB_evalM u v t]
      have hsc : 4 * (1153152000000 : ℝ) * (S3_HB_den : ℝ) = (S3_Ctot : ℝ) := by unfold S3_HB_den S3_Ctot; norm_num
      rw [← hsc]; ring
    have hbv : (1153152000000 : ℝ) * evalM u v t (swapUVM (poly1DToM S3_HB_cs)) = (S3_Ctot : ℝ) * (S3_HB v / 4) := by
      rw [evalM_swapUVM, ← S3_HB_evalM v u t]
      have hsc : 4 * (1153152000000 : ℝ) * (S3_HB_den : ℝ) = (S3_Ctot : ℝ) := by unfold S3_HB_den S3_Ctot; norm_num
      rw [← hsc]; ring
    have hlu : ((-(72072000000 : ℤ) : ℝ)) * evalM u v t (poly1DToM S3_Ba_cs) = -(S3_Ctot : ℝ) * (S3_Ba u / 4) := by
      rw [← S3_Ba_evalM u v t]
      have hsc : 4 * (72072000000 : ℝ) * (S3_Ba_den : ℝ) = (S3_Ctot : ℝ) := by unfold S3_Ba_den S3_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hlv : ((-(72072000000 : ℤ) : ℝ)) * evalM u v t (swapUVM (poly1DToM S3_Ba_cs)) = -(S3_Ctot : ℝ) * (S3_Ba v / 4) := by
      rw [evalM_swapUVM, ← S3_Ba_evalM v u t]
      have hsc : 4 * (72072000000 : ℝ) * (S3_Ba_den : ℝ) = (S3_Ctot : ℝ) := by unfold S3_Ba_den S3_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hmt : (576576000000 : ℝ) * evalM u v t (swapVTM (swapUVM (poly1DToM S3_Cb_cs))) = (S3_Ctot : ℝ) * S3_Cb t := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S3_Cb_evalM t u v]
      have hsc : (576576000000 : ℝ) * (S3_Cb_den : ℝ) = (S3_Ctot : ℝ) := by unfold S3_Cb_den S3_Ctot; norm_num
      rw [← hsc]; ring
    have hcb'_raw : evalM u v t [⟨0, 0, 0, -(2827537983869428013184000000)⟩] = ((-(2827537983869428013184000000 : ℤ) : ℝ)) := by
      simp only [evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
    have hcb' : evalM u v t [⟨0, 0, 0, -(2827537983869428013184000000)⟩] = -(S3_Ctot : ℝ) * S3_cb := by
      rw [hcb'_raw]; unfold S3_Ctot S3_cb; norm_num
    dsimp [S3_lhsB_qs]
    simp only [evalMM_append, evalMM_cons, evalMM_nil, add_zero, evalM_scaleM, evalMM_map_scaleM,
      evalMM_map_swapUVM, evalMM_map_swapVTM, evalMM_map_rotLeftM,
      S3_gP_base_eq, S3_gR_base_eq, S3_P_base_eq, S3_R_base_eq]
    rw [hcb']
    push_cast at hlu hlv ⊢
    rw [hbu, hbv, hlu, hlv, hmt, S3_Ctot_eq]
    ring
  have hrhs : 0 ≤ evalMM u v t S3_rhsB_qs := by
    have ht0 : 0 ≤ ((50 : ℤ) : ℝ) * (evalM u v t S3_gB0_M * evalMM u v t S3_SB0_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gB0_nonneg) (S3_SB0_nonneg u v t))
    have ht1 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gB1_M * evalMM u v t S3_SB1_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gB1_nonneg hu_lo) (S3_SB1_nonneg u v t))
    have ht2 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gB2_M * evalMM u v t S3_SB2_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gB2_nonneg hv_lo) (S3_SB2_nonneg u v t))
    have ht3 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gB3_M * evalMM u v t S3_SB3_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gB3_nonneg ht_lo) (S3_SB3_nonneg u v t))
    have ht4 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gB4_M * evalMM u v t S3_SB4_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gB4_nonneg hu_lt) (S3_SB4_nonneg u v t))
    have ht5 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gB5_M * evalMM u v t S3_SB5_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gB5_nonneg hv_lt) (S3_SB5_nonneg u v t))
    have ht6 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gB6_M * evalMM u v t S3_SB6_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gB6_nonneg ht_lt) (S3_SB6_nonneg u v t))
    have ht7 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gB7_M * evalMM u v t S3_SB7_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gB7_nonneg hdet) (S3_SB7_nonneg u v t))
    have hval : evalMM u v t S3_rhsB_qs = ((50 : ℤ) : ℝ) * (evalM u v t S3_gB0_M * evalMM u v t S3_SB0_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gB1_M * evalMM u v t S3_SB1_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gB2_M * evalMM u v t S3_SB2_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gB3_M * evalMM u v t S3_SB3_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gB4_M * evalMM u v t S3_SB4_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gB5_M * evalMM u v t S3_SB5_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gB6_M * evalMM u v t S3_SB6_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gB7_M * evalMM u v t S3_SB7_qs) := by
      dsimp [S3_rhsB_qs]
      simp only [evalMM_append, evalMM_map_scaleM, evalMM_map_mulList]
    rw [hval]
    linarith only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  rw [← heq, hlhs] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs S3_Ctot_pos


private def S3_lhsG_qs : List (List Mon4) :=
  [scaleM (768768000000) (poly1DToM S3_HC_cs),
   scaleM (768768000000) (swapUVM (poly1DToM S3_HC_cs)),
   scaleM (768768000000) (swapVTM (swapUVM (poly1DToM S3_HC_cs)))] ++
  (S3_gR_base_qs.map (scaleM (-40))) ++
  ((S3_gR_base_qs.map swapUVM).map (scaleM (-40))) ++
  (((S3_gR_base_qs.map swapUVM).map swapVTM).map (scaleM (-40))) ++
  [scaleM (-(384384000000)) (poly1DToM S3_Cb_cs),
   scaleM (-(384384000000)) (swapUVM (poly1DToM S3_Cb_cs)),
   scaleM (-(384384000000)) (swapVTM (swapUVM (poly1DToM S3_Cb_cs)))] ++
  [[⟨0, 0, 0, -(46078366400812952719613100000)⟩]] ++
  (S3_R_base_qs.map (scaleM (-120))) ++
  ((S3_R_base_qs.map swapVTM).map (scaleM (-120))) ++
  ((S3_R_base_qs.map rotLeftM).map (scaleM (-120)))

private def S3_rhsG_qs : List (List Mon4) :=
  ((S3_SG0_qs.map (mulListM S3_gG0_M)).map (scaleM (25))) ++
  ((S3_SG1_qs.map (mulListM S3_gG1_M)).map (scaleM (45045000))) ++
  ((S3_SG2_qs.map (mulListM S3_gG2_M)).map (scaleM (45045000))) ++
  ((S3_SG3_qs.map (mulListM S3_gG3_M)).map (scaleM (45045000))) ++
  ((S3_SG4_qs.map (mulListM S3_gG4_M)).map (scaleM (2252250000))) ++
  ((S3_SG5_qs.map (mulListM S3_gG5_M)).map (scaleM (2252250000))) ++
  ((S3_SG6_qs.map (mulListM S3_gG6_M)).map (scaleM (2252250000))) ++
  ((S3_SG7_qs.map (mulListM S3_gG7_M)).map (scaleM (2252250000)))

private theorem S3_idG_ok :
    (S3_lhsG_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    (S3_rhsG_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true ∧
    S3_lhsG_qs.length ≤ 1024 ∧ S3_rhsG_qs.length ≤ 1024 ∧
    eqS (toSTreeM S3_lhsG_qs) (toSTreeM S3_rhsG_qs) = true := by decide +kernel

private lemma S3_idG_nonneg {u v t : ℝ}
    (hu_lo : (-(94 : ℝ) / 100) ≤ u) (hu_lt : u ≤ 1)
    (hv_lo : (-(94 : ℝ) / 100) ≤ v) (hv_lt : v ≤ 1)
    (ht_lo : (-(94 : ℝ) / 100) ≤ t) (ht_lt : t ≤ 1)
    (hdet : 0 ≤ 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) :
    0 ≤ (S3_HC u - 2 * (S3_R_fn 1 u u + S3_R_fn u 1 u + S3_R_fn u u 1) - 2 * S3_Cb u) / 3 +
      (S3_HC v - 2 * (S3_R_fn 1 v v + S3_R_fn v 1 v + S3_R_fn v v 1) - 2 * S3_Cb v) / 3 +
      (S3_HC t - 2 * (S3_R_fn 1 t t + S3_R_fn t 1 t + S3_R_fn t t 1) - 2 * S3_Cb t) / 3 - S3_cg -
      2 * (S3_R_fn u v t + S3_R_fn u t v + S3_R_fn v t u) := by
  have hok := S3_idG_ok
  have heq := evalMM_of_eqS hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2 u v t
  have hlhs : evalMM u v t S3_lhsG_qs =
      (S3_Ctot : ℝ) * ((S3_HC u - 2 * (S3_R_fn 1 u u + S3_R_fn u 1 u + S3_R_fn u u 1) - 2 * S3_Cb u) / 3 +
        (S3_HC v - 2 * (S3_R_fn 1 v v + S3_R_fn v 1 v + S3_R_fn v v 1) - 2 * S3_Cb v) / 3 +
        (S3_HC t - 2 * (S3_R_fn 1 t t + S3_R_fn t 1 t + S3_R_fn t t 1) - 2 * S3_Cb t) / 3 - S3_cg -
        2 * (S3_R_fn u v t + S3_R_fn u t v + S3_R_fn v t u)) := by
    have hcu : (768768000000 : ℝ) * evalM u v t (poly1DToM S3_HC_cs) = (S3_Ctot : ℝ) * (S3_HC u / 3) := by
      rw [← S3_HC_evalM u v t]
      have hsc : 3 * (768768000000 : ℝ) * (S3_HC_den : ℝ) = (S3_Ctot : ℝ) := by unfold S3_HC_den S3_Ctot; norm_num
      rw [← hsc]; ring
    have hcv : (768768000000 : ℝ) * evalM u v t (swapUVM (poly1DToM S3_HC_cs)) = (S3_Ctot : ℝ) * (S3_HC v / 3) := by
      rw [evalM_swapUVM, ← S3_HC_evalM v u t]
      have hsc : 3 * (768768000000 : ℝ) * (S3_HC_den : ℝ) = (S3_Ctot : ℝ) := by unfold S3_HC_den S3_Ctot; norm_num
      rw [← hsc]; ring
    have hct : (768768000000 : ℝ) * evalM u v t (swapVTM (swapUVM (poly1DToM S3_HC_cs))) = (S3_Ctot : ℝ) * (S3_HC t / 3) := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S3_HC_evalM t u v]
      have hsc : 3 * (768768000000 : ℝ) * (S3_HC_den : ℝ) = (S3_Ctot : ℝ) := by unfold S3_HC_den S3_Ctot; norm_num
      rw [← hsc]; ring
    have hmu : ((-(384384000000 : ℤ) : ℝ)) * evalM u v t (poly1DToM S3_Cb_cs) = -(S3_Ctot : ℝ) * (2 * S3_Cb u / 3) := by
      rw [← S3_Cb_evalM u v t]
      have hsc : 3 * (192192000000 : ℝ) * (S3_Cb_den : ℝ) = (S3_Ctot : ℝ) := by unfold S3_Cb_den S3_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hmv : ((-(384384000000 : ℤ) : ℝ)) * evalM u v t (swapUVM (poly1DToM S3_Cb_cs)) = -(S3_Ctot : ℝ) * (2 * S3_Cb v / 3) := by
      rw [evalM_swapUVM, ← S3_Cb_evalM v u t]
      have hsc : 3 * (192192000000 : ℝ) * (S3_Cb_den : ℝ) = (S3_Ctot : ℝ) := by unfold S3_Cb_den S3_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hmt : ((-(384384000000 : ℤ) : ℝ)) * evalM u v t (swapVTM (swapUVM (poly1DToM S3_Cb_cs))) = -(S3_Ctot : ℝ) * (2 * S3_Cb t / 3) := by
      rw [evalM_swapVTM, evalM_swapUVM, ← S3_Cb_evalM t u v]
      have hsc : 3 * (192192000000 : ℝ) * (S3_Cb_den : ℝ) = (S3_Ctot : ℝ) := by unfold S3_Cb_den S3_Ctot; norm_num
      rw [← hsc]; push_cast; ring
    have hcg'_raw : evalM u v t [⟨0, 0, 0, -(46078366400812952719613100000)⟩] = ((-(46078366400812952719613100000 : ℤ) : ℝ)) := by
      simp only [evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring
    have hcg' : evalM u v t [⟨0, 0, 0, -(46078366400812952719613100000)⟩] = -(S3_Ctot : ℝ) * S3_cg := by
      rw [hcg'_raw]; unfold S3_Ctot S3_cg; norm_num
    dsimp [S3_lhsG_qs]
    simp only [evalMM_append, evalMM_cons, evalMM_nil, add_zero, evalM_scaleM, evalMM_map_scaleM,
      evalMM_map_swapUVM, evalMM_map_swapVTM, evalMM_map_rotLeftM,
      S3_gR_base_eq, S3_R_base_eq]
    rw [hcg']
    push_cast at hmu hmv hmt ⊢
    rw [hcu, hcv, hct, hmu, hmv, hmt, S3_Ctot_eq]
    ring
  have hrhs : 0 ≤ evalMM u v t S3_rhsG_qs := by
    have ht0 : 0 ≤ ((25 : ℤ) : ℝ) * (evalM u v t S3_gG0_M * evalMM u v t S3_SG0_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gG0_nonneg) (S3_SG0_nonneg u v t))
    have ht1 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gG1_M * evalMM u v t S3_SG1_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gG1_nonneg hu_lo) (S3_SG1_nonneg u v t))
    have ht2 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gG2_M * evalMM u v t S3_SG2_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gG2_nonneg hv_lo) (S3_SG2_nonneg u v t))
    have ht3 : 0 ≤ ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gG3_M * evalMM u v t S3_SG3_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gG3_nonneg ht_lo) (S3_SG3_nonneg u v t))
    have ht4 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gG4_M * evalMM u v t S3_SG4_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gG4_nonneg hu_lt) (S3_SG4_nonneg u v t))
    have ht5 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gG5_M * evalMM u v t S3_SG5_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gG5_nonneg hv_lt) (S3_SG5_nonneg u v t))
    have ht6 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gG6_M * evalMM u v t S3_SG6_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gG6_nonneg ht_lt) (S3_SG6_nonneg u v t))
    have ht7 : 0 ≤ ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gG7_M * evalMM u v t S3_SG7_qs) :=
      mul_nonneg (by positivity) (mul_nonneg (S3_gG7_nonneg hdet) (S3_SG7_nonneg u v t))
    have hval : evalMM u v t S3_rhsG_qs = ((25 : ℤ) : ℝ) * (evalM u v t S3_gG0_M * evalMM u v t S3_SG0_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gG1_M * evalMM u v t S3_SG1_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gG2_M * evalMM u v t S3_SG2_qs) + ((45045000 : ℤ) : ℝ) * (evalM u v t S3_gG3_M * evalMM u v t S3_SG3_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gG4_M * evalMM u v t S3_SG4_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gG5_M * evalMM u v t S3_SG5_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gG6_M * evalMM u v t S3_SG6_qs) + ((2252250000 : ℤ) : ℝ) * (evalM u v t S3_gG7_M * evalMM u v t S3_SG7_qs) := by
      dsimp [S3_rhsG_qs]
      simp only [evalMM_append, evalMM_map_scaleM, evalMM_map_mulList]
    rw [hval]
    linarith only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  rw [← heq, hlhs] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs S3_Ctot_pos


private theorem S3_tri_distinct :
    (∀ y ∈ TA_set, y.1 = 0 ∧ y.2.1 = 1 ∧ y.1 ≠ y.2.1 ∧ y.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2) ∧
    (∀ y ∈ TB_set, y.1 ≠ y.2.1 ∧ y.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2) ∧
    (∀ y ∈ TG_set, y.1 ≠ y.2.1 ∧ y.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2) := by decide +kernel

lemma S3_slab_holds (X : Points 7) (hcfg : Configuration X) (hM601 : M601)
    (p q : Fin 7) (hpq : p < q)
    (hlo : (-(94 : ℝ) / 100) ≤ ⟪X p, X q⟫) (hhi : ⟪X p, X q⟫ ≤ (-(93 : ℝ) / 100))
    (hmin : ∀ i j : Fin 7, i < j → ⟪X p, X q⟫ ≤ ⟪X i, X j⟫) :
    (41 : ℝ) / 4 < Energy (dot rieszTwo) X := by
  have hb := slab_points_bounds X hcfg p q hpq (-(94 : ℝ) / 100) (-(93 : ℝ) / 100)
    (by norm_num) hlo hhi hmin
  rcases hb with ⟨hUnit, hsym, hdiag, h01, hpair, hdet⟩
  set σ := pairPerm p q
  set Y : Points 7 := X ∘ σ
  set u : Fin 7 → Fin 7 → ℝ := fun i j => ⟪Y i, Y j⟫
  have hid := m604_sum_id S3_HA S3_HB S3_HC S3_Ba S3_Cb S3_P_fn S3_R_fn
    S3_P_sym S3_R_sym u hsym hdiag S3_ca S3_cb S3_cg S3_e S3_hconst
  have htd := S3_tri_distinct
  have hdA : 0 ≤ ∑ y ∈ TA_set,
      ((S3_HA (u y.1 y.2.1) - 2 * (S3_P_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) +
        S3_P_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) + S3_P_fn (u y.1 y.2.1) (u y.1 y.2.1) 1)) / 5 +
        S3_Ba (u y.1 y.2.2) + S3_Ba (u y.2.1 y.2.2) - S3_ca -
        2 * (S3_P_fn (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) +
          S3_P_fn (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          S3_R_fn (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    refine Finset.sum_nonneg fun y hy => ?_
    rcases htd.1 y hy with ⟨h0, h1, h12, h13, h23⟩
    have huv01 : (-(94 : ℝ) / 100) ≤ u y.1 y.2.1 ∧ u y.1 y.2.1 ≤ (-(93 : ℝ) / 100) := by
      simpa [h0, h1] using h01
    have hp13 := hpair y.1 y.2.2 h13
    have hp23 := hpair y.2.1 y.2.2 h23
    exact S3_idA_nonneg huv01.1 huv01.2 hp13.1 hp13.2.le hp23.1 hp23.2.le (hdet y.1 y.2.1 y.2.2 h12 h13 h23)
  have hdB : 0 ≤ ∑ y ∈ TB_set,
      ((S3_HB (u y.1 y.2.1) - (S3_P_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) +
          S3_P_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) + S3_P_fn (u y.1 y.2.1) (u y.1 y.2.1) 1) -
          (S3_R_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) + S3_R_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) +
            S3_R_fn (u y.1 y.2.1) (u y.1 y.2.1) 1) - S3_Ba (u y.1 y.2.1)) / 4 +
        (S3_HB (u y.1 y.2.2) - (S3_P_fn 1 (u y.1 y.2.2) (u y.1 y.2.2) +
          S3_P_fn (u y.1 y.2.2) 1 (u y.1 y.2.2) + S3_P_fn (u y.1 y.2.2) (u y.1 y.2.2) 1) -
          (S3_R_fn 1 (u y.1 y.2.2) (u y.1 y.2.2) + S3_R_fn (u y.1 y.2.2) 1 (u y.1 y.2.2) +
            S3_R_fn (u y.1 y.2.2) (u y.1 y.2.2) 1) - S3_Ba (u y.1 y.2.2)) / 4 +
        S3_Cb (u y.2.1 y.2.2) - S3_cb -
        2 * (S3_P_fn (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) +
          S3_R_fn (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          S3_R_fn (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    refine Finset.sum_nonneg fun y hy => ?_
    rcases htd.2.1 y hy with ⟨h12, h13, h23⟩
    have hp12 := hpair y.1 y.2.1 h12
    have hp13 := hpair y.1 y.2.2 h13
    have hp23 := hpair y.2.1 y.2.2 h23
    exact S3_idB_nonneg hp12.1 hp12.2.le hp13.1 hp13.2.le hp23.1 hp23.2.le (hdet y.1 y.2.1 y.2.2 h12 h13 h23)
  have hdG : 0 ≤ ∑ y ∈ TG_set,
      ((S3_HC (u y.1 y.2.1) - 2 * (S3_R_fn 1 (u y.1 y.2.1) (u y.1 y.2.1) +
          S3_R_fn (u y.1 y.2.1) 1 (u y.1 y.2.1) + S3_R_fn (u y.1 y.2.1) (u y.1 y.2.1) 1) - 2 * S3_Cb (u y.1 y.2.1)) / 3 +
        (S3_HC (u y.1 y.2.2) - 2 * (S3_R_fn 1 (u y.1 y.2.2) (u y.1 y.2.2) +
          S3_R_fn (u y.1 y.2.2) 1 (u y.1 y.2.2) + S3_R_fn (u y.1 y.2.2) (u y.1 y.2.2) 1) - 2 * S3_Cb (u y.1 y.2.2)) / 3 +
        (S3_HC (u y.2.1 y.2.2) - 2 * (S3_R_fn 1 (u y.2.1 y.2.2) (u y.2.1 y.2.2) +
          S3_R_fn (u y.2.1 y.2.2) 1 (u y.2.1 y.2.2) + S3_R_fn (u y.2.1 y.2.2) (u y.2.1 y.2.2) 1) - 2 * S3_Cb (u y.2.1 y.2.2)) / 3 -
        S3_cg -
        2 * (S3_R_fn (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) +
          S3_R_fn (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          S3_R_fn (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    refine Finset.sum_nonneg fun y hy => ?_
    rcases htd.2.2 y hy with ⟨h12, h13, h23⟩
    have hp12 := hpair y.1 y.2.1 h12
    have hp13 := hpair y.1 y.2.2 h13
    have hp23 := hpair y.2.1 y.2.2 h23
    exact S3_idG_nonneg hp12.1 hp12.2.le hp13.1 hp13.2.le hp23.1 hp23.2.le (hdet y.1 y.2.1 y.2.2 h12 h13 h23)
  have hSP : 0 ≤ ∑ c ∈ ({0, 1} : Finset (Fin 7)), ∑ j : Fin 7, ∑ l : Fin 7, S3_P_fn (u c j) (u c l) (u j l) :=
    Finset.sum_nonneg fun c _ => S3_P_center_nonneg hM601 hUnit c
  have hSR : 0 ≤ ∑ c ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), ∑ j : Fin 7, ∑ l : Fin 7, S3_R_fn (u c j) (u c l) (u j l) :=
    Finset.sum_nonneg fun c _ => S3_R_center_nonneg hM601 hUnit c
  have hsum : S3_e ≤ S3_HA (u 0 1) + (∑ pq ∈ B_pairs, S3_HB (u pq.1 pq.2)) + (∑ pq ∈ G_pairs, S3_HC (u pq.1 pq.2)) := by
    linarith only [hid, hdA, hdB, hdG, hSP, hSR]
  have hegt : (41 : ℝ) / 4 < S3_e := by unfold S3_e; norm_num
  exact slab_conclude X p q (-(94 : ℝ) / 100) (-(93 : ℝ) / 100) S3_e hegt
    S3_HA S3_HB S3_HC S3_HA_le S3_HB_le S3_HC_le h01 hpair hsum

end Sphere.Work.M604
