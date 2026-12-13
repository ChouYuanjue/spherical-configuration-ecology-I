import SphereTasks.Part8C

namespace Sphere.Proofs
open Sphere.Tasks

set_option maxHeartbeats 8000000 in
theorem verifiedM868 : M868 := by
  have root_nonneg : 0 ≤ Real.sqrt (9223 / 120000 : ℝ) := Real.sqrt_nonneg _
  have root_sq : (Real.sqrt (9223 / 120000 : ℝ)) ^ 2 = 9223 / 120000 := by
    rw [Real.sq_sqrt (by norm_num)]
  have root_low : (0.27 : ℝ) < Real.sqrt (9223 / 120000 : ℝ) := by nlinarith
  have root_high : Real.sqrt (9223 / 120000 : ℝ) < 0.28 := by nlinarith

  classical
  rw [Real.sqrt_div (by norm_num)] at root_sq root_low root_high root_nonneg
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pairTable, rowOfEight]
    all_goals try constructor
    all_goals try (rw [abs_le]; constructor)
    all_goals linarith
  constructor
  · intro i
    fin_cases i <;>
      norm_num [pairTable, rowOfEight, Fin.sum_univ_succ]
    all_goals constructor
    all_goals try nlinarith
    all_goals constructor
    all_goals try nlinarith
    · have hset : {j : Fin 8 | pairTable 0 j = 0.3} = {5, 6, 7} := by
        ext j
        fin_cases j <;> norm_num [pairTable, rowOfEight, Set.mem_insert_iff, Set.mem_singleton_iff] <;> linarith
      norm_num [pairTable, rowOfEight] at hset
      rw [hset]
      simp
    · have hset : {j : Fin 8 | pairTable 1 j = 0.3} = {4, 6, 7} := by
        ext j
        fin_cases j <;> norm_num [pairTable, rowOfEight, Set.mem_insert_iff, Set.mem_singleton_iff] <;> linarith
      norm_num [pairTable, rowOfEight] at hset
      rw [hset]
      simp
    · have hset : {j : Fin 8 | pairTable 2 j = 0.3} = {4, 5, 7} := by
        ext j
        fin_cases j <;> norm_num [pairTable, rowOfEight, Set.mem_insert_iff, Set.mem_singleton_iff] <;> linarith
      norm_num [pairTable, rowOfEight] at hset
      rw [hset]
      simp
    · have hset : {j : Fin 8 | pairTable 3 j = 0.3} = {4, 5, 6} := by
        ext j
        fin_cases j <;> norm_num [pairTable, rowOfEight, Set.mem_insert_iff, Set.mem_singleton_iff] <;> linarith
      norm_num [pairTable, rowOfEight] at hset
      rw [hset]
      simp
    · have hset : {j : Fin 8 | pairTable 4 j = 0.3} = {1, 2, 3} := by
        ext j
        fin_cases j <;> norm_num [pairTable, rowOfEight, Set.mem_insert_iff, Set.mem_singleton_iff] <;> linarith
      norm_num [pairTable, rowOfEight] at hset
      rw [hset]
      simp
    · have hset : {j : Fin 8 | pairTable 5 j = 0.3} = {0, 2, 3} := by
        ext j
        fin_cases j <;> norm_num [pairTable, rowOfEight, Set.mem_insert_iff, Set.mem_singleton_iff] <;> linarith
      norm_num [pairTable, rowOfEight] at hset
      rw [hset]
      simp
    · have hset : {j : Fin 8 | pairTable 6 j = 0.3} = {0, 1, 3} := by
        ext j
        fin_cases j <;> norm_num [pairTable, rowOfEight, Set.mem_insert_iff, Set.mem_singleton_iff] <;> linarith
      norm_num [pairTable, rowOfEight] at hset
      rw [hset]
      simp
    · have hset : {j : Fin 8 | pairTable 7 j = 0.3} = {0, 1, 2} := by
        ext j
        fin_cases j <;> norm_num [pairTable, rowOfEight, Set.mem_insert_iff, Set.mem_singleton_iff] <;> linarith
      norm_num [pairTable, rowOfEight] at hset
      rw [hset]
      simp
  · simp only [Finset.sum_filter]
    norm_num [pairTable, rowOfEight, Fin.sum_univ_succ]
    nlinarith

end Sphere.Proofs
