import SphereTasks.Part4
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
namespace M410Work

variable {n : ℕ}

/-- The first entry of the profile forbids a repeated label at one point. -/
private lemma separate {X : Points n} (hX : UnitPoints X) (hp : profileOK X) :
    Configuration X := by
  have step (i j : Fin n) (hij : i < j) : X i ≠ X j := by
    intro e
    have hb := hp.1 0 {(i,j)} rfl (by simpa using hij)
    by_cases hn : n = 7 <;> norm_num [hn,dGram,e,hX j] at hb
  refine ⟨?_,hX⟩
  intro i j h
  rcases lt_trichotomy i j with a | a | a
  · exact (step i j a h).elim
  · exact a
  · exact (step j i a h.symm).elim

/-- For this comparison the series really is given on the closed interval;
    in particular a diagonal collision in X does not invalidate the sum. -/
private lemma compare {f : ℝ → ℝ} (hs : positiveShift f (Set.Icc (-1) 1))
    {X Y : Points n} (hx : UnitPoints X) (hy : UnitPoints Y) (hw : winsPowers X Y) :
    Energy (dot f) Y < Energy (dot f) X := by
  obtain ⟨c,hc,hsum⟩ := hs
  have series (Z : Points n) (hz : UnitPoints Z) :
      HasSum (fun k => c k * shiftSum Z k) (Energy (dot f) Z) := by
    simp only [shiftSum,Energy,dot,Finset.mul_sum]
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j _
    apply hsum
    exact abs_le.mp (by simpa [hz i,hz j] using abs_real_inner_le_norm (Z i) (Z j))
  obtain ⟨hle,k,hk,hlt⟩ := hw
  have nonneg (j : ℕ) : 0 ≤ c j * shiftSum X j - c j * shiftSum Y j := by
    by_cases h : j = 0
    · simp [h,shiftSum,Energy,dot]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hle j) (hc j (Nat.pos_of_ne_zero h)).le)
  have h := sum_le_hasSum {k} (fun j _ => nonneg j) ((series X hx).sub (series Y hy))
  rw [Finset.sum_singleton] at h
  exact sub_pos.mp ((sub_pos.mpr (mul_lt_mul_of_pos_left hlt (hc k hk))).trans_le h)

private lemma exclude (hM402 : M402) {X Y : Points n}
    (hx : Configuration X) (hy : Configuration Y) (hw : winsPowers X Y) :
    ¬ Realizable X := by
  apply hM402 n 1 X 0 (fun _ => Y) (fun _ => 1) hx
    (by intro i; simp) (fun _ => ⟨hy,zero_le_one⟩)
  · intro k
    simp only [combinedTest,edgePowerD,edgeD,Pi.zero_apply,inner_zero_left,inner_zero_right,
      add_zero,mul_zero,Finset.sum_const_zero,Fin.sum_univ_one,one_mul,zero_add]
    exact div_nonneg (sub_nonneg.mpr (hw.1 _)) (by positivity)
  · obtain ⟨k,hk,hlt⟩ := hw.2
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨k,?_⟩
      simp only [combinedTest,edgePowerD,edgeD,Pi.zero_apply,inner_zero_left,inner_zero_right,
        add_zero,mul_zero,Finset.sum_const_zero,Fin.sum_univ_one,one_mul,zero_add]
      exact div_pos (sub_pos.mpr hlt) (by positivity)

end M410Work

open M410Work

theorem verifiedM410 (hM401 : M401) (hM402 : M402) (hM405 : M405) (hM409 : M409) : M410 := by
  -- M402 already incorporates the open-interval expansion from M401.
  intro n hn X
  obtain ⟨Y,hy,H⟩ : ∃ Y : Points n, UnitPoints Y ∧
      ∀ Z : Points n, UnitPoints Z → ¬profileOK Z → winsPowers Z Y := by
    rcases hn with rfl | rfl
    · exact ⟨ring7,hM405.1.1,hM409.1⟩
    · exact ⟨qEight,hM405.2.1.2,hM409.2⟩
  -- Apply the comparison table to its own reference to obtain separation.
  have hy' : Configuration Y := by
    apply separate hy
    by_contra bad
    obtain ⟨k,_,hk⟩ := (H Y hy bad).2
    exact lt_irrefl _ hk
  constructor
  · intro h
    obtain ⟨V,hV,hmin⟩ := h
    by_contra bad
    exact exclude hM402 hmin.1 hy' (H X hmin.1.2 bad) ⟨V,hV,hmin⟩
  · intro f hf hx hmin
    have hp : profileOK X := by
      by_contra bad
      exact (compare hf hx hy (H X hx bad)).not_ge (hmin Y hy)
    exact ⟨hp,separate hx hp⟩

end Sphere.Proofs
