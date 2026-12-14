import SphereTasks.Part2

namespace Sphere.Proofs
open Sphere.Tasks MeasureTheory
open scoped RealInnerProductSpace BigOperators

theorem verifiedM213 (hM203 : M203) (hM210 : M210) : M213 := by
  classical
  intro n X hn hX
  rintro ⟨a, ha, hReal⟩
  have hf : (InnerValues X).Finite :=
    (Set.finite_range (fun p : Fin n × Fin n => ⟪X p.1, X p.2⟫)).subset
      (by rintro t ⟨i,j,_,rfl⟩; exact ⟨(i,j), rfl⟩)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hp : 0 < (InnerValues X).ncard :=
    (Set.ncard_pos hf).mpr ⟨_, i, j, by change (0 : ℕ) < 1; decide, rfl⟩
  choose μ hμ hmin hs using hReal
  let ν : Measure ℝ := Measure.sum μ
  have hle (l) : μ l ≤ ν := Measure.le_sum _ _
  have hν : PosMeasure ν := by
    refine ⟨?_, ?_, ?_⟩
    · intro hz
      let l : Fin (InnerValues X).ncard := ⟨0, hp⟩
      exact (hμ l).1 (le_antisymm (hz ▸ hle l) bot_le)
    · rw [show ν (Set.Iic 0) = ∑' l, μ l (Set.Iic 0) from
        Measure.sum_apply _ measurableSet_Iic]
      simp [(hμ _).2.1]
    · intro t ht
      unfold ν
      rw [Measure.sum_fintype]
      generalize (Finset.univ : Finset (Fin (InnerValues X).ncard)) = S
      induction S using Finset.induction_on with
      | empty => simp
      | insert l S hl ih =>
        rw [Finset.sum_insert hl]
        exact ((hμ l).2.2 t ht).add_measure ih
  have hnodes : AtLeastNodes ν (InnerValues X).ncard := by
    refine ⟨a, ha, fun l => ⟨(hs l).1, ?_⟩⟩
    intro r hr hz
    exact (hs l).2 r hr (le_antisymm (hz ▸ Measure.le_iff'.mp (hle l) _) bot_le)
  have hclosed : ClosedMin ν X := by
    refine ⟨hX.2, fun Y hY => ?_⟩
    unfold Extended ν
    simp only [lintegral_sum_measure]
    exact tsum_le_tsum fun l =>
      (((hM203 n hn (μ l) (hμ l)).2 X hX).2.mpr (hmin l)).2 Y hY
  obtain ⟨k,w,b,hw,_,hk,hcomp⟩ := hM210 n X ν hn hX hν
  cases hk hnodes
  · exact ⟨w,b,hw,hX,fun Y hY => (hcomp Y hY.2).1 (hclosed.2 Y hY.2)⟩
end Sphere.Proofs
