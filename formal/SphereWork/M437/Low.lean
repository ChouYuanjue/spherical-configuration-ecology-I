import SphereTasks.Part1B
import SphereTasks.Part4

noncomputable section
namespace Sphere.Proofs.M437Low
open Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

/- The first three moment and fixed-competitor comparison also benefitted
   from the independent M440 collaborator's low-degree draft. -/
/-- For a three-design, the first, second and third moment remainders
are separately minimal. -/
lemma moments_min (h121 : M121) (h122 : M122) {Y X : Points 8}
    (hy : Configuration Y) (hd : Design3 Y) (hx : Configuration X) :
    moment Y 1 ≤ moment X 1 ∧ moment Y 2 ≤ moment X 2 ∧ moment Y 3 ≤ moment X 3 := by
  obtain ⟨hy1,hy2⟩ := h122 8 Y hy.2
  obtain ⟨hx1,hx2⟩ := h122 8 X hx.2
  have heY : frameError Y = 0 := by unfold frameError; simp [hd.1.2]
  have heX : 0 ≤ frameError X := by unfold frameError; positivity
  have hm1 : moment Y 1 ≤ moment X 1 := by
    rw [hd.1.1, norm_zero] at hy1
    linarith [sq_nonneg ‖∑ i, X i‖]
  have hm2 : moment Y 2 ≤ moment X 2 := by
    rw [heY] at hy2
    linarith
  have htY : tensorSq Y 3 = 0 := by
    unfold tensorSq
    simp [Fin.prod_univ_three,hd.2]
  have htX : 0 ≤ tensorSq X 3 := by unfold tensorSq; positivity
  have hm3 : moment Y 3 ≤ moment X 3 := by
    linarith [h121 8 3 Y hy.2,h121 8 3 X hx.2]
  exact ⟨hm1,hm2,hm3⟩

private lemma shift_zero {n : ℕ} (X Y : Points n) : shiftSum X 0 = shiftSum Y 0 := by
  simp [shiftSum,Energy,dot]

private lemma shift_one {n : ℕ} (X : Points n) : shiftSum X 1 = shiftSum X 0 + moment X 1 := by
  simp [shiftSum,moment,Energy,dot,Finset.sum_add_distrib]

private lemma shift_two {n : ℕ} (X : Points n) :
    shiftSum X 2 = shiftSum X 0 + 2*moment X 1 + moment X 2 := by
  have h (t : ℝ) : (1+t)^2 = 1+2*t+t^2 := by ring
  unfold shiftSum moment Energy dot
  simp_rw [h,Finset.sum_add_distrib,pow_zero,pow_one,Finset.mul_sum]

private lemma shift_three {n : ℕ} (X : Points n) :
    shiftSum X 3 = shiftSum X 0 + 3*moment X 1+3*moment X 2+moment X 3 := by
  have h (t : ℝ) : (1+t)^3 = 1+3*t+3*t^2+t^3 := by ring
  unfold shiftSum moment Energy dot
  simp_rw [h,Finset.sum_add_distrib,pow_zero,pow_one,Finset.mul_sum]

lemma shift_low {Y X : Points 8}
    (hm : moment Y 1 ≤ moment X 1 ∧ moment Y 2 ≤ moment X 2 ∧ moment Y 3 ≤ moment X 3)
    (k : ℕ) (hk : 0 < k) (hk' : k < 4) : shiftSum Y k ≤ shiftSum X k := by
  obtain ⟨h1,h2,h3⟩ := hm
  have h : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl
  · simp only [shift_one,shift_zero Y X]; linarith
  · simp only [shift_two,shift_zero Y X]; linarith
  · simp only [shift_three,shift_zero Y X]; linarith

lemma not_realizable_of_shift (h402 : M402) {X Y : Points 8}
    (hX : Configuration X) (hY : Configuration Y)
    (h : ∀ k : ℕ, 0 < k → shiftSum Y k ≤ shiftSum X k)
    (h4 : shiftSum Y 4 < shiftSum X 4) : ¬Realizable X := by
  have ht : Tangent X (0 : Points 8) := by
    intro i
    simp
  have he (k : ℕ) :
      combinedTest X (0 : Points 8) (fun _ : Fin 1 => Y) (fun _ => 1) k =
        (shiftSum X (k+1) - shiftSum Y (k+1)) / ((k : ℝ)+1) := by
    simp [combinedTest,edgePowerD,edgeD,Fin.sum_univ_one]
  refine h402 8 1 X 0 (fun _ => Y) (fun _ => 1) hX ht (fun _ => ⟨hY,by norm_num⟩)
    (fun k => ?_) ⟨3,?_⟩
  · rw [he k]
    exact div_nonneg (sub_nonneg.mpr (h (k+1) (Nat.succ_pos k))) (by positivity)
  · rw [he 3]
    exact div_pos (sub_pos.mpr h4) (by positivity)

end Sphere.Proofs.M437Low
