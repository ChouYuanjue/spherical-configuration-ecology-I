import SphereTasks.Part1B

open scoped BigOperators RealInnerProductSpace
open Sphere Sphere.Tasks
namespace Sphere.Proofs

private def det3 (a b x : E) : ℝ :=
  (a 0*b 1-a 1*b 0)*x 2 + (a 1*b 2-a 2*b 1)*x 0 + (a 2*b 0-a 0*b 2)*x 1

private lemma gram_identity (a b x y : E) :
    (⟪a,a⟫ * ⟪b,b⟫ - ⟪a,b⟫^2) * ⟪x,y⟫ -
      (⟪b,b⟫ * ⟪a,x⟫ * ⟪a,y⟫ + ⟪a,a⟫ * ⟪b,x⟫ * ⟪b,y⟫ -
        ⟪a,b⟫ * (⟪a,x⟫ * ⟪b,y⟫ + ⟪b,x⟫ * ⟪a,y⟫)) = det3 a b x * det3 a b y := by
  simp [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three]
  ring

theorem verifiedM132 : M132 := by
  classical
  intro n X a b hX ha hb hab
  have haa : (⟪a,a⟫ : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : (⟪b,b⟫ : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hxx (i : Fin n) : (⟪X i,X i⟫ : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, hX i]
    norm_num
  let D : ℝ := 1 - (⟪a,b⟫ : ℝ)^2
  let R : Fin n → ℝ := fun i => D - twoProjection a b (X i) (X i)
  have hid (i j : Fin n) : D * ⟪X i,X j⟫ - twoProjection a b (X i) (X j) = det3 a b (X i) * det3 a b (X j) := by
    have hh := gram_identity a b (X i) (X j)
    rw [haa, hbb] at hh
    simpa [D, twoProjection] using hh
  have hR (i : Fin n) : R i = (det3 a b (X i))^2 := by
    have hh := hid i i
    rw [hxx] at hh
    dsimp [R]
    nlinarith
  let s : Vec n := fun i => if 0 ≤ det3 a b (X i) then 1 else -1
  have hs (i : Fin n) : Sign (s i) ∧ s i * |det3 a b (X i)| = det3 a b (X i) := by
    dsimp [s, Sign]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · have hh : det3 a b (X i) ≤ 0 := le_of_not_ge h
      simp [abs_of_nonpos hh]
  refine ⟨s, ?_, ?_⟩
  · intro i
    refine ⟨(hs i).1, ?_⟩
    change 0 ≤ R i
    rw [hR]
    exact sq_nonneg _
  · intro i j
    change D * ⟪X i,X j⟫ = twoProjection a b (X i) (X j) + s i * s j * Real.sqrt (R i * R j)
    rw [hR, hR, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
    have hi := (hs i).2
    have hj := (hs j).2
    have hh := hid i j
    have hm : (s i * |det3 a b (X i)|) * (s j * |det3 a b (X j)|) = det3 a b (X i) * det3 a b (X j) := by rw [hi, hj]
    nlinarith [hm]

end Sphere.Proofs
