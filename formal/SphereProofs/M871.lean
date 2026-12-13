import SphereTasks.Part8C

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private theorem inner_coords (x y : E) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem centered_row (X : Points 8) (hc : Centered X) (i : Fin 8) :
    ∑ j : Fin 8, ⟪X i, X j⟫ = 0 := by
  rw [← inner_sum, hc, inner_zero_right]

private theorem reference_height_products :
    let A : ℝ := (73 + Real.sqrt 1729) / 200
    let B : ℝ := (73 - Real.sqrt 1729) / 200
    A + B = 73/100 ∧ A * B = 9/100 ∧ (1-A) * (1-B) = 36/100 := by
  dsimp
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1729)
  constructor
  · ring
  constructor <;> nlinarith only [h]

private theorem sqrt_product {a b q : ℝ}
    (ha : 0 ≤ a) (hq : 0 ≤ q) (h : a * b = q ^ 2) :
    Real.sqrt a * Real.sqrt b = q := by
  rw [← Real.sqrt_mul ha, h, Real.sqrt_sq hq]

private theorem reference_norm (i : Fin 8) : ‖cReference i‖ = 1 := by
  let A : ℝ := (73 + Real.sqrt 1729) / 200
  let B : ℝ := (73 - Real.sqrt 1729) / 200
  have hr : Real.sqrt 1729 < 42 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; linarith [Real.sqrt_nonneg 1729]
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hAc : 0 ≤ 1 - A := by dsimp [A]; linarith
  have hBc : 0 ≤ 1 - B := by dsimp [B]; linarith [Real.sqrt_nonneg 1729]
  have hs : (Real.sqrt A)^2 = A := Real.sq_sqrt hA
  have ht : (Real.sqrt B)^2 = B := Real.sq_sqrt hB
  have hu : (Real.sqrt (1 - A))^2 = 1 - A := Real.sq_sqrt hAc
  have hv : (Real.sqrt (1 - B))^2 = 1 - B := Real.sq_sqrt hBc
  have he : ⟪cReference i, cReference i⟫ = 1 := by
    rw [inner_coords]
    fin_cases i <;>
      simp [cReference, xyz, -Real.sqrt_div, -Real.sqrt_div'] <;>
      dsimp [A, B] at hs ht hu hv <;>
      nlinarith only [hs, ht, hu, hv]
  rw [real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (cReference i)]

set_option maxHeartbeats 2000000 in
private theorem reference_max : MaxLe cReference 0.3 := by
  let A : ℝ := (73 + Real.sqrt 1729) / 200
  let B : ℝ := (73 - Real.sqrt 1729) / 200
  have hr : Real.sqrt 1729 < 42 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; linarith [Real.sqrt_nonneg 1729]
  have hAc : 0 ≤ 1 - A := by dsimp [A]; linarith
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hBc : 0 ≤ 1 - B := by dsimp [B]; linarith [Real.sqrt_nonneg 1729]
  have hs := Real.sq_sqrt hA
  have ht := Real.sq_sqrt hB
  have hu := Real.sq_sqrt hAc
  have hv := Real.sq_sqrt hBc
  obtain ⟨_, hAB, hABc⟩ := reference_height_products
  have hst : Real.sqrt A * Real.sqrt B = 3/10 :=
    sqrt_product hA (by norm_num) (by rw [show A * B = 9/100 from hAB]; norm_num)
  have huv : Real.sqrt (1-A) * Real.sqrt (1-B) = 3/5 :=
    sqrt_product hAc (by norm_num) (by rw [show (1-A) * (1-B) = 36/100 from hABc]; norm_num)
  have hAupper : A ≤ 13/20 := by dsimp [A]; linarith
  have hBupper : B ≤ 13/20 := by dsimp [B]; linarith [Real.sqrt_nonneg 1729]
  intro i j hij
  rw [inner_coords]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
    simp [cReference, xyz, -Real.sqrt_div, -Real.sqrt_div'] <;>
    dsimp [A, B] at hs ht hu hv hst huv hAupper hBupper hA hB <;>
    nlinarith only [hs, ht, hu, hv, hst, huv, hAupper, hBupper, hA, hB]

private theorem reference_centered : Centered cReference := by
  unfold Centered
  ext k
  fin_cases k <;>
    simp [Fin.sum_univ_succ, cReference, xyz, PiLp.add_apply]; ring

set_option maxHeartbeats 4000000 in
private theorem reference_moment : moment cReference 2 = 16787/2500 := by
  let A : ℝ := (73 + Real.sqrt 1729) / 200
  let B : ℝ := (73 - Real.sqrt 1729) / 200
  have hr : Real.sqrt 1729 < 42 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; linarith [Real.sqrt_nonneg 1729]
  have hAc : 0 ≤ 1 - A := by dsimp [A]; linarith
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hBc : 0 ≤ 1 - B := by dsimp [B]; linarith [Real.sqrt_nonneg 1729]
  have hs := Real.sq_sqrt hA
  have ht := Real.sq_sqrt hB
  have hu := Real.sq_sqrt hAc
  have hv := Real.sq_sqrt hBc
  obtain ⟨hSum, hAB, hABc⟩ := reference_height_products
  have hst : Real.sqrt A * Real.sqrt B = 3/10 :=
    sqrt_product hA (by norm_num) (by rw [show A * B = 9/100 from hAB]; norm_num)
  have huv : Real.sqrt (1-A) * Real.sqrt (1-B) = 3/5 :=
    sqrt_product hAc (by norm_num) (by rw [show (1-A) * (1-B) = 36/100 from hABc]; norm_num)
  let s := Real.sqrt A
  let t := Real.sqrt B
  let u := Real.sqrt (1-A)
  let v := Real.sqrt (1-B)
  have hformula : moment cReference 2 =
      2 * (s^2-u^2)^2 + 2 * (t^2-v^2)^2 + 4 * (s^2)^2 + 4 * (t^2)^2 +
        8 * (s*t)^2 + 4 * (u*v-s*t)^2 + 4 * (u*v+s*t)^2 := by
    change moment (![xyz u 0 s, xyz (-u) 0 s, xyz 0 v t, xyz 0 (-v) t,
      xyz 0 u (-s), xyz 0 (-u) (-s), xyz v 0 (-t), xyz (-v) 0 (-t)]) 2 = _
    simp only [moment, Energy, dot, Finset.sum_filter, inner_coords]
    simp [Fin.sum_univ_succ, Fin.lt_def, -Fin.val_fin_lt, xyz]
    ring
  rw [hformula]
  change s^2 = A at hs
  change t^2 = B at ht
  change u^2 = 1-A at hu
  change v^2 = 1-B at hv
  change s*t = 3/10 at hst
  change u*v = 3/5 at huv
  rw [hs, ht, hu, hv, hst, huv]
  change A+B = 73/100 at hSum
  change A*B = 9/100 at hAB
  have hSquares : A^2 + B^2 = (73/100)^2 - 2*(9/100) := by
    calc
      _ = (A+B)^2 - 2*(A*B) := by ring
      _ = _ := by rw [hSum, hAB]
  nlinarith only [hSquares, hSum]

private theorem reference_configuration : Configuration cReference := by
  refine ⟨?_, reference_norm⟩
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · have h := reference_max i j hij
    rw [← he, real_inner_self_eq_norm_sq, reference_norm] at h
    norm_num at h
  · exact hij
  · have h := reference_max j i hij
    rw [he, real_inner_self_eq_norm_sq, reference_norm] at h
    norm_num at h

private theorem centered_edge (X : Points 8) (hc : Centered X)
    (hX : Configuration X) (i j : Fin 8) :
    (∑ k : Fin 8, ⟪X i, X k⟫) + (∑ k : Fin 8, ⟪X j, X k⟫) -
      ⟪X i, X i⟫ - ⟪X j, X j⟫ - 2 * ⟪X i, X j⟫ =
      -2 * (1 + ⟪X i, X j⟫) := by
  rw [centered_row X hc i, centered_row X hc j,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hX.2 i, hX.2 j]
  ring

set_option maxHeartbeats 8000000 in
private theorem centered_triangles (X : Points 8) (d : ℕ)
    (hX : Configuration X) (hc : Centered X) :
    cTriangles (cCentered d) X = 0 := by
  have hrearrange : cTriangles (cCentered d) X =
      ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ⟪X i, X j⟫ ^ d *
          ((∑ k : Fin 8, ⟪X i, X k⟫) + (∑ k : Fin 8, ⟪X j, X k⟫) -
            ⟪X i, X i⟫ - ⟪X j, X j⟫ - 2 * ⟪X i, X j⟫ +
            2 * (1 + ⟪X i, X j⟫)) := by
    simp only [cTriangles, cCentered, Finset.sum_filter]
    simp [Fin.sum_univ_succ, Fin.lt_def, -Fin.val_fin_lt, real_inner_comm]
    ring
  rw [hrearrange]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [centered_edge X hc hX]
  ring

theorem verifiedM871 : M871 :=
  ⟨reference_configuration, reference_centered, reference_max, reference_moment,
    centered_triangles⟩

end Sphere.Proofs
