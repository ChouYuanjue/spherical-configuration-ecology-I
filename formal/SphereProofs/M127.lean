import SphereTasks.Part1B

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open MeasureTheory
namespace Sphere.Proofs
open Sphere.Tasks

namespace M127Aux

variable {n : ℕ}

private lemma sum_lt_swap {m : ℕ} (g : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (fun b => b < a), g a b) =
    (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (fun b => a < b), g b a) := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]

private lemma sum_erase_split {m : ℕ} (a : Fin m) (h : Fin m → ℝ) :
    ∑ b ∈ Finset.univ.erase a, h b =
      (∑ b ∈ Finset.univ.filter (fun b => a < b), h b) +
      (∑ b ∈ Finset.univ.filter (fun b => b < a), h b) := by
  rw [← Finset.sum_union]
  · congr 1
    ext b
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hb, _⟩
      rcases lt_or_gt_of_ne hb with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    · rintro (h1 | h1)
      · exact ⟨ne_of_gt h1, trivial⟩
      · exact ⟨ne_of_lt h1, trivial⟩
  · rw [Finset.disjoint_left]
    intro b hb1 hb2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
    exact absurd hb1 (not_lt.mpr hb2.le)

private lemma secondVar_normal_eq_sum {m : ℕ} (f : ℝ → ℝ) (X : Points m) (c : Fin m → ℝ) (u : E)
    (hu : ‖u‖ = 1) (horth : ∀ i, ⟪u, X i⟫ = 0) :
    secondVar f X (fun i => c i • u) =
      ∑ i : Fin m, ∑ j : Fin m, c i * (vStress f X) i j * c j := by
  have horth' : ∀ i : Fin m, ⟪X i, u⟫ = 0 := by
    intro i; rw [real_inner_comm]; exact horth i
  have hedge : ∀ i j : Fin m, edgeD X (fun i => c i • u) i j = 0 := by
    intro i j
    simp only [edgeD, inner_smul_left, inner_smul_right, horth j, horth' i, mul_zero, add_zero]
  have hnorm : ∀ i : Fin m, ‖c i • u‖ ^ 2 = (c i)^2 := by
    intro i
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  have hinner : ∀ i j : Fin m, ⟪c i • u, c j • u⟫ = c i * c j := by
    intro i j
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    simp
  rw [secondVar]
  simp only [hedge, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    hnorm, hinner]
  -- Expand RHS row by row.
  have hrow : ∀ i : Fin m,
      (∑ j : Fin m, c i * vStress f X i j * c j) =
        - (∑ j ∈ Finset.univ.erase i,
            c i ^ 2 * (deriv f ⟪X i, X j⟫ * ⟪X i, X j⟫)) +
          (∑ j ∈ Finset.univ.erase i, c i * deriv f ⟪X i, X j⟫ * c j) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => c i * vStress f X i j * c j) (Finset.mem_univ i)]
    have hdiag : c i * vStress f X i i * c i =
        - (∑ j ∈ Finset.univ.erase i,
            c i ^ 2 * (deriv f ⟪X i, X j⟫ * ⟪X i, X j⟫)) := by
      simp only [vStress, Matrix.of_apply, ite_true]
      rw [show (c i * -∑ l ∈ Finset.univ.erase i,
          deriv f ⟪X i, X l⟫ * ⟪X i, X l⟫) * c i =
          -((c i * c i) * ∑ l ∈ Finset.univ.erase i,
            deriv f ⟪X i, X l⟫ * ⟪X i, X l⟫) by ring]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hother : (∑ j ∈ Finset.univ.erase i, c i * vStress f X i j * c j) =
        (∑ j ∈ Finset.univ.erase i, c i * deriv f ⟪X i, X j⟫ * c j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hne : i ≠ j := fun h => (Finset.mem_erase.mp hj).1 h.symm
      simp [vStress, Matrix.of_apply, hne]
    rw [hdiag, hother]
  rw [show (∑ i : Fin m, ∑ j : Fin m, c i * vStress f X i j * c j) =
      ∑ i : Fin m, (- (∑ j ∈ Finset.univ.erase i,
            c i ^ 2 * (deriv f ⟪X i, X j⟫ * ⟪X i, X j⟫)) +
          (∑ j ∈ Finset.univ.erase i, c i * deriv f ⟪X i, X j⟫ * c j)) from
      Finset.sum_congr rfl (fun i _ => hrow i)]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  -- Now compare A and B sums.
  have hBswap : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => j < i),
        c i * deriv f ⟪X i, X j⟫ * c j) =
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        c i * deriv f ⟪X i, X j⟫ * c j) := by
    rw [sum_lt_swap (fun a b => c a * deriv f ⟪X a, X b⟫ * c b)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (X j) (X i)]
    ring
  have hB : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        c i * deriv f ⟪X i, X j⟫ * c j) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        2 * (deriv f ⟪X i, X j⟫ * (c i * c j)) := by
    rw [show (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          c i * deriv f ⟪X i, X j⟫ * c j) =
        ∑ i : Fin m, ((∑ j ∈ Finset.univ.filter (fun j => i < j),
            c i * deriv f ⟪X i, X j⟫ * c j) +
          (∑ j ∈ Finset.univ.filter (fun j => j < i),
            c i * deriv f ⟪X i, X j⟫ * c j)) from
        Finset.sum_congr rfl (fun i _ => sum_erase_split i _)]
    rw [Finset.sum_add_distrib, hBswap]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hAswap : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => j < i),
        c i ^ 2 * (deriv f ⟪X i, X j⟫ * ⟪X i, X j⟫)) =
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        c j ^ 2 * (deriv f ⟪X i, X j⟫ * ⟪X i, X j⟫)) := by
    rw [sum_lt_swap (fun a b => c a ^ 2 * (deriv f ⟪X a, X b⟫ * ⟪X a, X b⟫))]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (X j) (X i)]
  have hA : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        c i ^ 2 * (deriv f ⟪X i, X j⟫ * ⟪X i, X j⟫)) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f ⟪X i, X j⟫ * ⟪X i, X j⟫ * (c i ^ 2 + c j ^ 2) := by
    rw [show (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          c i ^ 2 * (deriv f ⟪X i, X j⟫ * ⟪X i, X j⟫)) =
        ∑ i : Fin m, ((∑ j ∈ Finset.univ.filter (fun j => i < j),
            c i ^ 2 * (deriv f ⟪X i, X j⟫ * ⟪X i, X j⟫)) +
          (∑ j ∈ Finset.univ.filter (fun j => j < i),
            c i ^ 2 * (deriv f ⟪X i, X j⟫ * ⟪X i, X j⟫))) from
        Finset.sum_congr rfl (fun i _ => sum_erase_split i _)]
    rw [Finset.sum_add_distrib, hAswap]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hB, hA]
  rw [show -(∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f ⟪X i, X j⟫ * ⟪X i, X j⟫ * (c i ^ 2 + c j ^ 2)) +
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        2 * (deriv f ⟪X i, X j⟫ * (c i * c j))) =
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        2 * (deriv f ⟪X i, X j⟫ * (c i * c j))) -
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f ⟪X i, X j⟫ * ⟪X i, X j⟫ * (c i ^ 2 + c j ^ 2)) by ring]
  simp_rw [mul_sub]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring


private lemma vStress_isHermitian {m : ℕ} (f : ℝ → ℝ) (X : Points m) :
    (vStress f X).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial]
  by_cases h : i = j
  · subst h
    simp [vStress, Matrix.of_apply]
  · have hji : j ≠ i := Ne.symm h
    have hinner : ⟪X j, X i⟫ = ⟪X i, X j⟫ := (real_inner_comm (X j) (X i)).symm
    simp [vStress, Matrix.of_apply, h, hji, hinner]

private lemma quadratic_nonneg {m : ℕ} {f : ℝ → ℝ} {X : Points m}
    (hsecond : ∀ v, Tangent X v → 0 ≤ secondVar f X v)
    (c : Fin m → ℝ) (u : E) (hu : ‖u‖ = 1) (horth : ∀ i, ⟪u, X i⟫ = 0) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * (vStress f X) i j * c j := by
  have htan : Tangent X (fun i => c i • u) := by
    intro i
    rw [inner_smul_right]
    have h : ⟪X i, u⟫ = 0 := by rw [real_inner_comm]; exact horth i
    rw [h, mul_zero]
  have h := hsecond (fun i => c i • u) htan
  rwa [secondVar_normal_eq_sum f X c u hu horth] at h

private lemma vStress_mul_vGram_eq_zero {m : ℕ} {f : ℝ → ℝ} {X : Points m}
    (hforce : ∀ i, ∑ j ∈ Finset.univ.erase i,
      deriv f ⟪X i, X j⟫ • (X j - ⟪X i, X j⟫ • X i) = 0) :
    vStress f X * vGram X = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.zero_apply]
  have hj : X j = X j := rfl
  have h : (∑ l ∈ Finset.univ.erase i,
      deriv f ⟪X i, X l⟫ * (⟪X l, X j⟫ - ⟪X i, X l⟫ * ⟪X i, X j⟫)) = 0 := by
    have hf := congrArg (fun w : E => ⟪w, X j⟫) (hforce i)
    rw [inner_zero_left] at hf
    rw [sum_inner] at hf
    rw [← hf]
    apply Finset.sum_congr rfl
    intro l hl
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  have hdiag : ∑ k : Fin m, (vStress f X) i k * (vGram X) k j =
      (∑ l ∈ Finset.univ.erase i,
        deriv f ⟪X i, X l⟫ * (⟪X l, X j⟫ - ⟪X i, X l⟫ * ⟪X i, X j⟫)) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun k => (vStress f X) i k * (vGram X) k j) (Finset.mem_univ i)]
    have hdiagterm : (vStress f X) i i * (vGram X) i j =
        -(∑ l ∈ Finset.univ.erase i,
          deriv f ⟪X i, X l⟫ * ⟪X i, X l⟫) * ⟪X i, X j⟫ := by
      simp [vStress, vGram, Matrix.of_apply]
    have hother : (∑ k ∈ Finset.univ.erase i,
        (vStress f X) i k * (vGram X) k j) =
        (∑ l ∈ Finset.univ.erase i,
          deriv f ⟪X i, X l⟫ * ⟪X l, X j⟫) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hne : i ≠ k := fun h' => (Finset.mem_erase.mp hk).1 h'.symm
      simp [vStress, vGram, Matrix.of_apply, hne]
    have hsplit : (∑ l ∈ Finset.univ.erase i,
        deriv f ⟪X i, X l⟫ * (⟪X l, X j⟫ - ⟪X i, X l⟫ * ⟪X i, X j⟫)) =
        (∑ l ∈ Finset.univ.erase i, deriv f ⟪X i, X l⟫ * ⟪X l, X j⟫) -
        (∑ l ∈ Finset.univ.erase i, deriv f ⟪X i, X l⟫ * ⟪X i, X l⟫) * ⟪X i, X j⟫ := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hdiagterm, hother, hsplit]
    ring
  rw [hdiag]
  exact h

end M127Aux

theorem verifiedM127 (hM126 : M126) : M127 := by
  intro n f X hf hmin hnotfull
  have h126 := hM126 n f X hf hmin
  obtain ⟨hConfig, hglob⟩ := hmin
  obtain ⟨hstat, hsecond, hforce⟩ := h126
  let K : Submodule ℝ E := Submodule.span ℝ (Set.range X)
  have hK : K ≠ ⊤ := by simpa [K, FullRank] using hnotfull
  have hne : Kᗮ ≠ ⊥ := by
    intro hbot
    exact hK (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨u, huK, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have huorth : ∀ i, ⟪u, X i⟫ = 0 := by
    intro i
    have hmem : X i ∈ K := Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.inner_left_of_mem_orthogonal hmem huK
  have hnormpos : 0 < ‖u‖ := norm_pos_iff.mpr hune
  set w : E := ‖u‖⁻¹ • u with hwdef
  have hw_norm : ‖w‖ = 1 := by
    rw [hwdef, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (ne_of_gt hnormpos)]
  have hw_orth : ∀ i, ⟪w, X i⟫ = 0 := by
    intro i
    rw [hwdef, inner_smul_left]
    simp [huorth i]
  refine ⟨?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (M127Aux.vStress_isHermitian f X) ?_
    intro c
    have hstarc : star c = c := by
      funext i
      simp
    rw [hstarc, Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
    exact M127Aux.quadratic_nonneg hsecond c w hw_norm hw_orth
  · exact M127Aux.vStress_mul_vGram_eq_zero hforce

end Sphere.Proofs
