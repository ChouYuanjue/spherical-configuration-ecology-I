import SphereTasks.Part1TamBase

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M153Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private lemma ext_fin3 {u v : E} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext ⟨d, hd⟩
  match d with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [inner_eq_sum_fin3, Fin.sum_univ_three]

private def cross (a b : E) : E :=
  xyz (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

private lemma cross_inner_left (a b : E) : ⟪a, cross a b⟫ = 0 := by
  simp only [inner_fin3, cross, xyz]
  change a 0 * (a 1 * b 2 - a 2 * b 1) + a 1 * (a 2 * b 0 - a 0 * b 2) +
      a 2 * (a 0 * b 1 - a 1 * b 0) = 0
  ring

private lemma cross_inner_right (a b : E) : ⟪b, cross a b⟫ = 0 := by
  simp only [inner_fin3, cross, xyz]
  change b 0 * (a 1 * b 2 - a 2 * b 1) + b 1 * (a 2 * b 0 - a 0 * b 2) +
      b 2 * (a 0 * b 1 - a 1 * b 0) = 0
  ring

private lemma cross_norm_sq (a b : E) :
    ⟪cross a b, cross a b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
  simp only [inner_fin3, cross, xyz]
  change (a 1 * b 2 - a 2 * b 1) * (a 1 * b 2 - a 2 * b 1) +
      (a 2 * b 0 - a 0 * b 2) * (a 2 * b 0 - a 0 * b 2) +
      (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0) =
    (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) -
      (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2
  ring

private lemma lagrange_vec (a b v : E) :
    (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) • v =
      (⟪b, b⟫ * ⟪a, v⟫ - ⟪a, b⟫ * ⟪b, v⟫) • a +
      (⟪a, a⟫ * ⟪b, v⟫ - ⟪a, b⟫ * ⟪a, v⟫) • b +
      ⟪cross a b, v⟫ • cross a b := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_fin3, cross, xyz0, xyz1, xyz2]; ring)

end M153Work
open M153Work

theorem verifiedM153 : M153 := by
  intro n X t hX ht0 ht1 i k hik
  let S : Set (Fin n) := {j | contact X t i j ∧ contact X t k j}
  by_cases hSne : S.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hSne
    have hXi1 : ⟪X i, X i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX.2 i, one_pow]
    have hXk1 : ⟪X k, X k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX.2 k, one_pow]
    let u := ⟪X i, X k⟫
    have hu_lt : u < 1 := by
      have hne : X i - X k ≠ 0 := sub_ne_zero.mpr (fun h => hik (hX.1 h))
      have hpos : 0 < ⟪X i - X k, X i - X k⟫ := by
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
      have hexp : ⟪X i - X k, X i - X k⟫ = 2 - 2 * u := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hXi1, hXk1, real_inner_comm (X i) (X k)]
        have hu : ⟪X i, X k⟫ = u := rfl
        rw [hu]
        ring
      linarith
    have hu_ge : -1 ≤ u := by
      have hnn : 0 ≤ ⟪X i + X k, X i + X k⟫ := by
        rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
      have hexp : ⟪X i + X k, X i + X k⟫ = 2 + 2 * u := by
        rw [inner_add_left, inner_add_right, inner_add_right, hXi1, hXk1, real_inner_comm (X i) (X k)]
        have hu : ⟪X i, X k⟫ = u := rfl
        rw [hu]
        ring
      linarith
    have hu_ne : u ≠ -1 := by
      intro hueq
      have hzero : ⟪X i + X k, X i + X k⟫ = 0 := by
        rw [inner_add_left, inner_add_right, inner_add_right, hXi1, hXk1, real_inner_comm (X i) (X k)]
        have hu : ⟪X i, X k⟫ = u := rfl
        rw [hu]
        linarith
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hzero
      have hneg : X k = -X i := eq_neg_of_add_eq_zero_right hzero
      have h1 : ⟪X i, X j₀⟫ = t := hj₀.1.2
      have h2 : ⟪X k, X j₀⟫ = t := hj₀.2.2
      rw [hneg, inner_neg_left, h1] at h2
      linarith
    have hu_gt : -1 < u := lt_of_le_of_ne hu_ge (Ne.symm hu_ne)
    have h1u_pos : 0 < 1 + u := by linarith
    have hD_pos : 0 < 1 - u ^ 2 := by nlinarith
    let D := 1 - u ^ 2
    let p : E := (t / (1 + u)) • (X i + X k)
    let nvec := cross (X i) (X k)
    have hn_sq : ⟪nvec, nvec⟫ = D := by
      rw [cross_norm_sq, hXi1, hXk1]
      simp only [D, u]
      ring
    have hp_n : ⟪p, nvec⟫ = 0 := by
      dsimp only [p, nvec]
      rw [inner_smul_left, inner_add_left, cross_inner_left, cross_inner_right]
      ring
    have hdecomp (j : Fin n) (hj : j ∈ S) :
        let α := ⟪nvec, X j - p⟫ / D
        X j = p + α • nvec ∧ α ^ 2 * D = 1 - ⟪p, p⟫ := by
      have hi : ⟪X i, X j - p⟫ = 0 := by
        rw [inner_sub_right, hj.1.2]
        simp only [p, inner_smul_right, inner_add_right, hXi1]
        have hu : ⟪X i, X k⟫ = u := rfl
        rw [hu]
        field_simp [h1u_pos.ne']
        ring
      have hk : ⟪X k, X j - p⟫ = 0 := by
        rw [inner_sub_right, hj.2.2]
        simp only [p, inner_smul_right, inner_add_right, hXk1]
        rw [real_inner_comm (X i) (X k)]
        have hu : ⟪X i, X k⟫ = u := rfl
        rw [hu]
        field_simp [h1u_pos.ne']
        ring
      have hlag := lagrange_vec (X i) (X k) (X j - p)
      rw [hXi1, hXk1, hi, hk] at hlag
      simp only [mul_zero, sub_self, zero_smul, add_zero, zero_add, one_mul] at hlag
      change D • (X j - p) = ⟪nvec, X j - p⟫ • nvec at hlag
      have hvec : X j - p = (⟪nvec, X j - p⟫ / D) • nvec := by
        apply smul_right_injective E hD_pos.ne'
        dsimp only
        rw [hlag, smul_smul, mul_div_cancel₀ _ hD_pos.ne']
      have hXj : X j = p + (⟪nvec, X j - p⟫ / D) • nvec := eq_add_of_sub_eq' hvec
      refine ⟨hXj, ?_⟩
      have h1 : ⟪X j, X j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX.2 j, one_pow]
      have hnp : ⟪nvec, p⟫ = 0 := by rw [real_inner_comm, hp_n]
      conv_lhs at h1 => rw [hXj, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, conj_trivial, hp_n, hnp, hn_sq] at h1
      linarith
    have hcoeff_opp (j l : Fin n) (hj : j ∈ S) (hl : l ∈ S) (hjl : j ≠ l) :
        ⟪nvec, X l - p⟫ / D = -(⟪nvec, X j - p⟫ / D) := by
      have hdj := hdecomp j hj
      have hdl := hdecomp l hl
      have hsq : (⟪nvec, X l - p⟫ / D) ^ 2 = (⟪nvec, X j - p⟫ / D) ^ 2 := by
        have hmul : (⟪nvec, X l - p⟫ / D) ^ 2 * D = (⟪nvec, X j - p⟫ / D) ^ 2 * D := by
          linarith [hdj.2, hdl.2]
        exact mul_right_cancel₀ hD_pos.ne' hmul
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
      · exfalso
        apply hjl
        apply hX.1
        rw [hdj.1, hdl.1, heq]
      · exact hneg
    constructor
    · by_cases hother : ∃ j₁ ∈ S, j₁ ≠ j₀
      · obtain ⟨j₁, hj₁, hne10⟩ := hother
        have hsub : S ⊆ {j₀, j₁} := by
          intro m hm
          by_cases hm0 : m = j₀
          · simp [hm0]
          · have hm1 : m = j₁ := by
              have hc1 := hcoeff_opp j₀ m hj₀ hm (Ne.symm hm0)
              have hc2 := hcoeff_opp j₀ j₁ hj₀ hj₁ (Ne.symm hne10)
              have hmeq : ⟪nvec, X m - p⟫ / D = ⟪nvec, X j₁ - p⟫ / D := by linarith
              apply hX.1
              rw [(hdecomp m hm).1, (hdecomp j₁ hj₁).1, hmeq]
            simp [hm1]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le j₀ ({j₁} : Set (Fin n))).trans (by simp))
      · push Not at hother
        have hsub : S ⊆ {j₀} := fun m hm => Set.mem_singleton_iff.mpr (hother m hm)
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    · intro j l hjl hji hjk hli hlk
      have hjS : j ∈ S := ⟨hji, hjk⟩
      have hlS : l ∈ S := ⟨hli, hlk⟩
      have hopp := hcoeff_opp j l hjS hlS hjl
      have hsum : X j + X l = (2 * t / (1 + u)) • (X i + X k) := by
        rw [(hdecomp j hjS).1, (hdecomp l hlS).1, hopp]
        simp only [p, neg_smul]
        rw [add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ, smul_smul]
        congr 1
        ring
      refine ⟨hsum, ?_⟩
      have hXj1 : ⟪X j, X j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX.2 j, one_pow]
      have hXl1 : ⟪X l, X l⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX.2 l, one_pow]
      have hlhs : ⟪X j + X l, X j + X l⟫ = 2 + 2 * ⟪X j, X l⟫ := by
        rw [inner_add_left, inner_add_right, inner_add_right, hXj1, hXl1, real_inner_comm (X l) (X j)]
        ring
      have hrhs : ⟪(2 * t / (1 + u)) • (X i + X k), (2 * t / (1 + u)) • (X i + X k)⟫ =
          (2 * t / (1 + u)) ^ 2 * (2 + 2 * u) := by
        rw [inner_smul_left, inner_smul_right, conj_trivial, inner_add_left, inner_add_right,
          inner_add_right, hXi1, hXk1, real_inner_comm (X i) (X k)]
        have hu : ⟪X i, X k⟫ = u := rfl
        rw [hu]
        ring
      rw [hsum] at hlhs
      rw [hlhs] at hrhs
      have hcleared : (1 + u) * (2 + 2 * ⟪X j, X l⟫) = 8 * t ^ 2 := by
        calc (1 + u) * (2 + 2 * ⟪X j, X l⟫)
            = (1 + u) * ((2 * t / (1 + u)) ^ 2 * (2 + 2 * u)) := by rw [hrhs]
          _ = 8 * t ^ 2 := by field_simp [h1u_pos.ne']; ring
      linarith
  · have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
    refine ⟨?_, fun j l _ hji hjk _ _ => (hSne ⟨j, hji, hjk⟩).elim⟩
    change S.ncard ≤ 2
    rw [hSempty, Set.ncard_empty]
    norm_num

end Sphere.Proofs
