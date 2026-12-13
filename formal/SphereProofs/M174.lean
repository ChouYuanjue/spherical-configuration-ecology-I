import SphereTasks.Part1TamAngles

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M174Work

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private def cross (a b : E) : E :=
  xyz (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

private lemma turnDet_eq_inner_cross (a b c : E) : turnDet a b c = ⟪cross a b, c⟫ := by
  simp only [turnDet, inner_fin3, cross, xyz0, xyz1, xyz2]
  ring

private lemma turnDet_cyc1 (a b c : E) : turnDet a b c = turnDet b c a := by
  simp only [turnDet]; ring

private lemma turnDet_cyc2 (a b c : E) : turnDet a b c = turnDet c a b := by
  simp only [turnDet]; ring

private lemma turnDet_rot1 {a b c : E} (h : 0 < turnDet a b c) : 0 < turnDet b c a := by
  rwa [← turnDet_cyc1]

private lemma turnDet_rot2 {a b c : E} (h : 0 < turnDet a b c) : 0 < turnDet c a b := by
  rwa [← turnDet_cyc2]

private lemma fin5_cases (x : Fin 5) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x <;> simp

private lemma binet_cauchy (a b c d : E) :
    ⟪cross a b, cross c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp only [inner_fin3, cross, xyz0, xyz1, xyz2]
  ring

private lemma norm_cross_sq (a b : E) :
    ‖cross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, binet_cauchy, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring

private lemma cross_smul_left (r : ℝ) (a b : E) : cross (r • a) b = r • cross a b := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [cross, xyz0, xyz1, xyz2, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma cross_smul_right (r : ℝ) (a b : E) : cross a (r • b) = r • cross a b := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [cross, xyz0, xyz1, xyz2, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma cross_sub_right (a b c : E) : cross a (b - c) = cross a b - cross a c := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [cross, xyz0, xyz1, xyz2, PiLp.sub_apply] <;> ring

private lemma cross_self (a : E) : cross a a = 0 := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [cross, xyz0, xyz1, xyz2, PiLp.zero_apply] <;> ring

private lemma cross_anticomm (a b : E) : cross a b = -cross b a := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [cross, xyz0, xyz1, xyz2, PiLp.neg_apply] <;> ring

private lemma cross_cross_eq (a b c : E) :
    cross (cross a b) (cross b c) = turnDet a b c • b := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [cross, turnDet, xyz0, xyz1, xyz2, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma inner_ortho_sub {n w : E} (hn : ‖n‖ = 1) : ⟪n, w - ⟪n, w⟫ • n⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

end M174Work
open M174Work

theorem verifiedM174 : M174 := by
  intro X t hU ht0 ht1 hadj hcyc
  set s := Real.sqrt (1 - t ^ 2)
  have hs2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2_pos
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hs2_pos.le
  let N : Points 5 := fun i => (1 / s) • cross (X i) (X (i + 1))
  have hNU : UnitPoints N := fun i => by
    have hnorm2 : ‖N i‖ ^ 2 = 1 := by
      dsimp only [N]
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hs_pos.le), mul_pow,
        norm_cross_sq, hU i, hU (i + 1), hadj i]
      field_simp
      rw [hs_sq]
    have hn : 0 ≤ ‖N i‖ := norm_nonneg _
    nlinarith
  have hN_inner : ∀ i (z : E), ⟪N i, z⟫ = turnDet (X i) (X (i + 1)) z / s := fun i z => by
    dsimp only [N]
    rw [inner_smul_left, conj_trivial, ← turnDet_eq_inner_cross]
    ring
  have hdet_X_adj : ∀ a : Fin 5, 0 < turnDet (X a) (X (a + 1)) (X (a + 2)) := by
    intro a
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl
    · exact hcyc 0 1 2 (by decide) (by decide)
    · exact hcyc 1 2 3 (by decide) (by decide)
    · exact hcyc 2 3 4 (by decide) (by decide)
    · simpa using turnDet_rot1 (hcyc 0 3 4 (by decide) (by decide))
    · simpa using turnDet_rot2 (hcyc 0 1 4 (by decide) (by decide))
  have hdet_X_shift : ∀ a b : Fin 5, b ≠ a → b ≠ a + 1 →
      0 < turnDet (X b) (X (b + 1)) (X (a + 1)) := by
    intro a b hba hba1
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
      (try exact absurd (by decide) hba) <;> (try exact absurd (by decide) hba1)
    · simpa using turnDet_rot1 (hcyc 1 2 3 (by decide) (by decide))
    · simpa using turnDet_rot1 (hcyc 1 3 4 (by decide) (by decide))
    · simpa using turnDet_rot2 (hcyc 0 1 4 (by decide) (by decide))
    · simpa using hcyc 0 1 2 (by decide) (by decide)
    · simpa using turnDet_rot1 (hcyc 2 3 4 (by decide) (by decide))
    · simpa using turnDet_rot2 (hcyc 0 2 4 (by decide) (by decide))
    · simpa using hcyc 0 1 3 (by decide) (by decide)
    · simpa using hcyc 1 2 3 (by decide) (by decide)
    · simpa using turnDet_rot2 (hcyc 0 3 4 (by decide) (by decide))
    · simpa using hcyc 0 1 4 (by decide) (by decide)
    · simpa using hcyc 1 2 4 (by decide) (by decide)
    · simpa using hcyc 2 3 4 (by decide) (by decide)
    · simpa using turnDet_rot1 (hcyc 0 1 2 (by decide) (by decide))
    · simpa using turnDet_rot1 (hcyc 0 2 3 (by decide) (by decide))
    · simpa using turnDet_rot1 (hcyc 0 3 4 (by decide) (by decide))
  have hN_cross : ∀ a : Fin 5,
      cross (N a) (N (a + 1)) = (turnDet (X a) (X (a + 1)) (X (a + 2)) / s ^ 2) • X (a + 1) := by
    intro a
    dsimp only [N]
    rw [cross_smul_left, cross_smul_right, smul_smul,
      show a + 1 + 1 = a + 2 by fin_cases a <;> rfl, cross_cross_eq, smul_smul,
      show (1 / s) * (1 / s) * turnDet (X a) (X (a + 1)) (X (a + 2)) =
        turnDet (X a) (X (a + 1)) (X (a + 2)) / s ^ 2 by ring]
  have hN_adj_b : ∀ a b : Fin 5, b ≠ a → b ≠ a + 1 →
      0 < turnDet (N a) (N (a + 1)) (N b) := by
    intro a b hba hba1
    rw [turnDet_eq_inner_cross, hN_cross a, inner_smul_left, conj_trivial,
      real_inner_comm, hN_inner b (X (a + 1))]
    have h1 := hdet_X_adj a
    have h2 := hdet_X_shift a b hba hba1
    positivity
  have hNcyc : cyclicPositive N := by
    intro i j k hij hjk
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      (try exact absurd hij (by decide)) <;> (try exact absurd hjk (by decide))
    · exact hN_adj_b 0 2 (by decide) (by decide)
    · exact hN_adj_b 0 3 (by decide) (by decide)
    · exact hN_adj_b 0 4 (by decide) (by decide)
    · simpa using turnDet_rot2 (hN_adj_b 2 0 (by decide) (by decide))
    · simpa using turnDet_rot1 (hN_adj_b 4 2 (by decide) (by decide))
    · simpa using turnDet_rot2 (hN_adj_b 3 0 (by decide) (by decide))
    · exact hN_adj_b 1 3 (by decide) (by decide)
    · exact hN_adj_b 1 4 (by decide) (by decide)
    · simpa using turnDet_rot2 (hN_adj_b 3 1 (by decide) (by decide))
    · exact hN_adj_b 2 4 (by decide) (by decide)
  have hN_corner : ∀ i : Fin 5, corner (N i) (N (i + 1)) (N (i + 2)) = Real.pi - Real.arccos t := by
    intro i
    dsimp only [corner]
    set u := N i - ⟪N (i + 1), N i⟫ • N (i + 1)
    set v := N (i + 2) - ⟪N (i + 1), N (i + 2)⟫ • N (i + 1)
    set c1 := turnDet (X i) (X (i + 1)) (X (i + 2)) / s ^ 2
    set c2 := turnDet (X (i + 1)) (X (i + 2)) (X (i + 3)) / s ^ 2
    have hc2 : 0 < c2 := by
      have hpos1 := hdet_X_adj (i + 1)
      rw [show i + 1 + 1 = i + 2 by fin_cases i <;> rfl,
        show i + 1 + 2 = i + 3 by fin_cases i <;> rfl] at hpos1
      exact div_pos hpos1 (sq_pos_of_pos hs_pos)
    have hcu : cross (N (i + 1)) u = (-c1) • X (i + 1) := by
      have hkill : cross (N (i + 1)) (⟪N (i + 1), N i⟫ • N (i + 1)) = 0 := by
        rw [cross_smul_right, cross_self, smul_zero]
      dsimp only [u]
      rw [cross_sub_right, hkill, sub_zero, cross_anticomm, hN_cross i, ← neg_smul]
    have hcv : cross (N (i + 1)) v = c2 • X (i + 2) := by
      have hkill : cross (N (i + 1)) (⟪N (i + 1), N (i + 2)⟫ • N (i + 1)) = 0 := by
        rw [cross_smul_right, cross_self, smul_zero]
      dsimp only [v]
      rw [cross_sub_right, hkill, sub_zero]
      have h := hN_cross (i + 1)
      rw [show i + 1 + 1 = i + 2 by fin_cases i <;> rfl,
        show i + 1 + 2 = i + 3 by fin_cases i <;> rfl] at h
      exact h
    have hNu : ⟪N (i + 1), u⟫ = 0 := inner_ortho_sub (hNU (i + 1))
    have hNv : ⟪N (i + 1), v⟫ = 0 := inner_ortho_sub (hNU (i + 1))
    have hnorm_u : ‖u‖ = c1 := by
      have hc1 : 0 < c1 := div_pos (hdet_X_adj i) (sq_pos_of_pos hs_pos)
      have h1 : ‖cross (N (i + 1)) u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [norm_cross_sq, hNU (i + 1), hNu]
        ring
      have h2 : ‖cross (N (i + 1)) u‖ = c1 := by
        rw [hcu, norm_smul, Real.norm_of_nonpos (by linarith), hU (i + 1)]
        ring
      nlinarith [norm_nonneg u]
    have hnorm_v : ‖v‖ = c2 := by
      have h1 : ‖cross (N (i + 1)) v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_cross_sq, hNU (i + 1), hNv]
        ring
      have h2 : ‖cross (N (i + 1)) v‖ = c2 := by
        rw [hcv, norm_smul, Real.norm_of_nonneg hc2.le, hU (i + 2)]
        ring
      nlinarith [norm_nonneg v]
    have hdot_uv : ⟪u, v⟫ = -(c1 * c2 * t) := by
      have huN : ⟪u, N (i + 1)⟫ = 0 := by rw [real_inner_comm]; exact hNu
      have h1 : ⟪cross (N (i + 1)) u, cross (N (i + 1)) v⟫ = ⟪u, v⟫ := by
        rw [binet_cauchy, real_inner_self_eq_norm_sq, hNU (i + 1), huN, hNv]
        ring
      rw [← h1, hcu, hcv, real_inner_smul_left, real_inner_smul_right,
        show i + 2 = (i + 1) + 1 by fin_cases i <;> rfl, hadj (i + 1)]
      ring
    have hratio : ⟪u, v⟫ / (‖u‖ * ‖v‖) = -t := by
      have hc1 : c1 ≠ 0 := (div_pos (hdet_X_adj i) (sq_pos_of_pos hs_pos)).ne'
      rw [hdot_uv, hnorm_u, hnorm_v]
      field_simp
    rw [hratio, Real.arccos_neg]
  exact ⟨N, hNU, hNcyc, hN_inner, hN_corner⟩

end Sphere.Proofs
