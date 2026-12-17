import SphereTasks.Part7

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M701Proof

private lemma radius_sq {x : ℝ} (hx : |x| ≤ 1) : rimRadius x ^ 2 = 1 - x^2 := by
  apply Real.sq_sqrt
  have h := abs_le.mp hx
  nlinarith [h.1, h.2]

private lemma coords (x y : E) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

-- The four orbit edges, the two pairs of orbits in a common plane,
-- and the four pairs of orbits in different planes contribute 4 + 8 + 16 edges.
set_option maxHeartbeats 2000000 in
private lemma moments (a b c d : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    let X := fourHeights a b c d
    let U := a^2+b^2
    let V := c^2+d^2
    moment X 1 + 4 = 2*(a+b+c+d)^2 ∧
    moment X 2 = 20/3 + 3*(U+V-4/3)^2 + (U-V)^2 := by
  have fourth {x : ℝ} (hx : |x| ≤ 1) : rimRadius x ^ 4 = (1 - x^2)^2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, radius_sq hx]
  dsimp only
  simp only [moment, Energy, dot, Finset.sum_filter, coords]
  simp [Fin.sum_univ_eight, Fin.lt_def, -Fin.val_fin_lt, fourHeights, xyz]
  constructor
  · ring_nf
    rw [radius_sq ha, radius_sq hb, radius_sq hc, radius_sq hd]
    ring
  · ring_nf
    simp only [radius_sq ha, radius_sq hb, radius_sq hc, radius_sq hd,
      fourth ha, fourth hb, fourth hc, fourth hd]
    ring

private lemma latitude (u v q : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hq : 0 < q)
    (h : rimRadius u * rimRadius v - u*v ≤ q) :
    1-q+q/(1+q)*(u-v)^2 ≤ u^2+v^2 := by
  have lhs : 0 ≤ rimRadius u * rimRadius v :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs := pow_le_pow_left₀ lhs (sub_le_iff_le_add.mp h) 2
  rw [mul_pow, radius_sq (by rwa [abs_of_nonneg hu] : |u| ≤ 1),
    radius_sq (by rwa [abs_of_nonneg hv] : |v| ≤ 1)] at hs
  rw [add_comm, ← le_sub_iff_add_le, div_mul_eq_mul_div,
    div_le_iff₀ (show 0 < 1 + q by linarith)]
  linarith only [hs]

end M701Proof

theorem verifiedM701 : M701 := by
  refine ⟨M701Proof.moments, ?_⟩
  intro u v q hu hu1 hv hv1 hq _ h
  exact M701Proof.latitude u v q hu hu1 hv hv1 hq h

end Sphere.Proofs
