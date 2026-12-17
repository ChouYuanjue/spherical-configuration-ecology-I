import SphereTasks.Part5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

namespace Sphere.Proofs
open Sphere.Tasks
open Filter Topology
open scoped RealInnerProductSpace BigOperators

namespace M551Proof

/-- Isolate a vertex and move it in one tangent direction. If all edges in
    the chosen class incident to it increase, the grouped derivative is nonzero. -/
private lemma rank (X : Points 8) (hx : Configuration X) (a b : Fin 8) (hab : a ≠ b)
    (z : E) (hz : ∀ j, ⟪X a, X j⟫ = ⟪X a, X b⟫ →
      0 < ⟪z, X j⟫ - ⟪X a, z⟫ * ⟪X a, X b⟫) :
    EdgeRank X 1 := by
  classical
  let t := ⟪X a, X b⟫
  let w := z - ⟪X a,z⟫ • X a
  let v : Points 8 := fun i => if i = a then w else 0
  have tan : Tangent X v := by
    intro i
    by_cases e : i = a
    · subst i
      simp [v, w, inner_sub_right, real_inner_smul_right, hx.2 a]
    · simp [v, e]
  have pos (j : Fin 8) (hj : j ≠ a) (eq : ⟪X a,X j⟫ = t) : 0 < edgeD X v a j := by
    simp only [edgeD, v, ite_eq_left rfl, ite_eq_right hj, inner_zero_right, add_zero, w,
      inner_sub_left, real_inner_smul_left, eq]
    exact hz _ eq
  have sym (i j : Fin 8) : edgeD X v i j = edgeD X v j i := by
    unfold edgeD
    rw [real_inner_comm (v i), real_inner_comm (X i), add_comm]
  have nn (i j : Fin 8) (ij : i < j) (e : ⟪X i,X j⟫ = t) : 0 ≤ edgeD X v i j := by
    by_cases hi : i = a
    · subst i
      exact (pos j ij.ne' e).le
    by_cases hj : j = a
    · subst j
      rw [sym]
      exact (pos i hi (by rw [real_inner_comm]; exact e)).le
    simp [edgeD, v, hi, hj]
  have pair : ∃ i j, i < j ∧ ⟪X i,X j⟫ = t ∧ 0 < edgeD X v i j := by
    rcases lt_or_gt_of_ne hab with lt | gt
    · exact ⟨a, b, lt, rfl, pos b hab.symm rfl⟩
    · exact ⟨b, a, gt, real_inner_comm _ _, by rw [sym]; exact pos b hab.symm rfl⟩
  have gd : 0 < groupedD X v t := by
    obtain ⟨i,j,hij,he,hp⟩ := pair
    refine Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l hl => ?_)
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun k hk => ?_)
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,he⟩,hp⟩⟩
    · exact nn k l (Finset.mem_filter.mp hl).2.1 (Finset.mem_filter.mp hl).2.2
    · exact nn i k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
  refine ⟨fun _ => v, fun _ => tan, linearIndependent_unique_iff.mpr ?_⟩
  intro e
  exact gd.ne' (congrFun e t)

private lemma lift (Y : Points 8) (z : E)
    (h : ∀ j, ⟪Y 0,Y j⟫ ≠ ⟪Y 0,Y 1⟫ ∨
      0 < ⟪z, Y j⟫ - ⟪Y 0,z⟫ * ⟪Y 0,Y 1⟫) :
    ∃ r : ℝ, 0 < r ∧ ∀ X : Points 8, Configuration X →
      dist (shape X) (shape Y) < r → EdgeRank X 1 := by
  have good : ∀ᶠ Z : Points 8 in 𝓝 Y, ∀ j, ⟪Z 0,Z j⟫ ≠ ⟪Z 0,Z 1⟫ ∨
      0 < ⟪z,Z j⟫ - ⟪Z 0,z⟫ * ⟪Z 0,Z 1⟫ := by
    refine eventually_all.mpr fun j => ?_
    rcases h j with ne | pos
    · have c : Continuous (fun Z : Points 8 => ⟪Z 0,Z j⟫ - ⟪Z 0,Z 1⟫) := by fun_prop
      filter_upwards [c.continuousAt.eventually (eventually_ne_nhds (sub_ne_zero.mpr ne))]
        with Z hZ
      exact Or.inl (sub_ne_zero.mp hZ)
    · have c : Continuous (fun Z : Points 8 => ⟪z,Z j⟫ - ⟪Z 0,z⟫ * ⟪Z 0,Z 1⟫) := by fun_prop
      filter_upwards [c.continuousAt.eventually (lt_mem_nhds pos)] with Z hZ
      exact Or.inr hZ
  obtain ⟨r, hr, sub⟩ := Metric.eventually_nhds_iff.mp good
  refine ⟨r,hr,fun X hx hdist => ?_⟩
  rw [dist_comm] at hdist
  obtain ⟨Q, σ, e⟩ := (shape_dist_le_iff Y X dist_nonneg).mp le_rfl
  let Z : Points 8 := fun i => Q (X (σ i))
  have near : dist Z Y < r := by
    rw [dist_comm]
    refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr ?_) hdist
    intro i
    rw [dist_eq_norm]
    exact e i
  have q := sub near
  apply rank X hx (σ 0) (σ 1) (σ.injective.ne (by decide)) (Q.symm z)
  intro j hj
  obtain ⟨k, rfl⟩ := σ.surjective j
  have qk := q k
  unfold Z at qk
  rw [Q.inner_map_map, Q.inner_map_map] at qk
  rw [← Q.inner_map_map (Q.symm z) (X (σ k)), ← Q.inner_map_map (X (σ 0)) (Q.symm z),
    Q.apply_symm_apply]
  exact qk.resolve_left (not_not.mpr hj)

private lemma north (z a : ℝ) : ⟪xyz 0 0 1,polar z a⟫ = z := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change _*(0:ℝ) + _*0 + z*1 = z
  ring

private lemma rim (z u a : ℝ) (h : u^2 = z^2) (hz : z^2 ≤ 1) :
    ⟪polar z 0,polar u a⟫ = (1-z^2)*Real.cos a + z*u := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  let r := fun x : ℝ => Real.sqrt (1-x^2)
  change r u * Real.cos a * (r z * Real.cos 0) + r u * Real.sin a * (r z * Real.sin 0)
    + u*z = _
  rw [Real.cos_zero, Real.sin_zero, show r u = r z by unfold r; rw [h]]
  have hr : r z^2 = 1-z^2 := Real.sq_sqrt (sub_nonneg.mpr hz)
  linear_combination Real.cos a * hr

private lemma lowerCos (i : ℕ) (hi : i ≤ 3) :
    Real.cos (i*(Real.pi/2) + Real.pi/4) ≤ Real.sqrt 2 / 2 := by
  have hu : -Real.cos (Real.pi/4) ≤ Real.sqrt 2 / 2 := by
    rw [Real.cos_pi_div_four]
    linarith [Real.sqrt_nonneg (2:ℝ)]
  interval_cases i
  · norm_num [Real.cos_pi_div_four]
  · rw [show ((1:ℕ):ℝ)*(Real.pi/2)+Real.pi/4 = Real.pi - Real.pi/4 by ring, Real.cos_pi_sub]
    exact hu
  · rw [show ((2:ℕ):ℝ)*(Real.pi/2)+Real.pi/4 = Real.pi/4 + Real.pi by push_cast; ring,
      Real.cos_add_pi]
    exact hu
  · rw [show ((3:ℕ):ℝ)*(Real.pi/2)+Real.pi/4 = 2*Real.pi - Real.pi/4 by push_cast; ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_four]

private lemma separate (h : ℝ) (hp : codeQ < h) (hu : h < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ X : Points 8, Configuration X →
      dist (shape X) (shape (antiprism h)) < r → EdgeRank X 1 := by
  have h0 := (show 0 < codeQ by unfold codeQ; positivity).trans hp
  have hs := Real.sq_sqrt h0.le
  have he : antiprism h 0 = polar (Real.sqrt h) 0 := by norm_num [antiprism]
  have e : ⟪antiprism h 0,antiprism h 1⟫ = h := by
    rw [he, show antiprism h 1 = polar (Real.sqrt h) (Real.pi/2) by norm_num [antiprism],
      rim _ _ _ rfl (hs.le.trans hu.le), Real.cos_pi_div_two, ← sq, hs]
    ring
  apply lift _ (xyz 0 0 1)
  intro j
  rw [e, he]
  by_cases hj : j.val < 4
  · right
    rw [real_inner_comm (xyz 0 0 1) (polar _ _), north, antiprism, ite_eq_left hj, north]
    exact sub_pos.mpr (mul_lt_of_lt_one_right (Real.sqrt_pos.mpr h0) hu)
  · left
    rw [antiprism, ite_eq_right hj, rim _ _ _ (neg_sq _) (hs.le.trans hu.le), hs, mul_neg, ← sq, hs]
    have ub := mul_le_mul_of_nonneg_left (lowerCos (j.val-4) (by omega)) (sub_nonneg.mpr hu.le)
    have p : 1 < h * (1+2*Real.sqrt 2) := (div_lt_iff₀ (by positivity)).mp hp
    have crit : (1-h)*(Real.sqrt 2/2) < 2*h := by
      have aux := mul_lt_mul_of_pos_right p (by positivity : 0 < Real.sqrt 2)
      nlinarith [congrArg (fun t : ℝ => h*t) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
    exact ne_of_lt (by linarith)

end M551Proof

theorem verifiedM551 (hM534 : M534) : M551 := by
  have small : 0 < 1-codeQ := by
    apply sub_pos.mpr
    unfold codeQ
    rw [div_lt_iff₀ (by positivity)]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]
  filter_upwards [Ioo_mem_nhdsGT small] with δ hδ
  obtain ⟨r, hr, localRank⟩ := M551Proof.separate (codeQ+δ)
    (lt_add_of_pos_right _ hδ.1) (by linarith [hδ.2])
  exact ⟨r, hr, fun X hx _ => localRank X hx⟩

end Sphere.Proofs
