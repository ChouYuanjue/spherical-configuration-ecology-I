/-
Adapted by @inertia42 from @ChouYuanjue's M616 (PR #780) in this project,
formal/SphereProofs/M616.lean at 49a0b18657115d659975d253bac5a0cf8c05683c.
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/780
CC BY-NC 4.0, see LICENSE and NOTICE.md in the repository root.
This file keeps the compactness, orbit alignment and distance lemmas.
The great-circle calculations adapted in M616 from M125/M126 are omitted.
-/
import SphereTasks.Part6
import SphereFinite
import SphereAudit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

namespace Sphere.Proofs.M624
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology

private lemma shapeLip {n : ℕ} : LipschitzWith 1 (shape (n:=n)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  simp only [NNReal.coe_one,one_mul]
  refine (shape_dist_le_iff X Y dist_nonneg).mpr
    ⟨LinearIsometryEquiv.refl ℝ E,Equiv.refl _,fun i => ?_⟩
  exact (dist_eq_norm _ _).symm.le.trans (dist_le_pi_dist X Y i)

lemma outer_gap (hb : UniqueMin invOne bipyramid) (r : ℝ) (hr : 0 < r) :
    ∃ ε > 0, ∀ X : Points 7, Configuration X → r ≤ dist (shape X) (shape bipyramid) →
      Energy (dot invOne) bipyramid + ε ≤ Energy (dot invOne) X := by
  classical
  let F := Energy (n:=7) (dot invOne)
  let C := |F bipyramid| + 1
  have hC : 0 < C := by dsimp [C]; linarith [abs_nonneg (F bipyramid)]
  have hB : F bipyramid + 1 ≤ C := by dsimp [C]; linarith [le_abs_self (F bipyramid)]
  let U := {X : Points 7 | ∀ i, ‖X i‖ = 1}
  let D := {X : Points 7 | ∀ i j, i < j → 1/C ≤ 1 - ⟪X i, X j⟫}
  let R := {X : Points 7 | r ≤ dist (shape X) (shape bipyramid)}
  let S := U ∩ D ∩ R
  have hu : IsCompact U := by
    have hs : IsCompact {x : E | ‖x‖ = 1} := by
      simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E) 1
    exact isCompact_pi_infinite (s := fun _ : Fin 7 => {x : E | ‖x‖ = 1}) (fun _ => hs)
  have edge (i j : Fin 7) : Continuous (fun X : Points 7 => (⟪X i, X j⟫ : ℝ)) :=
    (continuous_apply i).inner (continuous_apply j)
  have hd : IsClosed D := by
    change IsClosed {X : Points 7 | ∀ i j, i < j → 1/C ≤ 1 - ⟪X i, X j⟫}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.sub (edge i j))
  have hR : IsClosed R := isClosed_le continuous_const (shapeLip.continuous.dist continuous_const)
  have hs : IsCompact S := (hu.inter_right hd).inter_right hR
  have hdpos := one_div_pos.mpr hC
  have cfg {X : Points 7} (hx : X ∈ S) : Configuration X := by
    have sep (a b : Fin 7) (hab : a < b) : X a ≠ X b := by
      intro he
      have hh := hx.1.2 a b hab
      rw [he, real_inner_self_eq_norm_sq, hx.1.1 b, one_pow, sub_self] at hh
      exact hdpos.not_ge hh
    refine ⟨?_, hx.1.1⟩
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (sep i j h he).elim
    · exact h
    · exact (sep j i h he.symm).elim
  have cont : ContinuousOn F S := by
    unfold F Energy
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j hj
    change ContinuousOn (fun X : Points 7 => 1 / (1 - ⟪X i, X j⟫)) S
    apply continuousOn_const.div (continuous_const.sub (edge i j)).continuousOn
    intro X hX
    exact (hdpos.trans_le (hX.1.2 i j (Finset.mem_filter.mp hj).2)).ne'
  have low {X : Points 7} (hx : Configuration X) (hdist : X ∈ R) (he : F X ≤ C) : X ∈ S := by
    refine ⟨⟨hx.2, ?_⟩, hdist⟩
    have pos (i j : Fin 7) (hij : i < j) : 0 < 1 - ⟪X i, X j⟫ := by
      have h := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx.1.ne hij.ne)))
      rw [norm_sub_sq_real, hx.2 i, hx.2 j] at h
      linarith
    let f := fun i j : Fin 7 => dot invOne (X i) (X j)
    let J := fun i : Fin 7 => Finset.univ.filter (fun j => i < j)
    have non (i j : Fin 7) (hj : j ∈ J i) : 0 ≤ f i j :=
      (one_div_pos.mpr (pos i j (Finset.mem_filter.mp hj).2)).le
    intro i j hij
    have h1 : f i j ≤ ∑ k ∈ J i, f i k := Finset.single_le_sum (non i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    have h2 : (∑ k ∈ J i, f i k) ≤ F X := Finset.single_le_sum (fun a _ => Finset.sum_nonneg (non a)) (Finset.mem_univ i)
    have h3 : 1/(1-⟪X i,X j⟫) ≤ C := h1.trans (h2.trans he)
    exact (div_le_iff₀ hC).mpr (by simpa [mul_comm] using (div_le_iff₀ (pos i j hij)).mp h3)
  by_cases hn : S.Nonempty
  · obtain ⟨Y,hY,hmin⟩ := hs.exists_isMinOn hn cont
    have hlt : F bipyramid < F Y := by
      by_contra! h
      have eq := hb.2 Y ⟨cfg hY, fun Z hZ => h.trans (hb.1.2 Z hZ)⟩
      have hdist := hY.2
      change r ≤ dist (shape Y) (shape bipyramid) at hdist
      rw [eq,dist_self] at hdist
      exact hr.not_ge hdist
    refine ⟨min 1 (F Y - F bipyramid), lt_min zero_lt_one (sub_pos.mpr hlt), ?_⟩
    intro X hX hdist
    by_cases he : F X ≤ C
    · have hh : F Y ≤ F X := hmin (low hX hdist he)
      change F bipyramid + _ ≤ F X
      linarith [min_le_right (1:ℝ) (F Y - F bipyramid)]
    · change F bipyramid + _ ≤ F X
      exact (add_le_add_right (min_le_left ..) _).trans (hB.trans (le_of_not_ge he))
  · refine ⟨1,zero_lt_one,?_⟩
    intro X hX hdist
    exact hB.trans (le_of_not_ge (fun he => hn ⟨X, low hX hdist he⟩))

lemma nearest_horizontal (Y : Points 7) :
    ∃ Z ∈ Copies Y,
      (∀ W ∈ Copies Y, ∑ i, ‖Z i - bipyramid i‖ ^ 2 ≤ ∑ i, ‖W i - bipyramid i‖ ^ 2) ∧
      ∀ v, Rotational bipyramid v → ∑ i, ⟪(Z - bipyramid) i, v i⟫ = 0 := by
  classical
  let F (W : Points 7) : ℝ := ∑ i, ‖W i - bipyramid i‖ ^ 2
  have hc : Continuous F :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).norm.pow _
  obtain ⟨Z, hZ, hmin⟩ := (copies_compact Y).exists_isMinOn ⟨Y, self_mem_copies Y⟩ hc.continuousOn
  refine ⟨Z, hZ, fun W hW => hmin hW, ?_⟩
  intro v
  rintro ⟨A, hskew, hv⟩
  let B : E →L[ℝ] E := A.toContinuousLinearMap
  have hB : star B = -B := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    simp only [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    change ⟪x, A y⟫ = -⟪A x, y⟫
    linarith only [hskew x y]
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hu (t : ℝ) : NormedSpace.exp (t • B) ∈ unitary (E →L[ℝ] E) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (by
      rw [star_smul, star_trivial, hB, smul_neg]))
  let Q (t : ℝ) : O := Unitary.linearIsometryEquiv ⟨_, hu t⟩
  let curve (t : ℝ) (i : Fin 7) : E := (NormedSpace.exp (t • B)) (Z i)
  have hcurve (t : ℝ) : curve t ∈ Copies Y := by
    obtain ⟨P, σ, hP⟩ := hZ
    exact ⟨P.trans (Q t), σ, fun i => by
      change (NormedSpace.exp (t • B)) (Z i) = (NormedSpace.exp (t • B)) (P (Y (σ i)))
      rw [hP i]⟩
  have hex : NormedSpace.exp ((0 : ℝ) • B) = 1 := by
    rw [zero_smul ℝ B, NormedSpace.exp_zero]
  have hzero : curve 0 = Z := by
    funext i
    change (NormedSpace.exp ((0 : ℝ) • B)) (Z i) = Z i
    rw [hex]
    rfl
  have hd (i : Fin 7) : HasDerivAt (fun t => curve t i) (B (Z i)) 0 := by
    have he : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) B 0 := by
      have h := hasDerivAt_exp_smul_const B (0 : ℝ)
      rw [hex, one_mul] at h
      exact h
    let ev := ContinuousLinearMap.apply ℝ E (Z i)
    simpa [curve, ev, Function.comp_def] using ev.hasFDerivAt.comp_hasDerivAt 0 he
  have hm : IsLocalMin (fun t => F (curve t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change F (curve 0) ≤ F (curve t)
    rw [hzero]
    exact hmin (hcurve t)
  have hderiv : HasDerivAt (fun t => F (curve t))
      (∑ i, 2 * ⟪Z i - bipyramid i, B (Z i)⟫) 0 := by
    unfold F
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [hzero] using ((hd i).sub_const (bipyramid i)).norm_sq
  have hg := hm.deriv_eq_zero
  rw [hderiv.deriv] at hg
  have he (i : Fin 7) : ⟪Z i - bipyramid i, B (Z i)⟫ = ⟪(Z - bipyramid) i, v i⟫ := by
    change ⟪Z i - bipyramid i, A (Z i)⟫ = ⟪Z i - bipyramid i, v i⟫
    let w := Z i - bipyramid i
    have hh : ⟪w, A w⟫ = 0 := by
      have hs := hskew w w
      have heq : ⟪A w,w⟫ = ⟪w,A w⟫ := real_inner_comm _ _
      linarith only [hs, heq]
    rw [hv i]
    apply sub_eq_zero.mp
    simpa only [w, map_sub, inner_sub_right] using hh
  simp only [he, ← Finset.mul_sum] at hg
  exact (mul_eq_zero.mp hg).resolve_left (by norm_num)

lemma same_energy {n : ℕ} (f : ℝ → ℝ) {X Y : Points n}
    (h : shape X = shape Y) : Energy (dot f) X = Energy (dot f) Y :=
  Sphere.energy_eq_of_shape_eq _ (fun x y => by simp [dot,real_inner_comm x y])
    (fun Q x y => by simp [dot,Q.inner_map_map]) h

lemma aligned_cfg {n : ℕ} {X Y : Points n} (hx : X ∈ Copies Y)
    (hY : Configuration Y) : Configuration X := by
  obtain ⟨Q,σ,h⟩ := hx
  have hw : X = fun i => Q (Y (σ i)) := funext h
  rw [hw]
  exact ⟨Q.injective.comp (hY.1.comp σ.injective),fun i => by rw [Q.norm_map,hY.2]⟩

lemma sqdist_near {Y Z : Points 7} {r : ℝ} (hr : 0 ≤ r)
    (hd : dist (shape Y) (shape bipyramid) ≤ r)
    (hz : ∀ W ∈ Copies Y, (∑ i, ‖Z i - bipyramid i‖^2) ≤ ∑ i, ‖W i - bipyramid i‖^2) :
    ‖Z-bipyramid‖ ≤ 3*r := by
  rw [dist_comm] at hd
  obtain ⟨Q,σ,h⟩ := (shape_dist_le_iff bipyramid Y hr).mp hd
  let W : Points 7 := fun i => Q (Y (σ i))
  have hW : W ∈ Copies Y := ⟨Q,σ,fun _ => rfl⟩
  have hsum : (∑ i, ‖Z i - bipyramid i‖^2) ≤ 7*r^2 := by
    calc
      _ ≤ ∑ i, ‖W i - bipyramid i‖^2 := hz W hW
      _ ≤ ∑ _i : Fin 7, r^2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_sub_rev]; exact h i) 2
      _ = _ := by simp
  rw [← dist_eq_norm]
  refine (dist_pi_le_iff (by positivity : 0 ≤ 3*r)).mpr fun i => ?_
  rw [dist_eq_norm]
  have hb : ‖Z i - bipyramid i‖^2 ≤ ∑ j, ‖Z j - bipyramid j‖^2 :=
    Finset.single_le_sum (f := fun j : Fin 7 => ‖Z j-bipyramid j‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 3*r)).mp
  nlinarith only [hb.trans hsum, sq_nonneg r]

end Sphere.Proofs.M624
