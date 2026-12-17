import SphereWork.M560.Limits
open Filter Set
open scoped Topology RealInnerProductSpace BigOperators
noncomputable section
namespace Sphere.Work.M560
open Sphere Sphere.Tasks
/- Compact orbit-gap construction adapted from M616 (CC BY-NC 4.0);
   the shifted logarithmic-energy bound and its exponential separation are specific to M560. -/
lemma shapeLip {n : ℕ} : LipschitzWith 1 (shape (n:=n)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  simp only [NNReal.coe_one,one_mul]
  refine (shape_dist_le_iff X Y dist_nonneg).mpr
    ⟨LinearIsometryEquiv.refl ℝ E,Equiv.refl _,fun i => ?_⟩
  exact (dist_eq_norm _ _).symm.le.trans (dist_le_pi_dist X Y i)

lemma log_outer_gap {B : Points 8} (hb : UniqueMin (rieszNormal 0) B) (r : ℝ) (hr : 0 < r) :
    ∃ ε > 0, ∀ X : Points 8, Configuration X → r ≤ dist (shape X) (shape B) →
      Energy (dot (rieszNormal 0)) B + ε ≤ Energy (dot (rieszNormal 0)) X := by
  classical
  let F := Energy (n:=8) (dot (rieszNormal 0))
  let C := |F B| + 1
  have hC : 0 < C := by dsimp [C]; linarith [abs_nonneg (F B)]
  have hB : F B + 1 ≤ C := by dsimp [C]; linarith [le_abs_self (F B)]
  let U := {X : Points 8 | ∀ i, ‖X i‖ = 1}
  let D := {X : Points 8 | ∀ i j, i < j → Real.exp (-(C+28*Real.log 2)) ≤ 1 - ⟪X i, X j⟫}
  let R := {X : Points 8 | r ≤ dist (shape X) (shape B)}
  let S := U ∩ D ∩ R
  have hu : IsCompact U := by
    have hs : IsCompact {x : E | ‖x‖ = 1} := by
      simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E) 1
    exact isCompact_pi_infinite (s := fun _ : Fin 8 => {x : E | ‖x‖ = 1}) (fun _ => hs)
  have edge (i j : Fin 8) : Continuous (fun X : Points 8 => (⟪X i, X j⟫ : ℝ)) :=
    (continuous_apply i).inner (continuous_apply j)
  have hd : IsClosed D := by
    change IsClosed {X : Points 8 | ∀ i j, i < j → Real.exp (-(C+28*Real.log 2)) ≤ 1 - ⟪X i, X j⟫}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.sub (edge i j))
  have hR : IsClosed R := isClosed_le continuous_const (shapeLip.continuous.dist continuous_const)
  have hs : IsCompact S := (hu.inter_right hd).inter_right hR
  have hdpos := Real.exp_pos (-(C+28*Real.log 2))
  have cfg {X : Points 8} (hx : X ∈ S) : Configuration X := by
    have sep (a b : Fin 8) (hab : a < b) : X a ≠ X b := by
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
    change ContinuousOn (fun X : Points 8 => rieszNormal 0 ⟪X i,X j⟫) S
    have hlog : ContinuousOn (fun X : Points 8 => Real.log (1-⟪X i,X j⟫)) S := by
      apply (continuous_const.sub (edge i j)).continuousOn.log
      intro X hX
      exact (hdpos.trans_le (hX.1.2 i j (Finset.mem_filter.mp hj).2)).ne'
    simpa [rieszNormal] using hlog.neg
  have low {X : Points 8} (hx : Configuration X) (hdist : X ∈ R) (he : F X ≤ C) : X ∈ S := by
    refine ⟨⟨hx.2, ?_⟩, hdist⟩
    have pos (i j : Fin 8) (hij : i < j) : 0 < 1 - ⟪X i, X j⟫ := by
      have h := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx.1.ne hij.ne)))
      rw [norm_sub_sq_real, hx.2 i, hx.2 j] at h
      linarith
    let f := fun i j : Fin 8 => -Real.log (1-⟪X i,X j⟫) + Real.log 2
    let J := fun i : Fin 8 => Finset.univ.filter (fun j => i < j)
    have lower (i j : Fin 8) : -1 ≤ ⟪X i,X j⟫ := by
      have h := abs_real_inner_le_norm (X i) (X j)
      rw [hx.2,hx.2,one_mul] at h
      exact (abs_le.mp h).1
    have non (i j : Fin 8) (hj : j ∈ J i) : 0 ≤ f i j := by
      have hlog := Real.log_le_log (pos i j (Finset.mem_filter.mp hj).2) (show 1-⟪X i,X j⟫ ≤ 2 by linarith [lower i j])
      dsimp [f]; linarith
    have tot : (∑ i, ∑ j ∈ J i, f i j) = F X + 28 * Real.log 2 := by
      have count : (∑ i : Fin 8, (J i).card) = 28 := by decide
      have countR : (∑ i : Fin 8, ((J i).card:ℝ)) = 28 := by exact_mod_cast count
      simp only [f, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ←Finset.sum_mul,countR]
      congr 1
      simp [F,Energy,dot,rieszNormal,J]
    intro i j hij
    have h1 : f i j ≤ ∑ k ∈ J i, f i k := Finset.single_le_sum (non i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)
    have h2 := Finset.single_le_sum (f:=fun a => ∑ k ∈ J a, f a k) (fun a _ => Finset.sum_nonneg (non a)) (Finset.mem_univ i)
    have hh := (h1.trans (h2.trans tot.le))
    dsimp [f] at hh
    have lg := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    rw [← Real.exp_log (pos i j hij)]
    apply Real.exp_le_exp.mpr
    linarith
  by_cases hn : S.Nonempty
  · obtain ⟨Y,hY,hmin⟩ := hs.exists_isMinOn hn cont
    have hlt : F B < F Y := by
      by_contra! h
      have eq := hb.2 Y ⟨cfg hY, fun Z hZ => h.trans (hb.1.2 Z hZ)⟩
      have hdist := hY.2
      change r ≤ dist (shape Y) (shape B) at hdist
      rw [eq,dist_self] at hdist
      exact hr.not_ge hdist
    refine ⟨min 1 (F Y - F B), lt_min zero_lt_one (sub_pos.mpr hlt), ?_⟩
    intro X hX hdist
    by_cases he : F X ≤ C
    · have hh : F Y ≤ F X := hmin (low hX hdist he)
      change F B + _ ≤ F X
      linarith [min_le_right (1:ℝ) (F Y - F B)]
    · change F B + _ ≤ F X
      exact (add_le_add_right (min_le_left ..) _).trans (hB.trans (le_of_not_ge he))
  · refine ⟨1,zero_lt_one,?_⟩
    intro X hX hdist
    exact hB.trans (le_of_not_ge (fun he => hn ⟨X, low hX hdist he⟩))

end Sphere.Work.M560
