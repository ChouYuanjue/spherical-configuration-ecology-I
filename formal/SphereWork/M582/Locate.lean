/- Adapted from SphereWork/M584/Locate.lean by @inertia42 (PR #842),
   332c3d4824f4a1096ebdcfd6cfb86efc340433eb, CC BY-NC 4.0. -/
/- Compactness on the closed unit configuration space, adapting the product
   description in SphereWork/M506/Compact.lean by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, and SphereProofs/M203.lean
   by @ChouYuanjue (PR #624), 153f82e21820a962d031f0a10b03593914427b90,
   CC BY-NC 4.0. -/
import SphereWork.M582.Cluster

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {f : ℝ → ℝ} {q : ℝ} {X : Points 8}

lemma unit_compact (n : ℕ) : IsCompact {Z : Points n | UnitPoints Z} := by
  simpa only [UnitPoints,mem_sphere_zero_iff_norm] using
    (isCompact_pi_infinite (s := fun _ : Fin n => Metric.sphere (0 : E) 1)
      (fun _ => isCompact_sphere _ _))

lemma distinct_near {X : Points n} (c : Configuration X) :
    ∀ᶠ Y in 𝓝 X, Function.Injective Y := by
  have h : ∀ᶠ Y in 𝓝 X, ∀ i j, i ≠ j → Y i ≠ Y j := by
    simp only [eventually_all]
    intro i j hij
    have a : Continuous (fun Y : Points n => Y i - Y j) :=
      (continuous_apply i).sub (continuous_apply j)
    have b : X i - X j ≠ 0 := sub_ne_zero.mpr (c.1.ne hij)
    filter_upwards [a.continuousAt.eventually_ne b] with Y hY using sub_ne_zero.mp hY
  filter_upwards [h] with Y hY using fun i j e => by_contra fun h' => hY i j h' e

/-- The comparison problem at fixed cap. -/
structure Capped (f : ℝ → ℝ) (q : ℝ) (X : Points 8) : Prop where
  hi : q < 1
  feasible : centerCap q X
  best : ∀ Y, centerCap q Y → Energy (dot f) X ≤ Energy (dot f) Y
  uniq : ∀ Y, centerCap q Y → Energy (dot f) Y ≤ Energy (dot f) X → shape X = shape Y

def Lowest (F : Points n → ℝ) (Y : Points n) : Prop :=
  UnitPoints Y ∧ ∀ Z : Points n, UnitPoints Z → F Y ≤ F Z

lemma lowest_exists (hf : ContDiff ℝ 3 f) (q H : ℝ) (c : UnitPoints X) :
    ∃ Y : Points 8, Lowest (aug f q H) Y := by
  have cont := (aug_smooth (n := 8) hf q H).continuous
  obtain ⟨Y,hY,e⟩ := (unit_compact 8).exists_isMinOn ⟨X,c⟩ cont.continuousOn
  exact ⟨Y,hY,isMinOn_iff.mp e⟩

lemma no_collision {Y : Points n} (c : UnitPoints Y) (m : MaxLe Y q) (hi : q < 1) :
    Configuration Y := by
  refine ⟨fun i j e => ?_,c⟩
  have ne (i j) (h : i < j) : Y i ≠ Y j := by
    intro eq
    have a := (m i j h).trans_lt hi
    rw [eq,real_inner_self_eq_norm_sq,c j,one_pow] at a
    exact lt_irrefl _ a
  rcases lt_trichotomy i j with h|h|h
  · exact (ne i j h e).elim
  · exact h
  · exact (ne j i h e.symm).elim

lemma locate (h507 : M507) (hf : ContDiff ℝ 3 f) (cap : Capped f q X) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ H in atTop, ∀ Y : Points 8, Lowest (aug f q H) Y →
      Configuration Y ∧ dist (shape X) (shape Y) < r := by
  let K := {Z : Points 8 | UnitPoints Z}
  let R (Y : Points 8) := Function.Injective Y ∧ dist (shape X) (shape Y) < r
  have cx := cap.feasible
  have c (i) : Continuous (rows (n := 8) q i) := (row_smooth q _).continuous
  have good (Y) (cy : Y ∈ K) (fy : ∀ i, rows q i Y ≤ 0)
      (my : ∀ Z ∈ K, (∀ i, rows q i Z ≤ 0) → Energy (dot f) Y ≤ Energy (dot f) Z) :
      ∀ᶠ Z in 𝓝 Y, R Z := by
    obtain ⟨maxY,sY⟩ := (feasible_iff _).mp fy
    have conf := no_collision cy maxY cap.hi
    have eq := cap.uniq _ ⟨conf,sY,maxY⟩ (my X cx.1.2 ((feasible_iff X).mpr ⟨cx.2.2,cx.2.1⟩))
    have d : Continuous (fun Z : Points 8 => dist (shape X) (shape Z)) :=
      continuous_const.dist shape_lipschitz.continuous
    have h : dist (shape X) (shape Y) < r := by rw [eq,dist_self]; exact hr
    exact (distinct_near conf).and ((d.tendsto Y).eventually (gt_mem_nhds h))
  have ev := global_near h507 (unit_compact 8) (base_smooth hf).continuous c
    ⟨X,cx.1.2,(feasible_iff X).mpr ⟨cx.2.2,cx.2.1⟩⟩ good
  filter_upwards [ev] with H h
  intro Y m
  have hy := h Y m.1 m.2
  exact ⟨⟨hy.1,m.1⟩,hy.2⟩

end Sphere.Proofs.M582Work
