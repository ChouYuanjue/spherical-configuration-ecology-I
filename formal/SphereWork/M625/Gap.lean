/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/Gap.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. Keep the compact safe set and single-edge bound. Treat a two-parameter kernel and all sublevel sets near the unperturbed orbit.
-/
import SphereWork.M625.Restoration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology

lemma inner_lt {X : Points 7} (h : Configuration X) {i j} (hij : i ≠ j) :
    ⟪X i,X j⟫ < 1 :=
  (inner_lt_one_iff_real_of_norm_eq_one (h.2 i) (h.2 j)).mpr (h.1.ne hij)

private def safe (C : ℝ) : Set (Points 7) :=
  {X | (∀ i, ‖X i‖ = 1) ∧ ∀ i j, i < j → 1 ≤ C * (1-⟪X i,X j⟫)}

private lemma safe_compact (C : ℝ) : IsCompact (safe C) := by
  have hsph : IsCompact {x : E | ‖x‖ = 1} := by
    simpa [Metric.sphere,dist_zero_right] using isCompact_sphere (0:E) 1
  have h : IsCompact {X : Points 7 | ∀ i, ‖X i‖ = 1} :=
    isCompact_pi_infinite (s := fun _ : Fin 7 => {x : E | ‖x‖ = 1}) (fun _ => hsph)
  apply h.inter_right (t := {X : Points 7 | ∀ i j, i < j → 1 ≤ C * (1-⟪X i,X j⟫)})
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by fun_prop)

private lemma safe_config {C : ℝ} {X : Points 7} (h : X ∈ safe C) : Configuration X := by
  have ne {i j : Fin 7} (hij : i < j) (he : X i = X j) : False := by
    have hu := h.2 i j hij
    rw [he,real_inner_self_eq_norm_sq,h.1] at hu
    norm_num at hu
  refine ⟨fun i j he => ?_,h.1⟩
  exact le_antisymm (le_of_not_gt fun lt => ne lt he.symm) (le_of_not_gt fun lt => ne lt he)

private lemma energy_edge {X : Points 7} (h : Configuration X) {i j} (hij : i < j) :
    invOne ⟪X i,X j⟫ ≤ Energy (dot invOne) X := by
  have pos (a b : Fin 7) (hab : b ∈ Finset.univ.filter (fun b => a < b)) :
      0 ≤ dot invOne (X a) (X b) :=
    div_nonneg zero_le_one (sub_nonneg.mpr (inner_lt h (Finset.mem_filter.mp hab).2.ne).le)
  exact (Finset.single_le_sum (pos i) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ j,hij⟩)).trans
    (Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.univ.filter (fun b => a < b),
      dot invOne (X a) (X b)) (fun a _ => Finset.sum_nonneg (pos a)) (Finset.mem_univ i))


def total (L c : ℝ) (p : Plane × V) : ℝ :=
  Energy (dot (potential L c p.1)) p.2

theorem total_cont {L c : ℝ} {p : Plane × V} (h : Configuration p.2) :
    ContinuousAt (total L c) p := by
  unfold total Energy
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j hj
  change ContinuousAt (fun b : Plane × V => potential L c b.1 ⟪b.2 i,b.2 j⟫) p
  unfold potential tunedPent invOne steepPent balancePent
  have hn := sub_ne_zero.mpr (inner_lt h (Finset.mem_filter.mp hj).2.ne).ne'
  simp only [div_eq_mul_inv]
  fun_prop (disch := assumption)

theorem total_ge {L c : ℝ} {q : Plane} (hL : 0 < L)
    (hq : 0 < c+q.2 ∧ 0 < balancePent L (c+q.2)+q.1) (X : V) :
    Energy (dot invOne) X ≤ total L c (q,X) := by
  have he (t : ℝ) : invOne t ≤ potential L c q t := by
    unfold potential tunedPent steepPent
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hq.2.le (Real.exp_pos _).le))
      (le_add_of_nonneg_right (mul_nonneg hq.1.le
        (div_nonneg (Real.exp_pos _).le (pow_nonneg hL.le _))))
  unfold total Energy dot
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he ⟪X i,X j⟫

theorem action_shape (Q : O) (σ : Equiv.Perm I) (Y : V) :
    shape (diagonalAction Q σ Y) = shape Y :=
  (shape_eq_iff _ _).mpr ⟨Q,σ,fun _ => rfl⟩

theorem action_cfg (Q : O) (σ : Equiv.Perm I) {Y : V} (h : Configuration Y) :
    Configuration (diagonalAction Q σ Y) :=
  ⟨Q.injective.comp (h.1.comp σ.injective),fun i => by simp [h.2]⟩

theorem same_energy (f : ℝ → ℝ) {X Y : V} (he : shape X = shape Y) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q,σ,h⟩ := (shape_eq_iff _ _).mp he
  rw [show X = diagonalAction Q σ Y from funext h,diagonalAction_energy]

theorem shape_cover {δ : ℝ} (hδ : 0 < δ) {Y : V} (hy : shape Y = shape bipyramid) :
    ∀ᶠ Z in 𝓝 Y, Configuration Z → Covered δ Z := by
  obtain ⟨Q,σ,h⟩ := (shape_eq_iff _ _).mp hy.symm
  have ht : Tendsto (diagonalAction Q σ) (𝓝 Y) (𝓝 bipyramid) := by
    rw [show bipyramid = diagonalAction Q σ Y from funext h]
    exact (continuous_pi fun i => Q.continuous.comp (continuous_apply (σ i))).tendsto Y
  filter_upwards [ht.eventually (cover hδ)] with Z hz hZ
  obtain ⟨x,hx,he⟩ := hz (action_cfg _ _ hZ)
  exact ⟨x,hx,(action_shape _ _ _).symm.trans he⟩

def Located (L c δ : ℝ) (p : Plane × V) : Prop :=
  ∀ Y : V, Configuration Y → total L c (p.1,Y) ≤ total L c p → Covered δ Y

/-- All competitors with energy at most that of the moving reference
configuration are represented in the same small slice. -/
theorem localization {L c δ : ℝ} {W : Family} {P : Profile}
    (h : Model L c W P) (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 ((0:Plane),bipyramid), Located L c δ p := by
  let b : Plane × V := (0,bipyramid)
  let C := total L c b + 1
  have ht : ContinuousAt (total L c) b := total_cont h.minimum.1.1
  have hC : ∀ᶠ p in 𝓝 b, total L c p < C :=
    ht.eventually (gt_mem_nhds (lt_add_one _))
  have hu : ∀ᶠ p in 𝓝 b, ∀ Y ∈ safe C, Configuration Y →
      total L c (p.1,Y) ≤ total L c p → Covered δ Y := by
    apply (safe_compact C).eventually_forall_of_forall_eventually
    intro Y hY
    have hc := safe_config hY
    by_cases hs : shape Y = shape bipyramid
    · filter_upwards [(continuous_snd.tendsto (b,Y)).eventually (shape_cover hδ hs)] with y hy
      exact fun hcfg _ => hy hcfg
    have hlt : total L c b < total L c (b.1,Y) := by
      refine (h.minimum.1.2 Y hc).lt_of_ne ?_
      intro he
      exact hs (h.minimum.2 Y ⟨hc,fun Z hz => he.ge.trans (h.minimum.1.2 Z hz)⟩)
    have hf : ContinuousAt (fun y : (Plane × V) × V => total L c y.1) (b,Y) :=
      ht.tendsto.comp (continuous_fst.tendsto (b,Y))
    have hg : ContinuousAt (fun y : (Plane × V) × V => total L c (y.1.1,y.2)) (b,Y) :=
      (total_cont (L := L) (c := c) (p := (b.1,Y)) hc).tendsto.comp
        ((show Continuous (fun y : (Plane × V) × V => (y.1.1,y.2)) by fun_prop).tendsto (b,Y))
    filter_upwards [hf.eventually_lt hg hlt] with y hy _ he
    exact (hy.not_ge he).elim
  filter_upwards [hC,hu,(continuous_fst.tendsto b).eventually h.coefficients] with p hp hh hq
  intro Y hc he
  refine hh Y ⟨hc.2,fun i j hij => ?_⟩ hc he
  exact (div_le_iff₀ (sub_pos.mpr (inner_lt hc hij.ne))).mp
    ((energy_edge hc hij).trans ((total_ge h.L_pos hq Y).trans (he.trans hp.le)))

end Sphere.Proofs.M625
