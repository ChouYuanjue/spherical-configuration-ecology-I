import SphereWork.M618.Symmetry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Sphere.Proofs.M618Work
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

lemma energy_split (q : ℝ) (X : Points 7) :
    Energy (dot (halfBranch q)) X =
    Energy (dot invOne) X + q * Energy (dot Real.exp) X := by
  simp [Energy,dot,halfBranch,Finset.sum_add_distrib,Finset.mul_sum]

private lemma upper {q : ℝ} {X : Points 7} (hp : Configuration bipyramid)
    (hq : 0 < q) (hm : Minimum (dot (halfBranch q)) X) :
    Energy (dot invOne) X ≤ Energy (dot (halfBranch q)) bipyramid := by
  apply le_trans _ (hm.2 _ hp)
  rw [energy_split]
  exact le_add_of_nonneg_right (mul_nonneg hq.le (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))

lemma energy_cont {X : Points 7} (hx : Configuration X) :
    ContinuousAt (Energy (dot invOne)) X := by
  unfold Energy
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j hj
  unfold dot invOne
  have hh : ContinuousAt (fun Y : Points 7 => 1 - ⟪Y i,Y j⟫) X := by fun_prop
  exact continuousAt_const.div hh (sub_ne_zero.mpr (inner_lt hx
    (Finset.mem_filter.mp hj).2.ne).ne')

lemma near_energy (h6 : M606) {b : ℝ} (hb : Energy (dot invOne) bipyramid < b) :
    ∀ᶠ q in 𝓝 (0:ℝ), 0 < q → ∀ X : Points 7, Minimum (dot (halfBranch q)) X →
      Energy (dot invOne) X < b := by
  have ht : ContinuousAt (fun q => Energy (dot (halfBranch q)) bipyramid) 0 := by
    simp_rw [energy_split]; fun_prop
  have he := ht.eventually (gt_mem_nhds (show Energy (dot (halfBranch 0)) bipyramid < b by simpa [energy_split] using hb))
  filter_upwards [he] with q hq hpos X hm
  exact lt_of_le_of_lt (upper h6.2.1.1 hpos hm) hq

/-- Minima enter every neighbourhood of the whole unperturbed orbit.
A single energy bound gives a closed, collision-free compact set. -/
theorem localization (h6 : M606) {U : Set (Points 7)} (ho : IsOpen U)
    (hu : ∀ X, shape X = shape bipyramid → X ∈ U) :
    ∀ᶠ q in 𝓝 (0 : ℝ), 0 < q → ∀ X : Points 7, Minimum (dot (halfBranch q)) X → X ∈ U := by
  let C := Energy (dot invOne) bipyramid + 1
  have hC : Energy (dot invOne) bipyramid < C := by unfold C; linarith
  have hs : ∀ᶠ q in 𝓝 (0:ℝ), 0 < q → ∀ X : Points 7, Minimum (dot (halfBranch q)) X → X ∈ safe C := by
    filter_upwards [near_energy h6 hC] with q hb hp X hm
    refine ⟨hm.1.2,fun i j hij => ?_⟩
    exact (div_le_iff₀ (sub_pos.mpr (inner_lt hm.1 hij.ne))).mp
      ((energy_edge hm.1 hij).trans (hb hp X hm).le)
  by_cases hn : (safe C ∩ Uᶜ).Nonempty
  · obtain ⟨Y,hy,hmin⟩ := ((safe_compact C).inter_right ho.isClosed_compl).exists_isMinOn
      hn (f := Energy (dot invOne)) (fun _ h => (energy_cont (safe_config h.1)).continuousWithinAt)
    have hc := safe_config hy.1
    have hg : Energy (dot invOne) bipyramid < Energy (dot invOne) Y := by
      refine (h6.2.1.2 _ hc).lt_of_ne ?_
      intro eq
      exact hy.2 (hu _ (h6.2.2 _ ⟨hc,fun Z hz => eq.ge.trans (h6.2.1.2 Z hz)⟩))
    filter_upwards [hs,near_energy h6 hg] with q hq hlt hp X hm
    by_contra h
    exact not_lt_of_ge (hmin (show X ∈ safe C ∩ Uᶜ from ⟨hq hp X hm,h⟩)) (hlt hp X hm)
  · filter_upwards [hs] with q hq hp X hm
    exact Classical.byContradiction fun h => hn ⟨X,hq hp X hm,h⟩

end Sphere.Proofs.M618Work
