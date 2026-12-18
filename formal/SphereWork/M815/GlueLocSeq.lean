import SphereWork.M815.M1.Limit
import SphereWork.M815.Glue
import SphereWork.M815.Exclusion

/-!
# M815: sequential localization component from the accepted/helper limit lemmas

This file assembles the localization step `LocSeq f` from the auxiliary
lemmas in m1's `M1Core`/`M1Limit` files and the invariant/canonical facts in
`SphereWork.M815.Glue`.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks

namespace Sphere.Work.M815

lemma glue_shape_tendsto {X : ℕ → Points 7} {Y : Points 7}
    (h : Tendsto X atTop (𝓝 Y)) :
    Tendsto (fun n => shape (X n)) atTop (𝓝 (shape Y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  have hcoord : ∀ i : Fin 7, ∀ᶠ n in atTop, ‖X n i - Y i‖ < ε / 2 := by
    intro i
    have hcont : Continuous (fun Z : Points 7 => Z i) := continuous_apply i
    have hi : Tendsto (fun n => X n i) atTop (𝓝 (Y i)) :=
      (hcont.continuousAt.tendsto).comp h
    exact (Metric.tendsto_nhds.mp hi) (ε / 2) hhalf |>.mono (fun n hn => by
      simpa [dist_eq_norm] using hn)
  filter_upwards [Filter.eventually_all.mpr hcoord] with n hn
  have hdist : dist (shape (X n)) (shape Y) ≤ ε / 2 := by
    refine (shape_dist_le_iff (X n) Y (le_of_lt hhalf)).mpr ?_
    refine ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl (Fin 7), fun i => ?_⟩
    simpa using le_of_lt (hn i)
  linarith

/-- Localization of restricted minimizers to the shape of `designArc 0`,
derived from `M1Core.penalty_moment_bounds` and `M1Limit.limit_classify_canon`. -/
lemma glue_locSeq_of_finiteSpectrum (hM814 : M814) {f : ℝ → ℝ}
    (hf : ∃ k, FiniteSpectrum f k) : LocSeq f := by
  obtain ⟨k, hkSpec⟩ := hf
  obtain ⟨hk, w, lam, c, hpos, hfeq⟩ := finiteSpectrum_exists hkSpec
  obtain ⟨hw, hlam⟩ : (∀ j, 0 < w j) ∧ (∀ j, 0 < lam j) :=
    ⟨fun j => (hpos j).1, fun j => (hpos j).2⟩
  intro a b X ha hb hR
  -- Show that x n = dist (shape (X n)) (shape Pcfg) tends to zero.
  refine Filter.tendsto_of_subseq_tendsto ?_
  intro ns hns
  -- eventually a (ns n) > 0 and b (ns n) > 0
  have hevA : ∀ᶠ n in atTop, 0 < a (ns n) :=
    (tendsto_atTop.mp (ha.comp hns) 1) |>.mono (fun n hn => by
      simp only [Function.comp_apply] at hn; linarith)
  have hevB : ∀ᶠ n in atTop, 0 < b (ns n) :=
    (tendsto_atTop.mp (hb.comp hns) 1) |>.mono (fun n hn => by
      simp only [Function.comp_apply] at hn; linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hevA.and hevB)
  -- reindexed subsequence with strictly positive parameters everywhere
  let ns' : ℕ → ℕ := fun n => ns (n + N)
  have hns' : Tendsto ns' atTop atTop := by
    have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop :=
      Filter.tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n : ℕ => n + N)
        (fun n => Nat.le_add_right n N) tendsto_id
    exact hns.comp hshift
  have ha' : Tendsto (fun n => a (ns' n)) atTop atTop := ha.comp hns'
  have hb' : Tendsto (fun n => b (ns' n)) atTop atTop := hb.comp hns'
  have hR' : ∀ n, RestrictedMin f (a (ns' n)) (b (ns' n)) (X (ns' n)) :=
    fun n => hR (ns' n)
  have hposA : ∀ n, 0 < a (ns' n) := fun n => (hN (n + N) (Nat.le_add_left N n)).1
  have hposB : ∀ n, 0 < b (ns' n) := fun n => (hN (n + N) (Nat.le_add_left N n)).2
  -- Choose a canonical representative for each configuration.
  have hnorm : ∀ n, ∃ (Q : O) (σ : Equiv.Perm (Fin 7)) (r : V6),
      ∀ i, Q (X (ns' n) (σ i)) = canon r i := by
    intro n
    exact mirror_normalize (hR' n).1 (hR' n).2.1
  choose Q σ r hQs using hnorm
  -- Configuration and restricted-minimality transfer to `canon (r n)`.
  have hcfg : ∀ n, Configuration (canon (r n)) := by
    intro n
    have hEq : (fun i => Q n (X (ns' n) (σ n i))) = canon (r n) := by
      funext i; exact hQs n i
    rw [← hEq]
    exact (glue_configuration_orth_iff (fun i => X (ns' n) (σ n i)) (Q n)).mpr
      ((glue_configuration_perm_iff (X (ns' n)) (σ n)).mpr (hR' n).1)
  have hRcanon : ∀ n, RestrictedMin f (a (ns' n)) (b (ns' n)) (canon (r n)) := by
    intro n
    have hEq : (fun i => Q n (X (ns' n) (σ n i))) = canon (r n) := by
      funext i; exact hQs n i
    rw [← hEq]
    exact (glue_restrictedMin_orth_iff f (a (ns' n)) (b (ns' n))
      (fun i => X (ns' n) (σ n i)) (Q n)).mpr
      ((glue_restrictedMin_perm_iff f (a (ns' n)) (b (ns' n))
        (X (ns' n)) (σ n)).mpr (hR' n))
  -- Penalty moment bound.
  have hbound : ∀ n,
      a (ns' n) / 2 * ‖∑ i, canon (r n) i‖ ^ 2 +
        b (ns' n) / 2 * frameError (canon (r n)) ≤
      Energy (dot (extF c w lam)) Pcfg - energyLower k c w lam := by
    intro n
    exact penalty_moment_bounds hk hw hlam hfeq (hposA n) (hposB n)
      (hRcanon n).1 (hRcanon n).2.1 (hRcanon n).2.2
  -- Energy bound at `Pcfg`.
  have henergy : ∀ n,
      Energy (dot (extF c w lam)) (canon (r n)) ≤ Energy (dot (extF c w lam)) Pcfg := by
    intro n
    have hle : mirrorPenalty f (a (ns' n)) (b (ns' n)) (canon (r n)) ≤
        mirrorPenalty f (a (ns' n)) (b (ns' n)) Pcfg :=
      (hRcanon n).2.2 Pcfg Pcfg_config Pcfg_mirrorCount
    have hP : mirrorPenalty f (a (ns' n)) (b (ns' n)) Pcfg =
        Energy (dot f) Pcfg := Pcfg_penalty f (a (ns' n)) (b (ns' n))
    have hnn : 0 ≤ a (ns' n) / 2 * ‖∑ i, canon (r n) i‖ ^ 2 +
        b (ns' n) / 2 * frameError (canon (r n)) := by
      refine add_nonneg ?_ ?_
      · exact mul_nonneg (le_of_lt (div_pos (hposA n) (by norm_num))) (sq_nonneg _)
      · exact mul_nonneg (le_of_lt (div_pos (hposB n) (by norm_num))) (frameError_nonneg _)
    have hEf : Energy (dot f) (canon (r n)) ≤ Energy (dot f) Pcfg := by
      rw [hP] at hle
      unfold mirrorPenalty at hle
      linarith
    have h1 : Energy (dot f) (canon (r n)) =
        Energy (dot (extF c w lam)) (canon (r n)) :=
      energy_eq_extF hfeq (hcfg n)
    have h2 : Energy (dot f) Pcfg = Energy (dot (extF c w lam)) Pcfg :=
      energy_eq_extF hfeq Pcfg_config
    rw [h1, h2] at hEf
    exact hEf
  -- Extract a convergent subsequence of the raw coordinates.
  obtain ⟨φ, r0, hφ, hlim, hpb, hshape⟩ :=
    limit_classify_canon hM814 hk c w lam hw hlam ha' hb' hcfg hbound henergy
  -- `canon (r (φ j))` converges to `canon r0`, whose shape is `shape Pcfg`.
  have hcanon_lim : Tendsto (fun j => canon (r (φ j))) atTop (𝓝 (canon r0)) :=
    canon_tendsto hlim
  have hshape_lim : Tendsto (fun j => shape (canon (r (φ j)))) atTop
      (𝓝 (shape (canon r0))) := glue_shape_tendsto hcanon_lim
  have hshape_P : shape (canon r0) = shape Pcfg := hshape
  have hdist_canon : Tendsto
      (fun j => dist (shape (canon (r (φ j)))) (shape Pcfg)) atTop (𝓝 0) := by
    have := (tendsto_iff_dist_tendsto_zero.mp hshape_lim)
    rwa [hshape_P] at this
  -- Transfer back from `canon (r ·)` to `X (ns' ·)`.
  have hshape_eq_canon : ∀ n, shape (X (ns' n)) = shape (canon (r n)) := by
    intro n
    apply (shape_eq_iff (X (ns' n)) (canon (r n))).mpr
    refine ⟨(Q n).symm, (σ n).symm, fun i => ?_⟩
    have h := hQs n (((σ n).symm) i)
    have h' : Q n (X (ns' n) i) = canon (r n) (((σ n).symm) i) := by simpa using h
    have hc := congrArg (Q n).symm h'
    simpa using hc
  have hdist_eq : ∀ n,
      dist (shape (X (ns' n))) (shape Pcfg) =
        dist (shape (canon (r n))) (shape Pcfg) := by
    intro n; rw [hshape_eq_canon n]
  -- Produce the required further subsequence of `ns`.
  refine ⟨fun j => φ j + N, ?_⟩
  have hfun : (fun j => dist (shape (X (ns (φ j + N)))) (shape Pcfg)) =
      fun j => dist (shape (canon (r (φ j)))) (shape Pcfg) := by
    funext j
    have := hdist_eq (φ j)
    simpa [ns'] using this
  rw [hfun]
  exact hdist_canon

end Sphere.Work.M815
