import SphereWork.M815.M3.LocalUniqMain
import SphereWork.M815.GlueNormalize
import SphereWork.M815.Glue

/-!
# M815: final assembly of the local type and the main theorem

This file combines the canonical local uniqueness theorem of `M3.LocalUniqMain`
with the normalization bridge `GlueNormalize` and the sequential assembly
`Glue`.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks

namespace Sphere.Work.M815

/-- Canonical local type theorem: restricted minimizers `canon (r n)` with
`r n → rawP` eventually have exact type `C2v [1,2,4]`. -/
theorem glue_canon_local_type
    (hM320 : M320) (hM811 : M811) (hM814 : M814) (hM513 : M513) (hM514 : M514)
    (f : ℝ → ℝ) (hf : ∃ k, FiniteSpectrum f k)
    (a b : ℕ → ℝ) (r : ℕ → V6)
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hR : ∀ n, RestrictedMin f (a n) (b n) (canon (r n)))
    (hr : Tendsto r atTop (𝓝 rawP)) :
    ∀ᶠ n in atTop, HasType (canon (r n)) C2v [1, 2, 4] := by
  -- a fixed neighbourhood of `rawP` contained in the chart source and mapped
  -- into the chart source by `T`
  have hsrc_nhds : M3.chartHomeo.source ∈ 𝓝 rawP :=
    M3.chartHomeo.open_source.mem_nhds M3.rawP_mem_chartHomeo_source
  have hTcont : ContinuousAt M3.T rawP := M3.continuous_T.continuousAt
  have hTpre : M3.T ⁻¹' M3.chartHomeo.source ∈ 𝓝 rawP := by
    apply hTcont.preimage_mem_nhds
    simpa [M3.T_rawP] using hsrc_nhds
  have hboth : M3.chartHomeo.source ∩ M3.T ⁻¹' M3.chartHomeo.source ∈ 𝓝 rawP :=
    Filter.inter_mem hsrc_nhds hTpre
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hboth
  -- eventual positivity of `a` and `b`
  have hpos_ev : ∀ᶠ n in atTop, 0 < a n ∧ 0 < b n :=
    (tendsto_atTop.mp ha 1).and (tendsto_atTop.mp hb 1) |>.mono (fun n hn =>
      ⟨by linarith [hn.1], by linarith [hn.2]⟩)
  have hr_ball : ∀ᶠ n in atTop, dist (r n) rawP < δ :=
    (Metric.tendsto_nhds.mp hr) δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpos_ev.and (hr_ball.and
    (Filter.Eventually.of_forall fun _ => trivial)))
  -- reindex from `N`
  let a' : ℕ → ℝ := fun n => a (n + N)
  let b' : ℕ → ℝ := fun n => b (n + N)
  let r' : ℕ → V6 := fun n => r (n + N)
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop :=
    Filter.tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n : ℕ => n + N)
      (fun n => Nat.le_add_right n N) tendsto_id
  have ha' : Tendsto a' atTop atTop := ha.comp hshift
  have hb' : Tendsto b' atTop atTop := hb.comp hshift
  have hr' : Tendsto r' atTop (𝓝 rawP) := hr.comp hshift
  have hapos : ∀ n, 0 < a' n := fun n => (hN (n + N) (Nat.le_add_left N n)).1.1
  have hbpos : ∀ n, 0 < b' n := fun n => (hN (n + N) (Nat.le_add_left N n)).1.2
  have hrball : ∀ n, r' n ∈ Metric.ball rawP δ := by
    intro n
    have h := (hN (n + N) (Nat.le_add_left N n)).2.1
    simpa [r', Metric.mem_ball] using h
  have hsrc : ∀ n, r' n ∈ M3.chartHomeo.source := fun n => (hball (hrball n)).1
  have hTsrc : ∀ n, M3.T (r' n) ∈ M3.chartHomeo.source := fun n => (hball (hrball n)).2
  have hcfg' : ∀ n, Configuration (canon (r' n)) := fun n => (hR (n + N)).1
  have hmin' : ∀ n, ∀ Y : Points 7, Configuration Y → mirrorCount Y 1 →
      mirrorPenalty f (a' n) (b' n) (canon (r' n)) ≤ mirrorPenalty f (a' n) (b' n) Y :=
    fun n => (hR (n + N)).2.2
  have hz' : Tendsto (fun n => M3.G (r' n)) atTop (𝓝 0) := by
    have hGcont : ContinuousAt M3.G rawP := M3.contDiffAt_G.continuousAt
    have h := hGcont.tendsto.comp hr'
    simpa [Function.comp_def, M3.G_rawP] using h
  have hTfix := M3.local_unique_second_mirror hM811 hM814 hM513 hM514 hf
    ha' hb' hapos hbpos hcfg' hmin' hsrc hTsrc hz'
  -- exact type once `T (r' n) = r' n`
  obtain ⟨ε, hε, htype⟩ := M3.exists_eps_hasType_canon_fixedT_of hM320
  have hclose : ∀ᶠ n in atTop, dist (canon (r' n)) (designArc 0) < ε := by
    have hcont : Tendsto (fun n => canon (r' n)) atTop (𝓝 (canon rawP)) := canon_tendsto hr'
    have hlim : canon rawP = designArc 0 := M3.designArc0_eq_canon_rawP.symm
    have hd : Tendsto (fun n => dist (canon (r' n)) (designArc 0)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => dist (canon (r' n)) (canon rawP)) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hcont
      simpa [hlim] using h2
    filter_upwards [Metric.tendsto_nhds.mp hd ε hε] with n hn
    rw [Real.dist_eq] at hn
    linarith [(abs_lt.mp hn).2]
  have hev' : ∀ᶠ n in atTop, HasType (canon (r' n)) C2v [1, 2, 4] := by
    filter_upwards [hTfix, hclose] with n hTn hcn
    exact htype (r' n) (hcfg' n) hcn hTn
  -- transfer back from the shifted index
  rw [Filter.eventually_atTop] at hev' ⊢
  obtain ⟨M, hM⟩ := hev'
  refine ⟨M + N, fun n hn => ?_⟩
  have h := hM (n - N) (by omega)
  have hEq : n - N + N = n := by omega
  simpa [r', hEq] using h

/-- Local type component of M815: restricted minimizers converging in shape to
`designArc 0` eventually have type `C2v [1,2,4]`. -/
theorem glue_localTypeSeq_finiteSpectrum
    (hM320 : M320) (hM811 : M811) (hM814 : M814) (hM513 : M513) (hM514 : M514)
    (f : ℝ → ℝ) (hf : ∃ k, FiniteSpectrum f k) :
    LocalTypeSeq f := by
  apply glue_localTypeSeq_of_canon_fixed f
  intro a b r ha hb hR hr
  exact glue_canon_local_type hM320 hM811 hM814 hM513 hM514 f hf a b r ha hb hR hr

/-- Complete M815 from the localization and local-type components. -/
theorem glue_verifiedM815
    (hM320 : M320) (hM811 : M811) (hM814 : M814) (hM513 : M513) (hM514 : M514)
    (hM110 : M110) (hM201 : M201) (hM202 : M202) : M815 := by
  refine glue_m815_of_components ?_ ?_
  · intro f hf
    exact glue_locSeq_of_finiteSpectrum hM814 hf
  · intro f hf
    exact glue_localTypeSeq_finiteSpectrum hM320 hM811 hM814 hM513 hM514 f hf

end Sphere.Work.M815
