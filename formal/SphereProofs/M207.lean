import SphereTasks.Part2
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

namespace Sphere.Proofs
open Sphere.Tasks

namespace M207Aux

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {v : ℝ → V d} {μ : Measure ℝ} {D : Set ℝ}

/-- A functional bounded by its own mean attains the bound at every support point. -/
lemma at_support [IsProbabilityMeasure μ] (hμ : μ (Set.Iic 0) = 0)
    (hv : Integrable v μ) (hc : ∀ x : ℝ, 0 < x → ContinuousAt v x)
    (u : V d) (hle : ∀ x : ℝ, 0 < x → ⟪u,v x⟫ ≤ ⟪u,∫ t, v t ∂μ⟫)
    {x : ℝ} (hx : x ∈ SupportPos μ) :
    ⟪u,v x⟫ = ⟪u,∫ t, v t ∂μ⟫ := by
  let L := InnerProductSpace.toDual ℝ (V d) u
  let c := L (∫ t, v t ∂μ)
  have hpos : ∀ᵐ z ∂μ, 0 < z := by
    rw [ae_iff]
    simpa only [not_lt] using! hμ
  have hnn : 0 ≤ᵐ[μ] fun z => c - L (v z) := by
    filter_upwards [hpos] with z hz
    exact sub_nonneg.mpr (hle z hz)
  have he : ∫ z, c - L (v z) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) (L.integrable_comp hv), L.integral_comp_comm hv]
    simp [c]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn
    ((integrable_const _).sub (L.integrable_comp hv))).mp he
  refine (hle x hx.1).eq_or_lt.resolve_right ?_
  intro hlt
  have hnb : ∀ᶠ z in 𝓝 x, L (v z) < c :=
    (L.continuous.continuousAt.comp (hc x hx.1)).eventually (gt_mem_nhds hlt)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnb
  apply hx.2 r hr
  refine measure_mono_null ?_ (ae_iff.mp hae)
  intro z hz
  exact (sub_pos.mpr (hball hz)).ne'

/-- Having witnesses in every direction makes the center an ordinary interior point.
    The tube lemma makes the strict directional inequalities uniform near the center. -/
lemma inside {m : V d} (S : Finset ℝ) (hs : S.Nonempty)
    (hw : ∀ u ∈ Metric.sphere (0 : V d) 1, ∃ t ∈ S, ⟪u,m⟫ < ⟪u,v t⟫) :
    m ∈ interior (convexHull ℝ (v '' (S : Set ℝ))) := by
  let N := ⋃ t ∈ S, {p : V d × V d | ⟪p.1,p.2⟫ < ⟪p.1,v t⟫}
  have ho : IsOpen N := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_lt (continuous_fst.inner continuous_snd) (continuous_fst.inner continuous_const)
  have hsub : Metric.sphere (0 : V d) 1 ×ˢ {m} ⊆ N := by
    rintro ⟨u,y⟩ ⟨hu,hy⟩
    change y = m at hy
    subst y
    obtain ⟨t,ht,hlt⟩ := hw u hu
    exact Set.mem_iUnion₂.mpr ⟨t,ht,hlt⟩
  obtain ⟨U,W,_,hoW,hU,hW,hUW⟩ :=
    generalized_tube_lemma (isCompact_sphere _ _) isCompact_singleton ho hsub
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (hoW.mem_nhds (hW (Set.mem_singleton m))) ?_
  intro y hy
  by_contra hn
  obtain ⟨L,b,hb,hby⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((S.finite_toSet.image v).isClosed_convexHull ℝ) hn
  obtain ⟨u,rfl⟩ := (InnerProductSpace.toDual ℝ (V d)).surjective L
  have hh (t : ℝ) (ht : t ∈ S) : ⟪u,v t⟫ < ⟪u,y⟫ :=
    (hb _ (subset_convexHull ℝ _ ⟨t,ht,rfl⟩)).trans hby
  have hu : u ≠ 0 := by
    obtain ⟨t,ht⟩ := hs
    intro he
    simpa [he] using hh t ht
  have hunit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : V d) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  obtain ⟨t,ht,hlt⟩ := Set.mem_iUnion₂.mp
    (hUW (show (‖u‖⁻¹ • u,y) ∈ U ×ˢ W from ⟨hU hunit,hy⟩))
  change ⟪‖u‖⁻¹ • u,y⟫ < ⟪‖u‖⁻¹ • u,v t⟫ at hlt
  rw [real_inner_smul_left,real_inner_smul_left] at hlt
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (hh t ht).le (by positivity))) hlt

end M207Aux

open M207Aux

theorem verifiedM207 : M207 := by
  classical
  intro d v μ D _ hd h1 hμ hv hn hD _ hz
  let _ : IsProbabilityMeasure μ := ⟨h1⟩
  let m := ∫ t, v t ∂μ
  have hc (x : ℝ) (hx : 0 < x) := (hd x hx).continuousAt
  let U (t : ℝ) := {u : V d | ⟪u,m⟫ < ⟪u,v t⟫}
  have cover : Metric.sphere (0 : V d) 1 ⊆ ⋃ t ∈ D, U t := by
    intro u hu
    have hu0 : u ≠ 0 := by intro e; simp [e] at hu
    by_contra h
    have hle (x : ℝ) (hx : 0 < x) : ⟪u,v x⟫ ≤ ⟪u,m⟫ := by
      by_contra! hlt
      have he : ∀ᶠ t in 𝓝 x, ⟪u,m⟫ < ⟪u,v t⟫ :=
        (continuousAt_const.inner (hc x hx)).eventually (lt_mem_nhds hlt)
      obtain ⟨t,ht,hut⟩ := ((mem_closure_iff_frequently.mp (hD hx)).and_eventually he).exists
      exact h (Set.mem_iUnion₂.mpr ⟨t,ht,hut⟩)
    obtain ⟨a,ha,hs⟩ := hn
    let g := fun t => ⟪u,v t⟫ + (-⟪u,m⟫)
    have hbd := hz u hu0 (-⟪u,m⟫) _ a (fun _ => 2) ha
    have hsum : (∑ _ : Fin (d/2+1), (2 : ℕ)) ≤ d := by
      apply hbd
      intro i
      have he : ⟪u,v (a i)⟫ = ⟪u,m⟫ := at_support hμ hv hc u hle (hs i)
      have hmax : IsLocalMax g (a i) := by
        filter_upwards [Ioi_mem_nhds (hs i).1] with y hy
        exact add_le_add_left ((hle y hy).trans he.ge) _
      refine ⟨(hs i).1,by decide,?_⟩
      intro j hj
      have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl
      · simp [he]
      · rw [iteratedDeriv_one]
        exact hmax.deriv_eq_zero
    simp at hsum
    omega
  obtain ⟨T,hT,hf,ht⟩ := (isCompact_sphere _ _).elim_finite_subcover_image
    (c := U) (fun _ _ => isOpen_lt (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) cover
  obtain ⟨t₀,h₀⟩ := (mem_closure_iff_frequently.mp (hD (show (1 : ℝ) ∈ Set.Ioi 0 by
    norm_num))).exists
  refine ⟨insert t₀ hf.toFinset,?_,inside _ (Finset.insert_nonempty _ _) ?_⟩
  · intro t ht'
    rcases Finset.mem_insert.mp ht' with rfl|h
    · exact h₀
    · exact hT (hf.mem_toFinset.mp h)
  · intro u hu
    obtain ⟨t,h,hlt⟩ := Set.mem_iUnion₂.mp (ht hu)
    exact ⟨t,Finset.mem_insert_of_mem (hf.mem_toFinset.mpr h),hlt⟩

end Sphere.Proofs
