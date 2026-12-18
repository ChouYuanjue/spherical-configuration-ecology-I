/- Transfer to the fixed slice, adapted from SphereWork/M582/Capture.lean
   by @inertia42 (PR #848), 54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
import SphereWork.M564.Local
import SphereWork.M564.Symmetry

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open MeasureTheory


private lemma transfer {f : ℝ → ℝ} {X Y : Points 8} (m : Minimum (dot f) X)
    (c : Configuration Y) (e : shape X = shape Y) : Minimum (dot f) Y :=
  ⟨c,fun _ cz => (energy_shape f e).symm.trans_le (m.2 _ cz)⟩

private lemma fixed {μ : Measure ℝ} {s : ℝ} {v : V} (small : ‖v‖ < s)
    (m : Minimum (dot (Laplace μ)) (sliceMap B v)) (l : localConclusion s μ) :
    fixedSlice B v.val := by
  have nv : normalSlice B v.val := v.property
  refine ⟨nv,?_⟩
  intro Q σ h i
  obtain ⟨nw,ew,e⟩ := act nv h
  let w : V := ⟨_,nw⟩
  have eq : shape (sliceMap B w) = shape (sliceMap B v) :=
    (shape_eq_iff _ _).mpr ⟨Q.symm,σ,e⟩
  have c : Configuration (sliceMap B w) := by
    rw [show sliceMap B w = fun j => Q.symm (sliceMap B v (σ j)) from funext e]
    exact config_move m.1 _ _
  have z : w = v := (l v small m).2 w (ew.trans_lt small) (transfer m c eq.symm)
  exact Q.symm_apply_eq.mp (congrArg (fun u : V => u.val i) z)

private lemma chosen {s : ℝ} (hs : 0 < s) (h501 : M501) :
    ∃ d : ℝ, 0 < d ∧ ∀ Y : Points 8, Configuration Y → dist (shape Y) (shape B) < d →
      ∃ v : V, ‖v‖ < s ∧ shape Y = shape (sliceMap B v) ∧ Configuration (sliceMap B v) ∧
        (fixedSlice B v.val → HasType (sliceMap B v) D4d [8] ∧
          ∃ h ∈ Ioo (0:ℝ) 1, sliceMap B v = antiprism h) := by
  obtain ⟨r,_,hr,_,group,_⟩ := h501 _ _ _ _ configured full base_type
  have a : ∀ᶠ v in 𝓝 (0:V), ‖v‖ < min r s :=
    (continuous_norm.tendsto 0).eventually (gt_mem_nhds (by simpa using lt_min hr hs))
  have ev := a.and ((slice_config configured).and antiprism_near)
  obtain ⟨b,hb,near⟩ := Metric.eventually_nhds_iff.mp ev
  obtain ⟨d,hd,rep⟩ := align configured hb
  refine ⟨d,hd,fun Y cy e => ?_⟩
  obtain ⟨v,hv,eq⟩ := rep Y cy (by rwa [dist_comm])
  obtain ⟨p,c,ap⟩ := near (y := v) (by rwa [dist_zero_right])
  obtain ⟨r',s'⟩ := lt_min_iff.mp p
  exact ⟨v,s',eq,c,fun f => ⟨(group _ f r').2,ap f⟩⟩

theorem global_minima (h201 : M201) (h204 : M204) (h501 : M501) (h563 : M563)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (local_min : ∀ μ, smallMeasure μ r → localConclusion s μ) : M564 := by
  obtain ⟨d,hd,rep⟩ := chosen hs h501
  have p : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have b : ∀ᶠ ε in 𝓝 (0:ℝ), ε < r := gt_mem_nhds hr
  obtain ⟨ε,hε,lt,near⟩ := (p.and ((b.filter_mono nhdsWithin_le_nhds).and (h563 d hd))).exists
  refine ⟨ε,hε,fun μ small => ?_⟩
  have sm : smallMeasure μ r :=
    ⟨small.1,measure_mono_null (Ioi_subset_Ioi lt.le) small.2⟩
  have l := local_min μ sm
  obtain ⟨Y,m⟩ := laplace_min h201 h204 small.1
  obtain ⟨v,hv,eq,cv,sym⟩ := rep Y m.1 (near μ small Y m)
  have mv := transfer m cv eq
  obtain ⟨nondeg,unique⟩ := l _ hv mv
  obtain ⟨ty,h,hpos,e⟩ := sym (fixed hv mv l)
  refine ⟨h,hpos,?_⟩
  rw [← e]
  refine ⟨⟨⟨mv,?_⟩,nondeg⟩,ty⟩
  intro Z mZ
  obtain ⟨w,hw,ew,cw,_⟩ := rep Z mZ.1 (near μ small Z mZ)
  rwa [unique w hw (transfer mZ cw ew)] at ew

end Sphere.Proofs.M564Work
