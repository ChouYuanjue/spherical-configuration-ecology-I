import SphereWork.M866.Motion

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

abbrev Rel := ChordIndex 7 → ChordIndex 7 → Prop
abbrev DataSpace := ℝ × (ChordIndex 7 → EdgeSpace 7)

def grouping (p : Params) : Rel :=
  fun e j => gramEdges (chartSeven p) e = gramEdges (chartSeven p) j

open Classical in
def equations (R : Rel) (p : Params) : DataSpace :=
  (p.2 0,fun e j => if R e j then gramEdges (chartSeven p) e - gramEdges (chartSeven p) j else 0)

lemma equations_smooth (R : Rel) : ContDiff ℝ 1 (equations R) := by
  classical
  have a (e : ChordIndex 7) : ContDiff ℝ 1 (fun p => gramEdges (chartSeven p) e) :=
    (contDiff_pi.mp chart_smooth e.val.1).inner ℝ (contDiff_pi.mp chart_smooth e.val.2)
  have h : ContDiff ℝ 1 (fun p : Params => p.2 0) := by fun_prop
  apply h.prodMk
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  by_cases hR : R i j
  · simp only [ite_eq_left hR]
    exact (a i).sub (a j)
  · simp only [ite_eq_right hR]
    exact contDiff_const

lemma equations_zero {p : Params} (h : chartBounds7 p) : equations (grouping p) p = 0 := by
  classical
  apply Prod.ext h.1
  funext i j
  by_cases e : grouping p i j
  · exact (ite_eq_left e).trans (sub_eq_zero.mpr e)
  · exact ite_eq_right e

private lemma kernel_rel {p v : Params}
    (h : fderiv ℝ (equations (grouping p)) p v = 0) :
    v.2 0 = 0 ∧ edgeVelocity (chartSeven p) (fderiv ℝ chartSeven p v) ∈
      edgeClasses (chartSeven p) := by
  classical
  have d := along ((equations_smooth (grouping p)).differentiable one_ne_zero p) v
  rw [h] at d
  constructor
  · let L := ContinuousLinearMap.fst ℝ ℝ (ChordIndex 7 → EdgeSpace 7)
    have dh := L.hasFDerivAt.comp_hasDerivAt 0 d
    rw [map_zero] at dh
    have hz : HasDerivAt (fun t : ℝ => p.2 0 + t * v.2 0) 0 0 := dh
    have a := ((hasDerivAt_id' (0:ℝ)).mul_const (v.2 0)).const_add (p.2 0)
    simpa using a.unique hz
  · apply (mem_constant _ _).mpr
    intro i j he
    let pr : DataSpace →L[ℝ] (ChordIndex 7 → EdgeSpace 7) := ContinuousLinearMap.snd ℝ _ _
    let row : (ChordIndex 7 → EdgeSpace 7) →L[ℝ] EdgeSpace 7 := ContinuousLinearMap.proj i
    let col : EdgeSpace 7 →L[ℝ] ℝ := ContinuousLinearMap.proj j
    let L := col.comp (row.comp pr)
    have dh := L.hasFDerivAt.comp_hasDerivAt 0 d
    rw [map_zero] at dh
    have e (t : ℝ) : L (equations (grouping p) (p+t • v)) =
        gramEdges (chartSeven (p+t • v)) i - gramEdges (chartSeven (p+t • v)) j :=
      ite_eq_left (show grouping p i j from he)
    simp only [Function.comp_def,e] at dh
    exact sub_eq_zero.mp (((edge_deriv p v i).fun_sub (edge_deriv p v j)).unique dh)

/-- On the derivative kernel the complete edge velocity lies in the
intersection defining tangentRank7. It determines the parameter velocity. -/
theorem kernel_le {p : Params} (hb : chartBounds7 p) (hr : FullRank (chartSeven p)) :
    Module.finrank ℝ (fderiv ℝ (equations (grouping p)) p).ker ≤ tangentRank7 (chartSeven p) := by
  let K := (fderiv ℝ (equations (grouping p)) p).ker
  let X := chartSeven p
  let T := (vel X).comp ((fderiv ℝ chartSeven p).toLinearMap.comp K.subtype)
  have mem (v : K) : T v ∈ blockIntersection X :=
    ⟨Submodule.subset_span ⟨_,chart_tangent p v.val,rfl⟩,(kernel_rel v.property).2⟩
  let A := T.codRestrict (blockIntersection X) mem
  have hker : A.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply Subtype.ext
    exact motion_zero hb hr (kernel_rel v.property).1 (congrArg Subtype.val hv)
  exact LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)

end Sphere.Proofs.M866Work
