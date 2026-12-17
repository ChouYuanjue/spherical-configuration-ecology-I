import SphereTasks.Part8C
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

namespace Sphere.Proofs
open Sphere.Tasks
open MeasureTheory
open scoped RealInnerProductSpace

namespace M867
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section

private abbrev Perm7 := Equiv.Perm (Fin 7)
private abbrev Param := Vec 6 × Vec 6

private def table (σ : Perm7) (p : Param) : EdgeSpace 7 :=
  fun e => ⟪chartSeven p (σ e.val.1),chartSeven p (σ e.val.2)⟫

private theorem chart_diff (i : Fin 7) :
    Differentiable ℝ (fun p : Param => chartSeven p i) := by
  cases i using Fin.cases with
  | zero => exact differentiable_const _
  | succ i =>
    change Differentiable ℝ (fun p : Param =>
      (1 + p.1 i ^ 2 + p.2 i ^ 2)⁻¹ •
        xyz (2*p.1 i) (2*p.2 i) (1-p.1 i ^ 2-p.2 i ^ 2))
    have hg : Differentiable ℝ (fun p : Param => 1 + p.1 i ^ 2 + p.2 i ^ 2) := by fun_prop
    refine (hg.inv (fun p => ?_)).smul ?_
    · positivity
    apply (differentiable_piLp 2).mpr
    intro j
    fin_cases j <;> simp [xyz] <;> fun_prop

private theorem table_diff (σ : Perm7) : Differentiable ℝ (table σ) :=
  differentiable_pi.mpr fun _ => (chart_diff _).inner ℝ (chart_diff _)

private theorem small_union {ι E : Type} [Finite ι] [MetricSpace E]
    (T : ι → Set E) {u : ENNReal} (hu : 0 < u) (h : ∀ i, dimH (T i) < u) :
    dimH (⋃ i, T i) < u := by
  classical
  rw [dimH_iUnion]
  cases isEmpty_or_nonempty ι with
  | inl h0 => simp [hu]
  | inr h1 =>
    obtain ⟨i,_,hi⟩ := Set.exists_max_image Set.univ (fun i => dimH (T i))
      (Set.finite_univ) Set.univ_nonempty
    exact (iSup_le fun j => hi j (Set.mem_univ _)).trans_lt (h i)

/-- A projection onto the image of the derivative has open image locally. -/
private theorem rank_dim {m} {U : Set (Vec m)} (F : Vec m → EdgeSpace 7)
    {a : Vec m} (ha : U ∈ 𝓝 a) (hf : ContDiffAt ℝ 1 F a) :
    (Module.finrank ℝ (fderiv ℝ F a).toLinearMap.range : ENNReal) ≤ dimH (F '' U) := by
  let T := (fderiv ℝ F a).toLinearMap.range
  obtain ⟨g,hg⟩ := LinearMap.exists_extend (p:=T) (LinearMap.id : T →ₗ[ℝ] T)
  let G := g.toContinuousLinearMap
  have hd := G.hasStrictFDerivAt.comp a
    (hf.hasStrictFDerivAt (hf.differentiableAt (by norm_num)).hasFDerivAt (by norm_num))
  have he : (G.comp (fderiv ℝ F a)).toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro z
    obtain ⟨x,hx⟩ := z.property
    refine ⟨x,?_⟩
    change g ((fderiv ℝ F a).toLinearMap x) = z
    rw [hx]
    exact LinearMap.congr_fun hg z
  have hm : (G ∘ F) '' U ∈ 𝓝 ((G ∘ F) a) := by
    change _ ∈ 𝓝 (G (F a))
    rw [← hd.map_nhds_eq_of_surj he]
    exact image_mem_map ha
  have hi := Real.dimH_of_mem_nhds hm
  rw [Set.image_comp] at hi
  exact hi.symm.le.trans (G.lipschitzWith.dimH_image_le _)

private theorem smooth {m} {Y : Vec m → Points 7} {a : Vec m} (h : AnalyticAt ℝ Y a) :
    ContDiffAt ℝ 1 (fun x => gramEdges (Y x)) a := by
  have hc : ContDiffAt ℝ 1 Y a := h.contDiffAt
  refine contDiffAt_pi.mpr fun e => ?_
  exact (contDiffAt_pi.mp hc e.val.1).inner ℝ (contDiffAt_pi.mp hc e.val.2)

private theorem covered (hM : M866) {X : Points 7} (h : smallSeven X)
    (hp : persistentAt X) (hr : (repeatedEdges X).Nonempty) :
    ∃ b σ p, p ∈ jointSet (tangentRank7 X) b ∧ table σ p = gramEdges X := by
  obtain ⟨b,p,hp',he⟩ := hM.1 X h hp hr
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff _ _).mp he
  refine ⟨b,σ,p,hp',?_⟩
  funext e
  unfold table gramEdges
  rw [hσ,hσ,Q.inner_map_map]

end

end M867

theorem verifiedM867 (hM851 : M851) (hM852 : M852) (hM854 : M854) (hM857 : M857) (hM866 : M866) : M867 := by
  intro hstrict m U Y f hY hs e l hel
  by_contra! bad
  classical
  let S := {a | stableGrouping U Y a}
  have hS := hM851 7 m U Y f hY
  have hne : S.Nonempty := by
    obtain ⟨a,ha⟩ := hY.2.2.1
    by_contra! he
    have h : a ∈ closure S := hS.2 ha
    simp [he] at h
  have hsmall (a) (ha : a ∈ S) := hs a ha.1
  have hp (a) (ha : a ∈ S) : persistentAt (Y a) := ⟨m,U,Y,f,a,hY,ha,rfl⟩
  have hr (a) (ha : a ∈ S) : (repeatedEdges (Y a)).Nonempty :=
    ⟨e,l,hel,bad a ha.1⟩
  let R := fun a => tangentRank7 (Y a)
  have hb (a) (ha : a ∈ S) : 2 ≤ R a ∧ R a ≤ 8 :=
    (hM857 (Y a) (hsmall a ha) (hp a ha)).2.2.2 (hr a ha)
  have hf : (R '' S).Finite :=
    (Set.finite_Icc 2 8).subset (by rintro _ ⟨a,ha,rfl⟩;exact hb a ha)
  obtain ⟨_,⟨a,ha,rfl⟩,hmax⟩ := Set.exists_max_image (R '' S) id hf (hne.image R)
  let F := fun x => gramEdges (Y x)
  have hg := (hM852 7 m U Y f hY a ha).2
  have he : (fderiv ℝ F a).toLinearMap.range = blockIntersection (Y a) :=
    SetLike.coe_injective hg
  have hlow := M867.rank_dim F (hS.1.mem_nhds ha) (M867.smooth (hY.2.2.2 a ha.1).1)
  rw [he] at hlow
  change (R a : ENNReal) ≤ dimH (F '' S) at hlow
  let J := ↥(Set.Icc 2 (R a))
  let T := fun i : J × Bool × M867.Perm7 =>
    M867.table i.2.2 '' jointSet i.1.val i.2.1
  have cover : F '' S ⊆ ⋃ i, T i := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨b,σ,p,hp',he'⟩ := M867.covered hM866 (hsmall y hy) (hp y hy) (hr y hy)
    let j : J := ⟨R y,(hb y hy).1,hmax _ ⟨y,hy,rfl⟩⟩
    exact Set.mem_iUnion.mpr ⟨⟨j,b,σ⟩,p,hp',he'⟩
  have ht : dimH (⋃ i, T i) < (R a : ENNReal) := by
    refine M867.small_union T (by exact_mod_cast (show 0 < R a by have := hb a ha;omega)) ?_
    intro i
    have hi : i.1.val ≤ R a := i.1.property.2
    have ht := hstrict _ i.1.property.1 (hi.trans (hb a ha).2) i.2.1
    exact ((M867.table_diff i.2.2).differentiableOn.dimH_image_le).trans_lt
      (ht.trans_le (Nat.cast_le.mpr hi))
  exact ht.not_ge (hlow.trans (dimH_mono cover))

end Sphere.Proofs
