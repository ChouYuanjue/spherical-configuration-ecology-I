/- Tangent and grouped-rank calculations. The original file credits GPT-6.3 Astra Persistent for these parts.
   Adapted from SphereProofs/M857.lean by @ChouYuanjue (PR #774),
   fef74850325eb32afb32e7ed56f59e0de54aff0b, CC BY-NC 4.0. -/
/- Identify the grouped image dimension with the public control rank.
   Adapted from SphereProofs/M865.lean by @ChouYuanjue (PR #678),
   fef74850325eb32afb32e7ed56f59e0de54aff0b, CC BY-NC 4.0. -/
import SphereTasks.Part8C
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Module
variable {n : ℕ}

private def radial (X : Points n) : Points n →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := ⟪X i,v i⟫
  map_add' v w := by ext i; simp [inner_add_right]
  map_smul' a v := by ext i; simp [real_inner_smul_right]

private theorem radial_ker (X v : Points n) :
    v ∈ (radial X).ker ↔ Tangent X v := LinearMap.mem_ker.trans funext_iff

def vel (X : Points n) : Points n →ₗ[ℝ] EdgeSpace n where
  toFun := edgeVelocity X
  map_add' v w := by
    funext e
    simp [edgeVelocity,edgeD,inner_add_right,inner_add_left]
    ring
  map_smul' a v := by
    funext e
    simp [edgeVelocity,edgeD,real_inner_smul_right,real_inner_smul_left]
    ring

private theorem gram_image (X : Points n) :
    gramTangent X = (radial X).ker.map (vel X) := by
  unfold gramTangent
  conv_rhs => rw [← Submodule.span_eq ((radial X).ker.map (vel X))]
  congr 1
  ext b
  change (∃ v, Tangent X v ∧ b = edgeVelocity X v) ↔ _
  simp only [SetLike.mem_coe,Submodule.mem_map,radial_ker]
  exact exists_congr fun v => and_congr_right fun _ => eq_comm


private def totals (X : Points n) : EdgeSpace n →ₗ[ℝ] (ℝ → ℝ) where
  toFun b t := ∑ e ∈ Finset.univ.filter (fun e => gramEdges X e = t), b e
  map_add' x y := by funext t; simp [Finset.sum_add_distrib]
  map_smul' a b := by funext t; simp [Finset.mul_sum]

private theorem totals_apply (X v : Points n) :
    totals X (edgeVelocity X v) = groupedD X v := by
  funext t
  let p := fun e : Fin n × Fin n => e.1 < e.2
  let f := fun e : Fin n × Fin n =>
    if ⟪X e.1,X e.2⟫ = t then edgeD X v e.1 e.2 else 0
  have h := Finset.sum_subtype (p:=p) (F:=inferInstanceAs (Fintype (ChordIndex n))) (Finset.univ.filter p)
    (by intro e; simp) f
  change (∑ e ∈ Finset.univ.filter (fun e => gramEdges X e = t), edgeVelocity X v e)
    = groupedD X v t
  rw [Finset.sum_filter]
  change (∑ e : Subtype p, f e.val) = _
  rw [← h,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [f,groupedD,Finset.sum_filter,ite_and]

theorem mem_constant (s : ChordIndex n → ChordIndex n → Prop) (b : EdgeSpace n) :
    b ∈ constantOnEdges s ↔ ∀ i j, s i j → b i = b j := by
  refine ⟨?_, fun h => Submodule.subset_span h⟩
  intro hb
  induction hb using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun _ _ _ => rfl
  | add _ _ _ _ ih ik =>
    intro i j h
    simp only [Pi.add_apply, ih i j h, ik i j h]
  | smul _ _ _ ih =>
    intro i j h
    simp only [Pi.smul_apply, ih i j h]

private theorem control_rank (X : Points 7) :
    groupControl X = finrank ℝ ((gramTangent X).map (totals X)) := by
  rw [gramTangent,Submodule.map_span]
  unfold groupControl
  apply congrArg (fun s : Set (ℝ → ℝ) => finrank ℝ (Submodule.span ℝ s))
  ext b
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,totals_apply X v⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,totals_apply X v⟩

theorem group_max {X : Points 7} {r}
    (h : EdgeRank X r) : r ≤ groupControl X := by
  let V := (gramTangent X).map (totals X)
  obtain ⟨v,hv,hi⟩ := h
  let b : Fin r → V := fun i => ⟨groupedD X (v i),edgeVelocity X (v i),
    Submodule.subset_span ⟨v i,hv i,rfl⟩,totals_apply X (v i)⟩
  have hb : LinearIndependent ℝ b := LinearIndependent.of_comp V.subtype hi
  rw [control_rank]
  simpa using hb.fintype_card_le_finrank

theorem group_min (X : Points 7) :
    EdgeRank X (groupControl X) := by
  rw [control_rank]
  let V := (gramTangent X).map (totals X)
  let b := Module.finBasis ℝ V
  have hv (i) : ∃ v, Tangent X v ∧ groupedD X v = (b i).val := by
    obtain ⟨x,hx,he⟩ := (b i).property
    rw [gram_image] at hx
    obtain ⟨v,hv,rfl⟩ := hx
    exact ⟨v,(radial_ker X v).mp hv,(totals_apply X v).symm.trans he⟩
  choose v hv he using hv
  refine ⟨v,hv,?_⟩
  simp_rw [he]
  exact b.linearIndependent.map' V.subtype (LinearMap.ker_eq_bot.mpr V.subtype_injective)

theorem full (hM855 : M855) {X} (h : smallSeven X) : FullRank X := by
  let i : Fin 4 → Fin 7 := Fin.castLE (by decide)
  have hi : Function.Injective i := Fin.castLE_injective _
  rw [FullRank,eq_top_iff,← (show Submodule.span ℝ (Set.range (X ∘ i)) = ⊤ from
    (hM855 X h).2.1 i hi)]
  exact Submodule.span_mono (Set.range_comp_subset_range _ _)

theorem rank_eq (h857 : M857) {X} (hx : smallSeven X) (hp : persistentAt X) :
    groupControl X = tangentRank7 X := by
  obtain ⟨lo,hi,_⟩ := h857 X hx hp
  refine le_antisymm (le_of_not_gt fun h => hi ?_) (group_max lo)
  obtain ⟨v,hv,li⟩ := group_min X
  let i : Fin (tangentRank7 X + 1) → Fin (groupControl X) := Fin.castLE h
  exact ⟨v ∘ i,fun _ => hv _,li.comp i (Fin.castLE_injective h)⟩

end Sphere.Proofs.M866Work
