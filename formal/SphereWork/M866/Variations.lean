/- Doubling the upper triangle, generalized from Move.lean to variations.
   Adapted from SphereWork/M506/ by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0. -/
import SphereWork.M866.Move

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

abbrev PairFun := Fin 7 → Fin 7 → ℝ

private def pairs (F : PairFun) :=
  ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j

private lemma doubled (F : PairFun) (h : ∀ i j, F i j = F j i) :
    pairs F + pairs F = ∑ i, ∑ j, if i = j then 0 else F i j := by
  let e (i j : Fin 7) := if i < j then F i j else 0
  have h' : pairs F = ∑ i, ∑ j, e i j := by simp only [pairs,e,Finset.sum_filter]
  have he (i j : Fin 7) : (if i = j then 0 else F i j) = e i j + e j i := by
    rcases lt_trichotomy i j with hn|hn|hn
    · simp [e,hn,hn.ne,hn.not_gt]
    · simp [hn,e]
    · simp [e,hn,hn.ne',hn.not_gt,h i j]
  simp only [h',he,Finset.sum_add_distrib]
  exact congrArg ((∑ i, ∑ j, e i j) + ·) Finset.sum_comm

private lemma pairs_perm (σ : Perm) {F G : PairFun}
    (e : ∀ i j, F i j = G (σ i) (σ j)) (h : ∀ i j, G i j = G j i) :
    pairs F = pairs G := by
  have hf (i j) : F i j = F j i := by rw [e,e,h]
  have hs : pairs F + pairs F = pairs G + pairs G := by
    rw [doubled _ hf,doubled _ h,← Equiv.sum_comp σ (fun i => ∑ j, if i = j then 0 else G i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp σ (fun j => if σ i = j then 0 else G (σ i) j)]
    simp only [e,EmbeddingLike.apply_eq_iff_eq]
  linarith

variable (Q : O) (σ : Perm) (X v : P) (f : ℝ → ℝ)

lemma move_edge (i j : Fin 7) :
    edgeD (move Q σ X) (move Q σ v) i j = edgeD X v (σ i) (σ j) := by
  simp only [edgeD,move,Q.inner_map_map]

private lemma edge_flip (i j : Fin 7) : edgeD X v i j = edgeD X v j i := by
  unfold edgeD
  rw [real_inner_comm (v i),real_inner_comm (X i),add_comm]

lemma move_first : firstVar f (move Q σ X) (move Q σ v) = firstVar f X v := by
  unfold firstVar
  apply pairs_perm σ
  · intro i j
    simp only [move_edge,move,Q.inner_map_map]
  · intro i j
    rw [edge_flip,real_inner_comm (X i)]

lemma move_second : secondVar f (move Q σ X) (move Q σ v) = secondVar f X v := by
  unfold secondVar
  apply pairs_perm σ
  · intro i j
    simp only [move_edge,move,Q.inner_map_map,Q.norm_map]
  · intro i j
    rw [edge_flip,real_inner_comm (X i),real_inner_comm (v i),add_comm (‖v i‖^2)]

lemma move_grouped : groupedD (move Q σ X) (move Q σ v) = groupedD X v := by
  classical
  have e (A B : P) (t : ℝ) :
      groupedD A B t = pairs (fun i j => if ⟪A i,A j⟫ = t then edgeD A B i j else 0) := by
    simp only [groupedD,pairs,Finset.sum_filter,ite_and]
  funext t
  rw [e,e]
  apply pairs_perm σ
  · intro i j
    simp only [move_edge,move,Q.inner_map_map]
  · intro i j
    rw [edge_flip,real_inner_comm (X i)]

end Sphere.Proofs.M866Work
