import SphereWork.M866.Transport

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {X : P} (Q : O) (σ : Perm)

/-- Transport unordered edges without specifying an orientation for
the image. The reverse reindexing is only needed on class-constant data. -/
def reindex (e : ChordIndex 7) : ChordIndex 7 :=
  if h : σ e.val.1 < σ e.val.2 then ⟨(σ e.val.1,σ e.val.2),h⟩
  else ⟨(σ e.val.2,σ e.val.1),lt_of_le_of_ne (le_of_not_gt h) (σ.injective.ne e.property.ne')⟩

lemma move_gram (X : P) (e : ChordIndex 7) :
    gramEdges (move Q σ X) e = gramEdges X (reindex σ e) := by
  unfold reindex
  split
  · exact Q.inner_map_map _ _
  · exact (Q.inner_map_map _ _).trans (real_inner_comm _ _)

private lemma reverse_gram (X : P) (e : ChordIndex 7) :
    gramEdges X e = gramEdges (move Q σ X) (reindex σ.symm e) := by
  simpa only [unmove] using move_gram Q.symm σ.symm (move Q σ X) e

variable {m : ℕ} {U : Set (Vec m)} {Y : Vec m → P} {f : Vec m → ℝ → ℝ}

private theorem move_family (h : edgeAnalyticFamily U Y f) :
    edgeAnalyticFamily U (fun a => move Q σ (Y a)) f := by
  obtain ⟨ho,hconn,hne,h⟩ := h
  refine ⟨ho,hconn,hne,?_⟩
  intro a ha
  obtain ⟨hY,hc,hr,hs,hstat,hnd,han,hb⟩ := h a ha
  refine ⟨(move_analytic Q σ _).comp hY,move_config Q σ hc,move_full Q σ hr,hs,
    move_stationary Q σ hstat,move_nondegenerate Q σ hnd,
    fun t ht => han t (move_values Q σ ht),?_⟩
  intro b hclass
  have hcst := (mem_constant _ _).mp hclass
  let B (e : ChordIndex 7) := b (reindex σ.symm e)
  have hB : B ∈ edgeClasses (Y a) := by
    apply (mem_constant _ _).mpr
    intro i j hij
    apply hcst
    rwa [← reverse_gram Q σ, ← reverse_gram Q σ]
  obtain ⟨v,hv⟩ := hb B hB
  refine ⟨v,fun e => ?_⟩
  rw [move_gram,hv]
  apply hcst
  rw [← reverse_gram Q σ,move_gram]

theorem move_persistent (h : persistentAt X) : persistentAt (move Q σ X) := by
  obtain ⟨m,U,Y,f,a,hf,⟨ha,hs⟩,rfl⟩ := h
  refine ⟨m,U,_,f,a,move_family Q σ hf,⟨ha,?_⟩,rfl⟩
  intro e i he b hb
  rw [move_gram,move_gram] at he ⊢
  exact hs _ _ he b hb

lemma move_rank (h857 : M857) (hx : smallSeven X) (hp : persistentAt X) :
    tangentRank7 (move Q σ X) = tangentRank7 X := by
  rw [← rank_eq h857 (move_small Q σ hx) (move_persistent Q σ hp),move_control,rank_eq h857 hx hp]

end Sphere.Proofs.M866Work
