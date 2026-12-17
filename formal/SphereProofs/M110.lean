import SphereTasks.Part1A

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Filter
namespace M110Work

variable {n : ℕ}

private def stable (X : Points n) : Set (Equiv.Perm (Fin n)) :=
  {σ | ∀ i j, ⟪X (σ i),X (σ j)⟫ = ⟪X i,X j⟫}

/-- Work in a frame in which the full group is literally G.  Injectivity
    identifies a permutation from the map; full rank gives the converse. -/
private lemma count (hM101 : M101) (hM102 : M102) (X : Points n)
    (hx : Configuration X) (hr : FullRank X) {G : Set (E → E)} {L : List ℕ}
    (ht : HasType X G L) : (stable X).ncard = G.ncard := by
  classical
  obtain ⟨Q,rfl⟩ := ht.1
  let Y : Points n := fun i => Q (X i)
  have inj : Function.Injective Y := Q.injective.comp hx.1
  have lift (σ : Equiv.Perm (Fin n)) (hs : σ ∈ stable X) :
      ∃ A : O, ∀ i, A (Y i) = Y (σ i) := by
    obtain ⟨R,hR⟩ := (hM101 n X X).2 σ (fun i j => (hs i j).symm)
    refine ⟨Q.symm.trans (R.symm.trans Q),fun i => ?_⟩
    change Q (R.symm (Q.symm (Q (X i)))) = Q (X (σ i))
    rw [Q.symm_apply_apply,hR i,R.symm_apply_apply]
  choose A hA using lift
  refine Set.ncard_congr (fun σ hs => (A σ hs : E → E)) ?_ ?_ ?_
  · intro σ hs
    refine ⟨⟨A σ hs,rfl⟩,?_⟩
    change (A σ hs) '' Set.range Y = Set.range Y
    ext y
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨σ i, (hA σ hs i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨Y (σ.symm i),⟨_,rfl⟩,by rw [hA,σ.apply_symm_apply]⟩
  · intro σ τ hs ht eq
    apply Equiv.ext
    intro i
    apply inj
    rw [←hA σ hs, ←hA τ ht]
    exact congrFun eq _
  · rintro _ ⟨⟨B,rfl⟩,hb⟩
    have perm (i : Fin n) : ∃ j, Y j = B (Y i) := by
      change B (Y i) ∈ Set.range Y
      change B '' Set.range Y = Set.range Y at hb
      rw [←hb]
      exact ⟨Y i, ⟨i,rfl⟩,rfl⟩
    choose p hp using perm
    have hinj : Function.Injective p := by
      intro i j hij
      apply inj
      apply B.injective
      rw [←hp,←hp,hij]
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective p ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩
    have hs : σ ∈ stable X := by
      intro i j
      rw [← Q.inner_map_map (X (σ i)) (X (σ j)), ← Q.inner_map_map (X i) (X j)]
      change ⟪Y (p i),Y (p j)⟫ = ⟪Y i,Y j⟫
      rw [hp,hp,B.inner_map_map]
    refine ⟨σ,hs,?_⟩
    have eq := hM102.2 n X hr (Q.trans (A σ hs)) (Q.trans B) (fun i =>
      (hA σ hs i).trans (hp i))
    funext x
    obtain ⟨y,rfl⟩ := Q.surjective x
    exact congrArg (fun U : O => U y) eq

/-- A strict mismatch for one pair of labels persists locally. -/
private lemma nearby (X : Points n) :
    ∀ᶠ Y in 𝓝 X, stable Y ⊆ stable X := by
  change ∀ᶠ Y in 𝓝 X, ∀ σ, σ ∈ stable Y → σ ∈ stable X
  rw [eventually_all]
  intro σ
  by_cases hs : σ ∈ stable X
  · exact Eventually.of_forall (fun _ _ => hs)
  change ¬ ∀ i j, ⟪X (σ i),X (σ j)⟫ = ⟪X i,X j⟫ at hs
  push Not at hs
  obtain ⟨i,j,hij⟩ := hs
  have hc : Continuous (fun Y : Points n =>
      ⟪Y (σ i),Y (σ j)⟫ - ⟪Y i,Y j⟫) := by fun_prop
  have hn := hc.continuousAt.eventually_ne (x := X) (sub_ne_zero.mpr hij)
  filter_upwards [hn] with Y hy
  intro h
  exact (hy (sub_eq_zero.mpr (h i j))).elim

end M110Work

open M110Work

theorem verifiedM110 (hM101 : M101) (hM102 : M102) : M110 := by
  intro n X G L hx hr ht
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (nearby X)
  refine ⟨ε,hε,fun Y hy hR hT hdist σ => ?_⟩
  have card := (count hM101 hM102 X hx hr ht).trans (count hM101 hM102 Y hy hR hT).symm
  have eq := Set.eq_of_subset_of_ncard_le (h (y := Y) (by rwa [dist_comm])) card.le
  change σ ∈ stable Y ↔ σ ∈ stable X
  rw [eq]

end Sphere.Proofs
