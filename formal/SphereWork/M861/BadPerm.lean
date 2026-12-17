import SphereWork.M861.TableValues

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks
open SphereWork.M861
open SphereWork.M861.Recovery

namespace SphereWork.M861

lemma completeEdgeSet_card_three (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (completeEdgeSet ({i, j, k} : Finset (Fin 7))).card = 3 := by
  rw [completeEdgeSet_card, card_triple_eq_three i j k hij hik hjk]
  decide

lemma badTriple_map_edgePerm {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2)
    {T : Finset (Fin 7)} (hT : T ∈ badFinset X) :
    ∃ T' : Finset (Fin 7), T' ∈ badFinset X ∧
      (completeEdgeSet T).map (edgePerm X hcard).toEmbedding = completeEdgeSet T' := by
  classical
  have hTbad : badTriple X T := (mem_badFinset).mp hT
  obtain ⟨i, j, k, hij, hik, hjk, hTeq, hdep⟩ := hTbad
  subst T
  obtain ⟨a, hamin, hasupp⟩ :=
    dependent_triple_minimalSupport hG hij hik hjk hdep
  have hminImg : MinimalSupport X (swapOp (X := X) hcard a) :=
    MinimalSupport_swapOp hpres hcard hamin
  have hsuppImg : supp (swapOp (X := X) hcard a) =
      (completeEdgeSet ({i, j, k} : Finset (Fin 7))).map (edgePerm X hcard).toEmbedding := by
    rw [← hasupp, supp_swapOp_eq_map]
  have hcardImg : (supp (swapOp (X := X) hcard a)).card = 3 := by
    rw [hsuppImg, Finset.card_map, completeEdgeSet_card_three i j k hij hik hjk]
  have hm : (supp (swapOp (X := X) hcard a)).card ≤ 6 := by omega
  rcases minimalSupport_card_le_six_classification hminImg hG hm with
    ⟨u, v, w, huv, huw, hvw, hsup⟩ | ⟨Q, hQ4, hsup⟩
  · refine ⟨({u, v, w} : Finset (Fin 7)), ?_, ?_⟩
    · apply (mem_badFinset).mpr
      by_contra hnotbad
      have hli : LinearIndependent ℝ ![X u, X v, X w] := by
        by_contra hnotli
        exact hnotbad (badTriple_of_dependent huv huw hvw hnotli)
      have hz := stress_eq_zero_of_supp_subset_independent_triple hG hminImg.1
        huv huw hvw hli (by rw [hsup])
      exact hminImg.2.1 hz
    · rw [← hsup]
      exact hsuppImg.symm
  · have hcard6 : (supp (swapOp (X := X) hcard a)).card = 6 := by
      rw [hsup, completeEdgeSet_card, hQ4]
      exact choose_four_two
    omega

noncomputable def pushBad {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2) (T : Finset (Fin 7)) : Finset (Fin 7) := by
  classical
  exact if hT : T ∈ badFinset X then
    Classical.choose (badTriple_map_edgePerm hG hpres hcard hT)
  else T

lemma pushBad_props {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2)
    {T : Finset (Fin 7)} (hT : T ∈ badFinset X) :
    pushBad hG hpres hcard T ∈ badFinset X ∧
      (completeEdgeSet T).map (edgePerm X hcard).toEmbedding =
        completeEdgeSet (pushBad hG hpres hcard T) := by
  have hspec := Classical.choose_spec (badTriple_map_edgePerm (X := X) hG hpres hcard hT)
  simpa [pushBad, hT] using hspec

lemma completeEdgeSet_eq_of_badTriple_eq {T1 T2 : Finset (Fin 7)}
    (hbad : Recovery.BadFamily (badFinset X))
    (h1 : T1 ∈ badFinset X) (h2 : T2 ∈ badFinset X)
    (hEq : completeEdgeSet T1 = completeEdgeSet T2) : T1 = T2 := by
  have hc1 : T1.card = 3 := hbad.card_eq_three h1
  have hc2 : T2.card = 3 := hbad.card_eq_three h2
  apply Finset.Subset.antisymm
  · apply completeEdgeSet_subset_of_card_ge_two
    · rw [hc1]; norm_num
    · rw [hEq]
  · apply completeEdgeSet_subset_of_card_ge_two
    · rw [hc2]; norm_num
    · rw [← hEq]

lemma pushBad_involutive {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2)
    {T : Finset (Fin 7)} (hT : T ∈ badFinset X) :
    pushBad hG hpres hcard (pushBad hG hpres hcard T) = T := by
  classical
  obtain ⟨hT1mem, hT1img⟩ := pushBad_props (X := X) hG hpres hcard hT
  obtain ⟨hT2mem, hT2img⟩ := pushBad_props (X := X) hG hpres hcard hT1mem
  have hEq : completeEdgeSet (pushBad hG hpres hcard (pushBad hG hpres hcard T)) =
      completeEdgeSet T := by
    rw [← hT2img, ← hT1img, Finset.map_map]
    ext e
    simp [edgePerm_involutive hcard]
  exact completeEdgeSet_eq_of_badTriple_eq (badFamily_badFinset hG) hT2mem hT hEq

end SphereWork.M861
