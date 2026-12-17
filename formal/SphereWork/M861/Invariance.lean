import SphereWork.M861.Table

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks
open SphereWork.M861
open SphereWork.M861.Recovery

namespace SphereWork.M861

lemma minSupportSet_card6_eq_completeEdgeSet {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {E : Finset (ChordIndex 7)}
    (hE : MinSupportSet X E) (hcard : E.card = 6) :
    ∃ Q : Finset (Fin 7), Q.card = 4 ∧ E = completeEdgeSet Q := by
  obtain ⟨a, ha, rfl⟩ := hE
  have hm : (supp a).card ≤ 6 := by omega
  rcases minimalSupport_card_le_six_classification ha hG hm with
    ⟨i, j, k, hij, hik, hjk, hsup⟩ | ⟨Q, hQ4, hsup⟩
  · have hcard3 : (supp a).card = 3 := by
      rw [hsup, completeEdgeSet_card, card_triple_eq_three i j k hij hik hjk]
      norm_num
    omega
  · exact ⟨Q, hQ4, hsup⟩

lemma completeEdgeSet_eq_of_card4 {Q Q' : Finset (Fin 7)}
    (hQ : Q.card = 4) (hQ' : Q'.card = 4)
    (h : completeEdgeSet Q = completeEdgeSet Q') : Q = Q' := by
  apply Finset.Subset.antisymm
  · apply completeEdgeSet_subset_of_card_ge_two
    · rw [hQ]; norm_num
    · rw [h]
  · apply completeEdgeSet_subset_of_card_ge_two
    · rw [hQ']; norm_num
    · rw [← h]

lemma completeEdgeSet_map_edgePerm {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2)
    {Q : Finset (Fin 7)} (hQ : Recovery.valid4 (badFinset X) Q) :
    ∃ Q' : Finset (Fin 7), Q'.card = 4 ∧ Recovery.valid4 (badFinset X) Q' ∧
      (completeEdgeSet Q).map (edgePerm X hcard).toEmbedding = completeEdgeSet Q' := by
  classical
  have hQ4 : Q.card = 4 := hQ.1
  have hminQ : MinSupportSet X (completeEdgeSet Q) :=
    (valid4_iff_completeEdgeSet_minSupport hG hQ4).mp hQ
  have hminImg : MinSupportSet X
      ((completeEdgeSet Q).map (edgePerm X hcard).toEmbedding) :=
    MinSupportSet_map_edgePerm hpres hcard hminQ
  have hcardImg : ((completeEdgeSet Q).map (edgePerm X hcard).toEmbedding).card = 6 := by
    rw [Finset.card_map]
    rw [completeEdgeSet_card, hQ4, choose_four_two]
  obtain ⟨Q', hQ'4, hEq⟩ :=
    minSupportSet_card6_eq_completeEdgeSet hG hminImg hcardImg
  have hminQ' : MinSupportSet X (completeEdgeSet Q') := by
    rw [← hEq]
    exact hminImg
  have hvalidQ' : Recovery.valid4 (badFinset X) Q' :=
    (valid4_iff_completeEdgeSet_minSupport hG hQ'4).mpr hminQ'
  exact ⟨Q', hQ'4, hvalidQ', hEq⟩

noncomputable def push4 (X : Points 7)
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2) (Q : Finset (Fin 7)) : Finset (Fin 7) := by
  classical
  exact if hQ : Recovery.valid4 (badFinset X) Q then
    Classical.choose (completeEdgeSet_map_edgePerm hG hpres hcard hQ)
  else Q

lemma push4_props {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2)
    {Q : Finset (Fin 7)} (hQ : Recovery.valid4 (badFinset X) Q) :
    (push4 X hG hpres hcard Q).card = 4 ∧
    Recovery.valid4 (badFinset X) (push4 X hG hpres hcard Q) ∧
    (completeEdgeSet Q).map (edgePerm X hcard).toEmbedding =
      completeEdgeSet (push4 X hG hpres hcard Q) := by
  have hspec := Classical.choose_spec
    (completeEdgeSet_map_edgePerm (X := X) hG hpres hcard hQ)
  simpa [push4, hQ] using hspec

lemma push4_involutive {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2)
    {Q : Finset (Fin 7)} (hQ : Recovery.valid4 (badFinset X) Q) :
    push4 X hG hpres hcard (push4 X hG hpres hcard Q) = Q := by
  classical
  obtain ⟨hQ1card, hQ1valid, hQ1img⟩ := push4_props hG hpres hcard hQ
  obtain ⟨hQ2card, hQ2valid, hQ2img⟩ := push4_props hG hpres hcard hQ1valid
  have hEq : completeEdgeSet (push4 X hG hpres hcard (push4 X hG hpres hcard Q)) =
      completeEdgeSet Q := by
    rw [← hQ2img, ← hQ1img, Finset.map_map]
    ext e
    simp [edgePerm_involutive hcard]
  exact completeEdgeSet_eq_of_card4 hQ2card hQ.1 hEq

lemma edge_mem_push4_of_valid4 {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2)
    {Q : Finset (Fin 7)} (hQ : Recovery.valid4 (badFinset X) Q)
    (e : ChordIndex 7) :
    e ∈ completeEdgeSet (push4 X hG hpres hcard Q) ↔
      edgePerm X hcard e ∈ completeEdgeSet Q := by
  classical
  let p := edgePerm X hcard
  obtain ⟨_, _, himg⟩ := push4_props (X := X) hG hpres hcard hQ
  rw [← himg, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hx' : x = p e := by
      have := congrArg (fun z => p z) hxe
      simpa [p, edgePerm_involutive hcard] using this
    simpa [p, hx'] using hx
  · intro h
    exact ⟨p e, h, by simp [p, edgePerm_involutive hcard]⟩

lemma edgePerm_mem_push4_of_valid4 {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2)
    {Q : Finset (Fin 7)} (hQ : Recovery.valid4 (badFinset X) Q)
    (e : ChordIndex 7) :
    edgePerm X hcard e ∈ completeEdgeSet (push4 X hG hpres hcard Q) ↔
      e ∈ completeEdgeSet Q := by
  classical
  let p := edgePerm X hcard
  obtain ⟨_, _, himg⟩ := push4_props (X := X) hG hpres hcard hQ
  rw [← himg, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hx' : x = e := by
      have := congrArg (fun z => p z) hxe
      simpa [p, edgePerm_involutive hcard] using this
    simpa [p, hx'] using hx
  · intro h
    exact ⟨e, h, rfl⟩

open Classical in
lemma cCount_eq_filter_completeEdgeSet (X : Points 7) (e f : ChordIndex 7) :
    Recovery.cCount (badFinset X) e f =
      (Finset.univ.filter (fun Q : Finset (Fin 7) =>
        Recovery.valid4 (badFinset X) Q ∧
          e ∈ completeEdgeSet Q ∧ f ∈ completeEdgeSet Q)).card := by
  classical
  rw [Recovery.cCount]
  congr 1
  ext Q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_completeEdgeSet]
  tauto

lemma cCount_edgePerm_eq {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2) (e f : ChordIndex 7) :
    Recovery.cCount (badFinset X) (edgePerm X hcard e) (edgePerm X hcard f) =
    Recovery.cCount (badFinset X) e f := by
  classical
  let p := edgePerm X hcard
  let A : Finset (Finset (Fin 7)) := Finset.univ.filter (fun Q : Finset (Fin 7) =>
    Recovery.valid4 (badFinset X) Q ∧ e ∈ completeEdgeSet Q ∧ f ∈ completeEdgeSet Q)
  let B : Finset (Finset (Fin 7)) := Finset.univ.filter (fun Q : Finset (Fin 7) =>
    Recovery.valid4 (badFinset X) Q ∧
      p e ∈ completeEdgeSet Q ∧ p f ∈ completeEdgeSet Q)
  have hA : Recovery.cCount (badFinset X) e f = A.card :=
    cCount_eq_filter_completeEdgeSet X e f
  have hB : Recovery.cCount (badFinset X) (p e) (p f) = B.card :=
    cCount_eq_filter_completeEdgeSet X (p e) (p f)
  rw [hA, hB]
  symm
  refine Finset.card_bij (fun Q _ => push4 X hG hpres hcard Q) ?_ ?_ ?_
  · intro Q hQ
    rw [Finset.mem_filter] at hQ ⊢
    obtain ⟨_, hQvalid, he, hf⟩ := hQ
    obtain ⟨_, hQ'valid, _⟩ := push4_props (X := X) hG hpres hcard hQvalid
    refine ⟨Finset.mem_univ _, hQ'valid, ?_, ?_⟩
    · rw [edgePerm_mem_push4_of_valid4 hG hpres hcard hQvalid e]; exact he
    · rw [edgePerm_mem_push4_of_valid4 hG hpres hcard hQvalid f]; exact hf
  · intro Q1 hQ1 Q2 hQ2 hEq
    rw [Finset.mem_filter] at hQ1 hQ2
    have h1 := push4_involutive hG hpres hcard hQ1.2.1
    have h2 := push4_involutive hG hpres hcard hQ2.2.1
    rw [hEq] at h1
    rw [← h2, h1]
  · intro Q' hQ'
    rw [Finset.mem_filter] at hQ'
    obtain ⟨_, hQ'valid, hpe, hpf⟩ := hQ'
    refine ⟨push4 X hG hpres hcard Q', ?_, push4_involutive hG hpres hcard hQ'valid⟩
    rw [Finset.mem_filter]
    obtain ⟨_, hQ2valid, _⟩ := push4_props (X := X) hG hpres hcard hQ'valid
    refine ⟨Finset.mem_univ _, hQ2valid, ?_, ?_⟩
    · rw [edge_mem_push4_of_valid4 hG hpres hcard hQ'valid e]
      exact hpe
    · rw [edge_mem_push4_of_valid4 hG hpres hcard hQ'valid f]
      exact hpf

end SphereWork.M861
