import SphereWork.M861.Preserve
import SphereWork.M861.BadTriples
import SphereWork.M861.Recovery

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks
open SphereWork.M861
open SphereWork.M861.Recovery

namespace SphereWork.M861

lemma exists_third_in_triple {T : Finset (Fin 7)} (hcard : T.card = 3)
    {u v : Fin 7} (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) :
    ∃ w : Fin 7, w ∈ T ∧ w ≠ u ∧ w ≠ v := by
  have hcard_er : (T.erase u).card = 2 := by
    rw [Finset.card_erase_of_mem hu, hcard]
  have hv_mem : v ∈ T.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
  obtain ⟨w, hw_mem, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < (T.erase u).card) v
  have hwT : w ∈ T := (Finset.mem_erase.mp hw_mem).2
  have hwu : w ≠ u := (Finset.mem_erase.mp hw_mem).1
  exact ⟨w, hwT, hwu, hwv⟩

/-- Bad triples form a linear 3-uniform family. -/
lemma badFamily_badFinset {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) :
    Recovery.BadFamily (badFinset X) := by
  classical
  constructor
  · intro T hT
    exact badTriple_card ((mem_badFinset).mp hT)
  · intro T1 hT1 T2 hT2 hne
    rw [Finset.card_le_one]
    intro u hu v hv
    by_contra huv
    have hT1bad : badTriple X T1 := (mem_badFinset).mp hT1
    have hT2bad : badTriple X T2 := (mem_badFinset).mp hT2
    have hu1 : u ∈ T1 := (Finset.mem_inter.mp hu).1
    have hu2 : u ∈ T2 := (Finset.mem_inter.mp hu).2
    have hv1 : v ∈ T1 := (Finset.mem_inter.mp hv).1
    have hv2 : v ∈ T2 := (Finset.mem_inter.mp hv).2
    obtain ⟨w, hw1, hwu, hwv⟩ :=
      exists_third_in_triple (badTriple_card hT1bad) hu1 hv1 huv
    obtain ⟨z, hz2, hzu, hzv⟩ :=
      exists_third_in_triple (badTriple_card hT2bad) hu2 hv2 huv
    have hT1eq : T1 = ({u, v, w} : Finset (Fin 7)) := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hu1
        · exact hv1
        · exact hw1
      · rw [card_triple_eq_three u v w huv (Ne.symm hwu) (Ne.symm hwv),
          badTriple_card hT1bad]
    have hT2eq : T2 = ({u, v, z} : Finset (Fin 7)) := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hu2
        · exact hv2
        · exact hz2
      · rw [card_triple_eq_three u v z huv (Ne.symm hzu) (Ne.symm hzv),
          badTriple_card hT2bad]
    have hwz : w ≠ z := by
      intro hEq
      apply hne
      rw [hT1eq, hT2eq, hEq]
    have hspan_w := third_mem_span_of_badTriple hG hT1bad hu1 hv1 hw1 huv
      (Ne.symm hwu) (Ne.symm hwv)
    have hspan_z := third_mem_span_of_badTriple hG hT2bad hu2 hv2 hz2 huv
      (Ne.symm hzu) (Ne.symm hzv)
    exact Sphere.Proofs.M861.no_four_in_span_pair hG
      (i := u) (j := v) (k := w) (l := z)
      huv (Ne.symm hwu) (Ne.symm hzu) (Ne.symm hwv) (Ne.symm hzv) hwz
      hspan_w hspan_z

/-- A four-set with no bad triple is exactly a minimal six-edge stress support. -/
lemma valid4_iff_completeEdgeSet_minSupport {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {Q : Finset (Fin 7)} (hQ4 : Q.card = 4) :
    Recovery.valid4 (badFinset X) Q ↔ MinSupportSet X (completeEdgeSet Q) := by
  classical
  constructor
  · intro hvalid
    have hvalid' : Recovery.valid4 (badFinset X) Q := hvalid
    have hconc : ∀ i j k : Fin 7, i ∈ Q → j ∈ Q → k ∈ Q →
        i ≠ j → i ≠ k → j ≠ k → LinearIndependent ℝ ![X i, X j, X k] := by
      intro i j k hi hj hk hij hik hjk
      by_contra hdep
      have hTbad : badTriple X ({i, j, k} : Finset (Fin 7)) :=
        badTriple_of_dependent hij hik hjk hdep
      have hTmem : ({i, j, k} : Finset (Fin 7)) ∈ badFinset X :=
        (mem_badFinset).mpr hTbad
      apply hvalid'.2 ({i, j, k} : Finset (Fin 7)) hTmem
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hi
      · exact hj
      · exact hk
    obtain ⟨a, hmin, hsupp⟩ := k4_minimalSupport hG Q hQ4 hconc
    exact ⟨a, hmin, hsupp⟩
  · rintro ⟨a, hmin, hsupp⟩
    refine ⟨hQ4, ?_⟩
    intro T hT hTQ
    have hTbad : badTriple X T := (mem_badFinset).mp hT
    obtain ⟨u, v, w, huv, huw, hvw, hTeq, hdep⟩ := hTbad
    subst T
    have hTcard : ({u, v, w} : Finset (Fin 7)).card = 3 :=
      card_triple_eq_three u v w huv huw hvw
    obtain ⟨b, hbmin, hbsupp⟩ :=
      dependent_triple_minimalSupport hG huv huw hvw hdep
    -- completeEdgeSet T is a proper subset of completeEdgeSet Q
    have hsub : completeEdgeSet ({u, v, w} : Finset (Fin 7)) ⊆ completeEdgeSet Q := by
      intro e he
      rw [mem_completeEdgeSet] at he ⊢
      exact ⟨hTQ he.1, hTQ he.2⟩
    have hne_sub : completeEdgeSet ({u, v, w} : Finset (Fin 7)) ≠ completeEdgeSet Q := by
      intro hEq
      have hTsubQ : ({u, v, w} : Finset (Fin 7)) ⊆ Q := by
        apply completeEdgeSet_subset_of_card_ge_two
        · rw [hTcard]; norm_num
        · rw [hEq]
      have hQsubT : Q ⊆ ({u, v, w} : Finset (Fin 7)) := by
        apply completeEdgeSet_subset_of_card_ge_two
        · rw [hQ4]; norm_num
        · rw [← hEq]
      have hTQeq : ({u, v, w} : Finset (Fin 7)) = Q := Finset.Subset.antisymm hTsubQ hQsubT
      rw [hTQeq] at hTcard
      omega
    have hssub : supp b ⊂ supp a := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · rw [hbsupp, hsupp]
        exact hsub
      · rw [hbsupp, hsupp]
        exact hne_sub
    exact hmin.2.2 b hbmin.1 hbmin.2.1 hssub

end SphereWork.M861
