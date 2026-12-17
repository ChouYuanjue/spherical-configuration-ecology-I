import SphereWork.M861.TableCounts

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks
open SphereWork.M861
open SphereWork.M861.Recovery
open SphereWork.M861.Finite (mkEdge)

namespace SphereWork.M861

lemma eq_mkEdge_of_endpoints_eq {e : ChordIndex 7} {a b : Fin 7}
    (h1 : e.1.1 = a) (h2 : e.1.2 = b) (hab : a ≠ b) :
    e = mkEdge a b hab := by
  apply Subtype.ext
  have hlt : a < b := by
    rw [← h1, ← h2]
    exact e.2
  unfold mkEdge
  rw [dif_pos hlt]
  exact Prod.ext h1 h2

lemma mkEdge_comm' (a b : Fin 7) (hab : a ≠ b) :
    mkEdge a b hab = mkEdge b a hab.symm := by
  unfold mkEdge
  by_cases h : a < b
  · have h' : ¬ b < a := by omega
    simp [h, h']
  · have h' : b < a := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hab)
    simp [h, h']

lemma mkEdge_mem_completeEdgeSet {a b : Fin 7} (hab : a ≠ b)
    {S : Finset (Fin 7)} (ha : a ∈ S) (hb : b ∈ S) :
    mkEdge a b hab ∈ completeEdgeSet S := by
  rw [mem_completeEdgeSet]
  constructor
  · rcases mkEdge_first_eq a b hab with h | h
    · simpa [h] using ha
    · simpa [h] using hb
  · rcases mkEdge_second_eq a b hab with h | h
    · simpa [h] using ha
    · simpa [h] using hb

lemma mem_completeEdgeSet_triple_iff {a b c : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {e : ChordIndex 7} :
    e ∈ completeEdgeSet ({a, b, c} : Finset (Fin 7)) ↔
      e = mkEdge a b hab ∨ e = mkEdge a c hac ∨ e = mkEdge b c hbc := by
  classical
  rw [mem_completeEdgeSet]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · exfalso; exact (ne_of_lt e.2) (h1.trans h2.symm)
    · left; exact eq_mkEdge_of_endpoints_eq h1 h2 hab
    · right; left; exact eq_mkEdge_of_endpoints_eq h1 h2 hac
    · left; rw [mkEdge_comm']; exact eq_mkEdge_of_endpoints_eq h1 h2 (Ne.symm hab)
    · exfalso; exact (ne_of_lt e.2) (h1.trans h2.symm)
    · right; right; exact eq_mkEdge_of_endpoints_eq h1 h2 hbc
    · right; left; rw [mkEdge_comm']; exact eq_mkEdge_of_endpoints_eq h1 h2 (Ne.symm hac)
    · right; right; rw [mkEdge_comm']; exact eq_mkEdge_of_endpoints_eq h1 h2 (Ne.symm hbc)
    · exfalso; exact (ne_of_lt e.2) (h1.trans h2.symm)
  · rintro (rfl | rfl | rfl)
    · simpa [mem_completeEdgeSet] using
        mkEdge_mem_completeEdgeSet (S := ({a, b, c} : Finset (Fin 7))) hab (by simp) (by simp)
    · simpa [mem_completeEdgeSet] using
        mkEdge_mem_completeEdgeSet (S := ({a, b, c} : Finset (Fin 7))) hac (by simp) (by simp)
    · simpa [mem_completeEdgeSet] using
        mkEdge_mem_completeEdgeSet (S := ({a, b, c} : Finset (Fin 7))) hbc (by simp) (by simp)


lemma cCount_eq_zero_of_bad_subset_endpoints_union {bad : Finset (Finset (Fin 7))}
    {T : Finset (Fin 7)} (hT : T ∈ bad) {e f : ChordIndex 7}
    (hsub : T ⊆ Recovery.endpoints e ∪ Recovery.endpoints f) :
    Recovery.cCount bad e f = 0 := by
  classical
  rw [Recovery.cCount_eq_zero_iff]
  intro A hA hmem
  apply hA.2 T hT
  have hUsub : Recovery.endpoints e ∪ Recovery.endpoints f ⊆ A := by
    obtain ⟨he1, he2, hf1, hf2⟩ := hmem
    intro x hx
    simp only [Recovery.endpoints, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl)
    · exact he1
    · exact he2
    · exact hf1
    · exact hf2
  exact hsub.trans hUsub

open Classical in
lemma cCount_pos_of_card3_not_bad {bad : Finset (Finset (Fin 7))}
    (hbad : Recovery.BadFamily bad) {e f : ChordIndex 7}
    (hU3 : (Recovery.endpoints e ∪ Recovery.endpoints f).card = 3)
    (hUbad : Recovery.endpoints e ∪ Recovery.endpoints f ∉ bad) :
    1 ≤ Recovery.cCount bad e f := by
  classical
  have hcc := Recovery.cCount_eq_filter_insert_of_card3 bad e f hU3
  rw [hcc]
  let U := Recovery.endpoints e ∪ Recovery.endpoints f
  let val := Finset.univ.filter (fun x : Fin 7 =>
    x ∉ U ∧ Recovery.valid4 bad (insert x U))
  let inv := Finset.univ.filter (fun x : Fin 7 =>
    x ∉ U ∧ ¬ Recovery.valid4 bad (insert x U))
  let C := Finset.univ.filter (fun x : Fin 7 => x ∉ U)
  have hinv_le : inv.card ≤ 3 :=
    card_invalid_insert_le_three hbad hU3 hUbad
  have hCcard : C.card = 4 := by
    simp only [C]
    rw [card_univ_notMem_fin7]
    change 7 - (Recovery.endpoints e ∪ Recovery.endpoints f).card = 4
    rw [hU3]
  have hpart : C = val ∪ inv := by
    ext x
    simp only [C, val, inv, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    tauto
  have hdisj : Disjoint val inv := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [val, inv, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    exact hx'.2 hx.2
  have hcardC := Finset.card_union_of_disjoint hdisj
  have hCsplit : C.card = val.card + inv.card := by
    rw [hpart]
    exact hcardC
  change 1 ≤ val.card
  omega

lemma card_quad_eq_four' (b c d e : Fin 7)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({b, c, d, e} : Finset (Fin 7)).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
    Finset.card_insert_of_notMem (by simp [hcd, hce]),
    Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]

open Classical in
lemma valid4_quad_partition {bad : Finset (Finset (Fin 7))}
    (hbad : Recovery.BadFamily bad) {a1 a2 b c d e : Fin 7}
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (ha1 : a1 ∉ ({b, c, d, e} : Finset (Fin 7)))
    (ha2 : a2 ∉ ({b, c, d, e} : Finset (Fin 7)))
    (hT1 : ({a1, b, c} : Finset (Fin 7)) ∈ bad)
    (hT2 : ({a2, d, e} : Finset (Fin 7)) ∈ bad) :
    Recovery.valid4 bad ({b, c, d, e} : Finset (Fin 7)) := by
  classical
  refine ⟨card_quad_eq_four' b c d e hbc hbd hbe hcd hce hde, ?_⟩
  intro S hS hSsub
  have hScard : S.card = 3 := hbad.card_eq_three hS
  let P1 : Finset (Fin 7) := {b, c}
  let P2 : Finset (Fin 7) := {d, e}
  have hUeq : ({b, c, d, e} : Finset (Fin 7)) = P1 ∪ P2 := by
    ext x; simp [P1, P2]; tauto
  have hPsub : S ⊆ P1 ∪ P2 := by rwa [← hUeq]
  have hP1orP2 : P1 ⊆ S ∨ P2 ⊆ S := by
    by_contra h
    push Not at h
    obtain ⟨hP1nsub, hP2nsub⟩ := h
    have hx1 : ∃ x ∈ P1, x ∉ S := by
      by_contra hcon; push Not at hcon; exact hP1nsub hcon
    have hx2 : ∃ x ∈ P2, x ∉ S := by
      by_contra hcon; push Not at hcon; exact hP2nsub hcon
    obtain ⟨x1, hx1P1, hx1S⟩ := hx1
    obtain ⟨x2, hx2P2, hx2S⟩ := hx2
    have hx1U : x1 ∈ ({b, c, d, e} : Finset (Fin 7)) := by
      rw [hUeq]; exact Finset.mem_union_left _ hx1P1
    have hx2U : x2 ∈ ({b, c, d, e} : Finset (Fin 7)) := by
      rw [hUeq]; exact Finset.mem_union_right _ hx2P2
    have hx12 : x1 ≠ x2 := by
      intro hEq
      have hx1P2 : x1 ∈ P2 := hEq ▸ hx2P2
      have hdisj : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [P1, P2, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h2 | h2
        · exact hbd (by simpa [eq_comm] using h2)
        · exact hbe (by simpa [eq_comm] using h2)
        · exact hcd (by simpa [eq_comm] using h2)
        · exact hce (by simpa [eq_comm] using h2)
      exact (Finset.disjoint_left.mp hdisj hx1P1) hx1P2
    have hdiff_card : (({b, c, d, e} : Finset (Fin 7)) \ S).card = 1 := by
      rw [Finset.card_sdiff]
      have hle := Finset.card_le_card hSsub
      rw [card_quad_eq_four' b c d e hbc hbd hbe hcd hce hde] at hle ⊢
      rw [Finset.inter_comm, Finset.inter_eq_right.mpr hSsub, hScard]
    have hsub_diff : ({x1, x2} : Finset (Fin 7)) ⊆ ({b, c, d, e} : Finset (Fin 7)) \ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hx1U, hx1S⟩
      · exact Finset.mem_sdiff.mpr ⟨hx2U, hx2S⟩
    have hdiff_ge : 2 ≤ (({b, c, d, e} : Finset (Fin 7)) \ S).card := by
      have := Finset.card_le_card hsub_diff
      simpa [Finset.card_pair hx12] using this
    omega
  rcases hP1orP2 with hP1 | hP2
  · have hbS : b ∈ S := hP1 (by simp [P1])
    have hcS : c ∈ S := hP1 (by simp [P1])
    have hbT1 : b ∈ ({a1, b, c} : Finset (Fin 7)) := by simp
    have hcT1 : c ∈ ({a1, b, c} : Finset (Fin 7)) := by simp
    have hSeq : S = ({a1, b, c} : Finset (Fin 7)) :=
      hbad.eq_of_subset_pair hS hT1 hbc hbS hcS hbT1 hcT1
    have ha1S : a1 ∈ S := by rw [hSeq]; simp
    exact ha1 (hSsub ha1S)
  · have hdS : d ∈ S := hP2 (by simp [P2])
    have heS : e ∈ S := hP2 (by simp [P2])
    have hdT2 : d ∈ ({a2, d, e} : Finset (Fin 7)) := by simp
    have heT2 : e ∈ ({a2, d, e} : Finset (Fin 7)) := by simp
    have hSeq : S = ({a2, d, e} : Finset (Fin 7)) :=
      hbad.eq_of_subset_pair hS hT2 hde hdS heS hdT2 heT2
    have ha2S : a2 ∈ S := by rw [hSeq]; simp
    exact ha2 (hSsub ha2S)


lemma endpoints_mkEdge (i j : Fin 7) (hij : i ≠ j) :
    Recovery.endpoints (mkEdge i j hij) = {i, j} := by
  unfold Recovery.endpoints mkEdge
  by_cases h : i < j
  · simp [h]
  · simp [h, Finset.pair_comm]

open Classical in
lemma cCount_pos_shared_edge {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {u v w x : Fin 7}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hux : u ≠ x) (hvx : v ≠ x) (hwx : w ≠ x)
    (hT : ({u, v, w} : Finset (Fin 7)) ∈ badFinset X) :
    1 ≤ Recovery.cCount (badFinset X) (mkEdge u v huv) (mkEdge u x hux) := by
  classical
  have hbad := badFamily_badFinset hG
  apply cCount_pos_of_card3_not_bad hbad
  · rw [endpoints_mkEdge, endpoints_mkEdge]
    have hEq : ({u, v} : Finset (Fin 7)) ∪ ({u, x} : Finset (Fin 7)) =
        ({u, v, x} : Finset (Fin 7)) := by
      ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hEq]
    exact card_triple_eq_three u v x huv hux hvx
  · intro hUbad
    have hUeq : ({u, v} : Finset (Fin 7)) ∪ ({u, x} : Finset (Fin 7)) =
        ({u, v, x} : Finset (Fin 7)) := by
      ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [endpoints_mkEdge, endpoints_mkEdge, hUeq] at hUbad
    have hEq := hbad.eq_of_subset_pair hUbad hT huv
      (by simp) (by simp) (by simp) (by simp)
    have hxU : x ∈ ({u, v, x} : Finset (Fin 7)) := by simp
    rw [hEq] at hxU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxU
    rcases hxU with h | h | h
    · exact hux h.symm
    · exact hvx h.symm
    · exact hwx h.symm

open Classical in
lemma intersect_triangles_table {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {a b c d e : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hT1 : ({a, b, c} : Finset (Fin 7)) ∈ badFinset X)
    (hT2 : ({a, d, e} : Finset (Fin 7)) ∈ badFinset X) :
    Recovery.cCount (badFinset X) (mkEdge b c hbc) (mkEdge a d had) = 0 ∧
    Recovery.cCount (badFinset X) (mkEdge b c hbc) (mkEdge a e hae) = 0 ∧
    Recovery.cCount (badFinset X) (mkEdge b c hbc) (mkEdge d e hde) = 1 ∧
    Recovery.cCount (badFinset X) (mkEdge a b hab) (mkEdge d e hde) = 0 ∧
    Recovery.cCount (badFinset X) (mkEdge a c hac) (mkEdge d e hde) = 0 ∧
    1 ≤ Recovery.cCount (badFinset X) (mkEdge a b hab) (mkEdge a d had) ∧
    1 ≤ Recovery.cCount (badFinset X) (mkEdge a b hab) (mkEdge a e hae) ∧
    1 ≤ Recovery.cCount (badFinset X) (mkEdge a c hac) (mkEdge a d had) ∧
    1 ≤ Recovery.cCount (badFinset X) (mkEdge a c hac) (mkEdge a e hae) := by
  classical
  have hbad := badFamily_badFinset hG
  have hz1 : Recovery.cCount (badFinset X) (mkEdge b c hbc) (mkEdge a d had) = 0 := by
    apply cCount_eq_zero_of_bad_subset_endpoints_union hT1
    rw [endpoints_mkEdge, endpoints_mkEdge]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
    tauto
  have hz2 : Recovery.cCount (badFinset X) (mkEdge b c hbc) (mkEdge a e hae) = 0 := by
    apply cCount_eq_zero_of_bad_subset_endpoints_union hT1
    rw [endpoints_mkEdge, endpoints_mkEdge]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
    tauto
  have hz3 : Recovery.cCount (badFinset X) (mkEdge a b hab) (mkEdge d e hde) = 0 := by
    apply cCount_eq_zero_of_bad_subset_endpoints_union hT2
    rw [endpoints_mkEdge, endpoints_mkEdge]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
    tauto
  have hz4 : Recovery.cCount (badFinset X) (mkEdge a c hac) (mkEdge d e hde) = 0 := by
    apply cCount_eq_zero_of_bad_subset_endpoints_union hT2
    rw [endpoints_mkEdge, endpoints_mkEdge]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
    tauto
  have hUopp_eq : Recovery.endpoints (mkEdge b c hbc) ∪ Recovery.endpoints (mkEdge d e hde) =
      ({b, c, d, e} : Finset (Fin 7)) := by
    rw [endpoints_mkEdge, endpoints_mkEdge]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have ha_notU : a ∉ ({b, c, d, e} : Finset (Fin 7)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hvalidU : Recovery.valid4 (badFinset X) ({b, c, d, e} : Finset (Fin 7)) :=
    valid4_quad_partition hbad hbc hbd hbe hcd hce hde ha_notU ha_notU hT1 hT2
  have hUopp_card : (Recovery.endpoints (mkEdge b c hbc) ∪
      Recovery.endpoints (mkEdge d e hde)).card = 4 := by
    rw [hUopp_eq]
    exact card_quad_eq_four' b c d e hbc hbd hbe hcd hce hde
  have hopp : Recovery.cCount (badFinset X) (mkEdge b c hbc) (mkEdge d e hde) = 1 := by
    have h := Recovery.cCount_eq_one_of_card4_valid (badFinset X)
      (mkEdge b c hbc) (mkEdge d e hde) hUopp_card (by simpa [hUopp_eq] using hvalidU)
    exact h
  have hp1 : 1 ≤ Recovery.cCount (badFinset X)
      (mkEdge a b hab) (mkEdge a d had) :=
    cCount_pos_shared_edge hG hab hac hbc had hbd hcd hT1
  have hp2 : 1 ≤ Recovery.cCount (badFinset X)
      (mkEdge a b hab) (mkEdge a e hae) :=
    cCount_pos_shared_edge hG hab hac hbc hae hbe hce hT1
  have hT1acb : ({a, c, b} : Finset (Fin 7)) ∈ badFinset X := by
    convert hT1 using 2
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hp3 : 1 ≤ Recovery.cCount (badFinset X)
      (mkEdge a c hac) (mkEdge a d had) :=
    cCount_pos_shared_edge hG hac hab (Ne.symm hbc) had hcd hbd hT1acb
  have hp4 : 1 ≤ Recovery.cCount (badFinset X)
      (mkEdge a c hac) (mkEdge a e hae) :=
    cCount_pos_shared_edge hG hac hab (Ne.symm hbc) hae hce hbe hT1acb
  exact ⟨hz1, hz2, hopp, hz3, hz4, hp1, hp2, hp3, hp4⟩


end SphereWork.M861
