import SphereWork.M861.Invariance

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks
open SphereWork.M861
open SphereWork.M861.Recovery

namespace SphereWork.M861

lemma insert_card4_of_card3 {U : Finset (Fin 7)} {x : Fin 7}
    (hU : U.card = 3) (hx : x ∉ U) : (insert x U).card = 4 := by
  rw [Finset.card_insert_of_notMem hx, hU]

/-- Structure of a bad triple contained in `insert x U` for `|U|=3` and `x∉U`. -/
lemma bad_subset_insert_analysis {bad : Finset (Finset (Fin 7))}
    (hbad : Recovery.BadFamily bad) {U : Finset (Fin 7)} {x : Fin 7}
    (hU : U.card = 3) (hx : x ∉ U) (hUbad : U ∉ bad)
    {T : Finset (Fin 7)} (hT : T ∈ bad) (hsub : T ⊆ insert x U) :
    x ∈ T ∧ (T.erase x).card = 2 ∧ T.erase x ⊆ U ∧ T = insert x (T.erase x) := by
  classical
  have hTcard : T.card = 3 := hbad.card_eq_three hT
  have hxT : x ∈ T := by
    by_contra hxTnot
    have hTU : T ⊆ U := by
      intro y hy
      have hyA := hsub hy
      simp only [Finset.mem_insert] at hyA
      rcases hyA with rfl | hyU
      · exact absurd hy hxTnot
      · exact hyU
    have hTeq : T = U := Finset.eq_of_subset_of_card_le hTU (by omega)
    exact hUbad (hTeq ▸ hT)
  have hcard_er : (T.erase x).card = 2 := by
    rw [Finset.card_erase_of_mem hxT, hTcard]
  have hsub_er : T.erase x ⊆ U := by
    intro y hy
    have hyT : y ∈ T := (Finset.mem_erase.mp hy).2
    have hyA := hsub hyT
    simp only [Finset.mem_insert] at hyA
    rcases hyA with rfl | hyU
    · exact absurd rfl (Finset.mem_erase.mp hy).1
    · exact hyU
  have hins : T = insert x (T.erase x) := (Finset.insert_erase hxT).symm
  exact ⟨hxT, hcard_er, hsub_er, hins⟩

/-- The pair `T \ {x}` associated with an invalid four-set `insert x U`. -/
noncomputable def badPairOf {bad : Finset (Finset (Fin 7))}
    (hbad : Recovery.BadFamily bad) {U : Finset (Fin 7)} (hU : U.card = 3)
    (hUbad : U ∉ bad) (x : Fin 7) : Finset (Fin 7) := by
  classical
  exact if h : x ∉ U ∧ ¬ Recovery.valid4 bad (insert x U) then
    let hex : ∃ T ∈ bad, T ⊆ insert x U := by
      have hA4 := insert_card4_of_card3 hU h.1
      by_contra hno
      push Not at hno
      exact h.2 ⟨hA4, hno⟩
    (Classical.choose hex).erase x
  else ∅

lemma badPairOf_mem_props {bad : Finset (Finset (Fin 7))}
    (hbad : Recovery.BadFamily bad) {U : Finset (Fin 7)} (hU : U.card = 3)
    (hUbad : U ∉ bad) {x : Fin 7} (hx : x ∉ U)
    (hinv : ¬ Recovery.valid4 bad (insert x U)) :
    badPairOf hbad hU hUbad x ∈ U.powersetCard 2 ∧
      badPairOf hbad hU hUbad x ⊆ U ∧
      (badPairOf hbad hU hUbad x).card = 2 ∧
      x ∉ badPairOf hbad hU hUbad x ∧
      insert x (badPairOf hbad hU hUbad x) ∈ bad := by
  classical
  have hcond : x ∉ U ∧ ¬ Recovery.valid4 bad (insert x U) := ⟨hx, hinv⟩
  have hex : ∃ T ∈ bad, T ⊆ insert x U := by
    have hA4 := insert_card4_of_card3 hU hx
    by_contra hno
    push Not at hno
    exact hinv ⟨hA4, hno⟩
  let T := Classical.choose hex
  have hTspec : T ∈ bad ∧ T ⊆ insert x U := Classical.choose_spec hex
  have hana := bad_subset_insert_analysis hbad hU hx hUbad hTspec.1 hTspec.2
  have hpair : badPairOf hbad hU hUbad x = T.erase x := by
    simp [badPairOf, hcond, T, hex]
  rw [hpair]
  refine ⟨?_, hana.2.2.1, hana.2.1, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    exact ⟨hana.2.2.1, hana.2.1⟩
  · simp
  · rw [← hana.2.2.2]
    exact hTspec.1

open Classical in
lemma badPairOf_injOn {bad : Finset (Finset (Fin 7))}
    (hbad : Recovery.BadFamily bad) {U : Finset (Fin 7)} (hU : U.card = 3)
    (hUbad : U ∉ bad) :
    Set.InjOn (badPairOf hbad hU hUbad)
      (↑(Finset.univ.filter (fun x : Fin 7 =>
        x ∉ U ∧ ¬ Recovery.valid4 bad (insert x U))) : Set (Fin 7)) := by
  classical
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  by_contra hne
  obtain ⟨hPmem, hPsub, hPcard, hxP, hTbad⟩ :=
    badPairOf_mem_props hbad hU hUbad hx.1 hx.2
  obtain ⟨_, _, _, hyP, hSbad⟩ :=
    badPairOf_mem_props hbad hU hUbad hy.1 hy.2
  -- T = insert x P and S = insert y P
  have hT : insert x (badPairOf hbad hU hUbad x) ∈ bad := hTbad
  have hS : insert y (badPairOf hbad hU hUbad y) ∈ bad := hSbad
  rw [hxy] at hT
  -- P has two distinct elements
  obtain ⟨u, v, huv, hPuv⟩ := Finset.card_eq_two.mp hPcard
  have huP : u ∈ badPairOf hbad hU hUbad y := by rw [← hxy]; rw [hPuv]; simp
  have hvP : v ∈ badPairOf hbad hU hUbad y := by rw [← hxy]; rw [hPuv]; simp
  have hEq : insert x (badPairOf hbad hU hUbad y) =
      insert y (badPairOf hbad hU hUbad y) :=
    hbad.eq_of_subset_pair hT hS huv
      (by simp [huP]) (by simp [hvP]) (by simp [huP]) (by simp [hvP])
  have hx_mem : x ∈ insert y (badPairOf hbad hU hUbad y) := by
    rw [← hEq]; simp
  simp only [Finset.mem_insert] at hx_mem
  rcases hx_mem with rfl | hxP'
  · exact hne rfl
  · have hxPy : x ∈ badPairOf hbad hU hUbad x := by rw [hxy]; exact hxP'
    exact hxP hxPy

open Classical in
lemma card_invalid_insert_le_three {bad : Finset (Finset (Fin 7))}
    (hbad : Recovery.BadFamily bad) {U : Finset (Fin 7)} (hU : U.card = 3)
    (hUbad : U ∉ bad) :
    (Finset.univ.filter (fun x : Fin 7 =>
      x ∉ U ∧ ¬ Recovery.valid4 bad (insert x U))).card ≤ 3 := by
  classical
  have hmaps : Set.MapsTo (badPairOf hbad hU hUbad)
      (↑(Finset.univ.filter (fun x : Fin 7 =>
        x ∉ U ∧ ¬ Recovery.valid4 bad (insert x U))) : Set (Fin 7))
      (↑(U.powersetCard 2) : Set (Finset (Fin 7))) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (badPairOf_mem_props hbad hU hUbad hx.1 hx.2).1
  have hinj := badPairOf_injOn hbad hU hUbad
  have hle := Finset.card_le_card_of_injOn (badPairOf hbad hU hUbad) hmaps hinj
  have hchoose : Nat.choose 3 2 = 3 := by decide
  calc
    (Finset.univ.filter (fun x : Fin 7 =>
      x ∉ U ∧ ¬ Recovery.valid4 bad (insert x U))).card
        ≤ (U.powersetCard 2).card := hle
    _ = Nat.choose U.card 2 := Finset.card_powersetCard 2 U
    _ = 3 := by rw [hU, hchoose]

lemma endpoints_mem_completeEdgeSet_iff (e : ChordIndex 7) (Q : Finset (Fin 7)) :
    e ∈ completeEdgeSet Q ↔ Recovery.endpoints e ⊆ Q := by
  rw [mem_completeEdgeSet]
  constructor
  · intro h x hx
    simp only [Recovery.endpoints, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨h (by simp [Recovery.endpoints]), h (by simp [Recovery.endpoints])⟩


lemma card_univ_notMem_fin7 (U : Finset (Fin 7)) :
    (Finset.univ.filter (fun x : Fin 7 => x ∉ U)).card = 7 - U.card := by
  classical
  have hEq : Finset.univ.filter (fun x : Fin 7 => x ∉ U) = Finset.univ \ U := by
    ext x; simp
  rw [hEq, Finset.card_sdiff]
  simp

open Classical in
lemma invalid_insert_card_le_two_excluding_edge
    {bad : Finset (Finset (Fin 7))} (hbad : Recovery.BadFamily bad)
    {U : Finset (Fin 7)} (hU : U.card = 3) (hUbad : U ∉ bad)
    {e : ChordIndex 7} (heU : Recovery.endpoints e ⊆ U)
    (hnotbad : ∀ T ∈ bad, e ∉ completeEdgeSet T) :
    (Finset.univ.filter (fun x : Fin 7 =>
      x ∉ U ∧ ¬ Recovery.valid4 bad (insert x U))).card ≤ 2 := by
  classical
  let inv := Finset.univ.filter (fun x : Fin 7 =>
    x ∉ U ∧ ¬ Recovery.valid4 bad (insert x U))
  let target := (U.powersetCard 2).erase (Recovery.endpoints e)
  have hpair_mem : Recovery.endpoints e ∈ U.powersetCard 2 := by
    rw [Finset.mem_powersetCard]
    exact ⟨heU, Recovery.endpoints_card e⟩
  have hmaps : Set.MapsTo (badPairOf hbad hU hUbad) (↑inv : Set (Fin 7))
      (↑target : Set (Finset (Fin 7))) := by
    intro x hx
    simp only [inv, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hPmem, hPsub, hPcard, hxP, hTbad⟩ :=
      badPairOf_mem_props hbad hU hUbad hx.1 hx.2
    simp only [target, Finset.mem_coe, Finset.mem_erase]
    refine ⟨?_, hPmem⟩
    intro hPeq
    apply hnotbad (insert x (badPairOf hbad hU hUbad x)) hTbad
    rw [endpoints_mem_completeEdgeSet_iff]
    intro v hv
    have hvP : v ∈ badPairOf hbad hU hUbad x := by
      rw [hPeq]
      exact hv
    exact Finset.mem_insert_of_mem hvP
  have hinj := badPairOf_injOn hbad hU hUbad
  have hle := Finset.card_le_card_of_injOn (badPairOf hbad hU hUbad) hmaps hinj
  have hchoose : Nat.choose 3 2 = 3 := by decide
  have hc : (U.powersetCard 2).card = 3 := by
    rw [Finset.card_powersetCard, hU, hchoose]
  have htarget_card : target.card = 2 := by
    simp only [target]
    rw [Finset.card_erase_of_mem hpair_mem, hc]
  exact le_trans hle (le_of_eq htarget_card)

open Classical in
lemma cCount_ge_two_of_adj_of_not_badTriple {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {e f : ChordIndex 7}
    (hef : e ≠ f) (hadj : Recovery.Adj e f)
    (hnotbad : ∀ T ∈ badFinset X, e ∉ completeEdgeSet T) :
    2 ≤ Recovery.cCount (badFinset X) e f := by
  classical
  have hbad := badFamily_badFinset hG
  let U : Finset (Fin 7) := Recovery.endpoints e ∪ Recovery.endpoints f
  have hU3 : U.card = 3 := Recovery.union_endpoints_card_of_adj hadj
  have hUbad : U ∉ badFinset X := by
    intro hU
    apply hnotbad U hU
    rw [endpoints_mem_completeEdgeSet_iff]
    exact Finset.subset_union_left
  have hcc := Recovery.cCount_eq_filter_insert_of_card3 (badFinset X) e f hU3
  rw [hcc]
  let val := Finset.univ.filter (fun x : Fin 7 =>
    x ∉ U ∧ Recovery.valid4 (badFinset X) (insert x U))
  let inv := Finset.univ.filter (fun x : Fin 7 =>
    x ∉ U ∧ ¬ Recovery.valid4 (badFinset X) (insert x U))
  let C := Finset.univ.filter (fun x : Fin 7 => x ∉ U)
  have hinv_le : inv.card ≤ 2 :=
    invalid_insert_card_le_two_excluding_edge hbad hU3 hUbad
      (U := U) (by simpa [U] using Finset.subset_union_left) hnotbad
  have hCcard : C.card = 4 := by
    simp only [C]
    rw [card_univ_notMem_fin7, hU3]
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
  change 2 ≤ val.card
  omega

lemma endpoints_subset_of_mem_completeEdgeSet {T : Finset (Fin 7)} {e : ChordIndex 7}
    (he : e ∈ completeEdgeSet T) : Recovery.endpoints e ⊆ T :=
  (endpoints_mem_completeEdgeSet_iff e T).mp he

lemma two_distinct_edges_in_triangle_union_eq {T : Finset (Fin 7)} (hT : T.card = 3)
    {e f : ChordIndex 7} (he : e ∈ completeEdgeSet T) (hf : f ∈ completeEdgeSet T)
    (hef : e ≠ f) :
    Recovery.endpoints e ∪ Recovery.endpoints f = T := by
  classical
  have hTe : Recovery.endpoints e ⊆ T := endpoints_subset_of_mem_completeEdgeSet he
  have hTf : Recovery.endpoints f ⊆ T := endpoints_subset_of_mem_completeEdgeSet hf
  have hsub : Recovery.endpoints e ∪ Recovery.endpoints f ⊆ T :=
    Finset.union_subset hTe hTf
  have hce : (Recovery.endpoints e).card = 2 := Recovery.endpoints_card e
  have hcf : (Recovery.endpoints f).card = 2 := Recovery.endpoints_card f
  have hinter : (Recovery.endpoints e ∩ Recovery.endpoints f).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hcard_union : (Recovery.endpoints e ∪ Recovery.endpoints f).card = 4 := by
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_iff_inter_eq_empty.mpr hempty), hce, hcf]
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨v, hv⟩ := hinter
  have hv_e : v ∈ Recovery.endpoints e := (Finset.mem_inter.mp hv).1
  have hv_f : v ∈ Recovery.endpoints f := (Finset.mem_inter.mp hv).2
  have hadj : Recovery.Adj e f := by
    refine ⟨hef, v, ?_, ?_⟩
    · rw [Recovery.incident_iff_mem]; exact hv_e
    · rw [Recovery.incident_iff_mem]; exact hv_f
  have hcardU : (Recovery.endpoints e ∪ Recovery.endpoints f).card = 3 :=
    Recovery.union_endpoints_card_of_adj hadj
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

open Classical in
lemma cCount_eq_zero_of_same_bad_triangle {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {T : Finset (Fin 7)}
    (hT : T ∈ badFinset X) {e f : ChordIndex 7}
    (he : e ∈ completeEdgeSet T) (hf : f ∈ completeEdgeSet T) (hef : e ≠ f) :
    Recovery.cCount (badFinset X) e f = 0 := by
  classical
  rw [Recovery.cCount_eq_zero_iff]
  intro A hA hmem
  have hbad := badFamily_badFinset hG
  have hU := two_distinct_edges_in_triangle_union_eq (badTriple_card ((mem_badFinset).mp hT)) he hf hef
  apply hA.2 T hT
  rw [← hU]
  obtain ⟨he1, he2, hf1, hf2⟩ := hmem
  intro x hx
  simp only [Recovery.endpoints, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hx
  rcases hx with (rfl | rfl) | (rfl | rfl)
  · exact he1
  · exact he2
  · exact hf1
  · exact hf2

end SphereWork.M861
