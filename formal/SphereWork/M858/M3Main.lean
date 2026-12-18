import SphereWork.M858.M3Combin

/-! Assembly of the main theorem M858 from the auxiliary modules. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix Topology
open Filter Topology Matrix Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

lemma chordOf_symm_eq {a b : Fin 7} (h : a ≠ b) : chordOf h = chordOf h.symm := by
  exact chord_eq_chordOf h.symm (by
    rcases chordOf_or h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩)

lemma exists_b_data {X : Points 7} (hM852 : M852) (hM855 : M855)
    (hsmall : smallSeven X) (hp : persistentAt X) {e : ChordIndex 7}
    (he : e ∈ repeatedEdges X) :
    ∃ (f : ChordIndex 7) (b n : EdgeSpace 7),
      e ≠ f ∧ gramEdges X e = gramEdges X f ∧
      b ∈ gramTangent X ∧ IsSperp X b ∧ SupportsOn (repeatedEdges X) b ∧ b ≠ 0 ∧
      stressNull X n ∧ b = diffEdge e f - n ∧ b e = 1 - n e := by
  obtain ⟨f, hef, hgram⟩ := he
  obtain ⟨b, v, hvtan, hvE, hbS, hbR, hbne, hnStress, hbe⟩ :=
    exists_b hM852 hM855 hsmall hp hef hgram
  refine ⟨f, b, diffEdge e f - b, hef, hgram, ?_, hbS, ?_, hbne, hnStress, by abel, ?_⟩
  · exact Submodule.subset_span ⟨v, hvtan, hvE.symm⟩
  · intro g hg
    exact hbR g hg
  · exact hbe

lemma card_four_shared {U V : Finset (Fin 7)} {p : Fin 7}
    (hcover : ∀ q, q ∈ U ∨ q ∈ V)
    (hpU : p ∈ U) (hpV : p ∈ V)
    (hinter : ∀ a b, a ∈ U → a ∈ V → b ∈ U → b ∈ V → a = b) :
    4 ≤ U.card ∨ 4 ≤ V.card := by
  have hu : (U ∪ V : Finset (Fin 7)) = Finset.univ := by
    ext q; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact hcover q
  have hi : U ∩ V = {p} := by
    ext q; constructor
    · intro hq
      rw [Finset.mem_inter] at hq
      have := hinter q p hq.1 hq.2 hpU hpV
      simp [this]
    · intro hq
      rw [Finset.mem_singleton] at hq
      subst hq
      exact Finset.mem_inter.mpr ⟨hpU, hpV⟩
  have hcard := Finset.card_union_add_card_inter U V
  rw [hu, hi] at hcard
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
  omega

lemma card_four_disjoint {U V : Finset (Fin 7)}
    (hcover : ∀ q, q ∈ U ∨ q ∈ V)
    (hdisj : ∀ a, a ∈ U → a ∈ V → False) :
    4 ≤ U.card ∨ 4 ≤ V.card := by
  have hu : (U ∪ V : Finset (Fin 7)) = Finset.univ := by
    ext q; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact hcover q
  have hi : U ∩ V = ∅ := by
    ext q; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
    intro hq; exact hdisj q hq.1 hq.2
  have hcard := Finset.card_union_add_card_inter U V
  rw [hu, hi] at hcard
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hcard
  omega

lemma unit_axis_norm : ‖xyz (1:ℝ) 0 0‖ = 1 :=
  norm_xyz_of_sq (by norm_num)

lemma shared_case_false {X : Points 7}
    (hM852 : M852) (hM854 : M854) (hM855 : M855)
    (hsmall : smallSeven X) (hp : persistentAt X)
    {U V : Finset (Fin 7)} {p : Fin 7}
    (hpU : p ∈ U) (hpV : p ∈ V)
    (hcover : ∀ q, q ∈ U ∨ q ∈ V)
    (hinter : ∀ k, k ∈ U → k ∈ V → k = p)
    (hsubsing : ∀ a b, a ∈ U → a ∈ V → b ∈ U → b ∈ V → a = b)
    (hU0ne : (U.erase p).Nonempty) (hV0ne : (V.erase p).Nonempty)
    (hsplitR : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V)
    (hRpU : ∃ k ∈ U.erase p, ∃ hik : p ≠ k, ∃ e ∈ repeatedEdges X, e = chordOf hik)
    (hRpV : ∃ k ∈ V.erase p, ∃ hik : p ≠ k, ∃ e ∈ repeatedEdges X, e = chordOf hik)
    (hVcard : 4 ≤ V.card) (hrepeated : (repeatedEdges X).Nonempty) : False := by
  classical
  have hconf : Configuration X := hsmall.1
  have hspanV : Submodule.span ℝ (Set.range (fun j : V => X j.val)) = ⊤ :=
    fullRank_four_subset hM855 hsmall V hVcard
  have hall_of {b : EdgeSpace 7} (hbW : b ∈ gramTangent X) (hbS : IsSperp X b)
      (hbR : SupportsOn (repeatedEdges X) b) :
      ∀ θ : ℝ, b ∈ gramTangent (rotPoints U (X p) θ X) := by
    apply block_rotation_tangent_all hM852 hM854 hM855 hsmall hp (hconf.2 p) hsubsing
      hsplitR
    · intro θ q hq; exact rotPoints_eq_X_on_V hconf hpU hpV hinter θ q hq
    · exact hspanV
    · exact hbW
    · exact hbS
    · exact hbR
  by_cases hUzero : ∀ q ∈ U.erase p, ⟪X p, X q⟫ = 0
  · -- equatorial side U
    obtain ⟨k, hkU, hik, e, heR, rfl⟩ := hRpU
    obtain ⟨f, b, n, hef, hgram, hbW, hbS, hbR, hbne, hnStress, hbn, hbe⟩ :=
      exists_b_data hM852 hM855 hsmall hp heR
    have hall := hall_of hbW hbS hbR
    have hkin := shared_equatorial_chord_zero hM855 hsmall hpU hpV hcover hinter
      hspanV hsplitR hU0ne hV0ne hbW hbR hall
    have hb_e0 : b (chordOf hik) = 0 := by
      have := (hkin.1 hUzero) k hkU hik.symm
      simpa using this
    have hn_e0 : n (chordOf hik) = 0 := by
      have hUzU : ∀ q ∈ U, q ≠ p → ⟪X p, X q⟫ = 0 :=
        fun q hqU hqp => hUzero q (Finset.mem_erase.mpr ⟨hqp, hqU⟩)
      have := equatorial_chord_eq_zero hconf hpU hpV hinter hsplitR
        (Finset.mem_of_mem_erase hkU) hik.symm hUzU hnStress.1 (supportsOn_repeated hnStress)
      simpa using this
    rw [hbe, hn_e0, sub_zero] at hb_e0
    norm_num at hb_e0
  · by_cases hVzero : ∀ q ∈ V.erase p, ⟪X p, X q⟫ = 0
    · -- equatorial side V
      obtain ⟨k, hkV, hik, e, heR, rfl⟩ := hRpV
      obtain ⟨f, b, n, hef, hgram, hbW, hbS, hbR, hbne, hnStress, hbn, hbe⟩ :=
        exists_b_data hM852 hM855 hsmall hp heR
      have hall := hall_of hbW hbS hbR
      have hkin := shared_equatorial_chord_zero hM855 hsmall hpU hpV hcover hinter
        hspanV hsplitR hU0ne hV0ne hbW hbR hall
      have hb_e0 : b (chordOf hik) = 0 := by
        have := (hkin.2 hVzero) k hkV hik.symm
        simpa using this
      have hn_e0 : n (chordOf hik) = 0 := by
        have hsplitR' : ∀ e ∈ repeatedEdges X, e ∈ edgesIn V ∨ e ∈ edgesIn U :=
          fun e he => (hsplitR e he).symm
        have hinter' : ∀ k, k ∈ V → k ∈ U → k = p :=
          fun k hkV hkU => hinter k hkU hkV
        have hVzV : ∀ q ∈ V, q ≠ p → ⟪X p, X q⟫ = 0 :=
          fun q hqV hqp => hVzero q (Finset.mem_erase.mpr ⟨hqp, hqV⟩)
        have := equatorial_chord_eq_zero hconf hpV hpU hinter' hsplitR'
          (Finset.mem_of_mem_erase hkV) hik.symm hVzV hnStress.1
          (supportsOn_repeated hnStress)
        simpa using this
      rw [hbe, hn_e0, sub_zero] at hb_e0
      norm_num at hb_e0
    · -- both sides have nonzero heights
      obtain ⟨e, heR⟩ := hrepeated
      obtain ⟨f, b, n, hef, hgram, hbW, hbS, hbR, hbne, hnStress, hbn, hbe⟩ :=
        exists_b_data hM852 hM855 hsmall hp heR
      have hall := hall_of hbW hbS hbR
      have hUne : ∃ i ∈ U.erase p, ⟪X p, X i⟫ ≠ 0 := by
        by_contra hnot
        push_neg at hnot
        exact hUzero hnot
      have hVne : ∃ j ∈ V.erase p, ⟪X p, X j⟫ ≠ 0 := by
        by_contra hnot
        push_neg at hnot
        exact hVzero hnot
      have hb0 := shared_non_equatorial_zero hM855 hsmall hpU hpV hcover hinter
        hspanV hsplitR hU0ne hV0ne hUne hVne hbW hbR hall
      exact hbne hb0

lemma disjoint_case_false {X : Points 7}
    (hM852 : M852) (hM854 : M854) (hM855 : M855)
    (hsmall : smallSeven X) (hp : persistentAt X)
    {U V : Finset (Fin 7)}
    (hcover : ∀ q, q ∈ U ∨ q ∈ V)
    (hdisj : ∀ a, a ∈ U → a ∈ V → False)
    (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hsplitR : ∀ e ∈ repeatedEdges X, e ∈ edgesIn U ∨ e ∈ edgesIn V)
    (hVcard : 4 ≤ V.card) (hrepeated : (repeatedEdges X).Nonempty) : False := by
  classical
  have hconf : Configuration X := hsmall.1
  obtain ⟨e, heR⟩ := hrepeated
  obtain ⟨f, b, n, hef, hgram, hbW, hbS, hbR, hbne, hnStress, hbn, hbe⟩ :=
    exists_b_data hM852 hM855 hsmall hp heR
  have hspanV : Submodule.span ℝ (Set.range (fun j : V => X j.val)) = ⊤ :=
    fullRank_four_subset hM855 hsmall V hVcard
  have hsubsing : ∀ a b, a ∈ U → a ∈ V → b ∈ U → b ∈ V → a = b := by
    intro a b haU haV _ _
    exact (hdisj a haU haV).elim
  have hall : ∀ (u : E), ‖u‖ = 1 → ∀ θ : ℝ,
      b ∈ gramTangent (rotPoints U u θ X) := by
    intro u hu θ
    apply block_rotation_tangent_all hM852 hM854 hM855 hsmall hp hu
      hsubsing hsplitR (V := V)
    · intro θ' q hq
      exact rotPoints_apply_out (fun hqU => hdisj q hqU hq)
    · exact hspanV
    · exact hbW
    · exact hbS
    · exact hbR
  have hbZero : ∀ e : ChordIndex 7,
      ¬ (e.val.1 ∈ U ∧ e.val.2 ∈ U) → ¬ (e.val.1 ∈ V ∧ e.val.2 ∈ V) → b e = 0 := by
    intro e hU hV
    apply hbR
    intro heR
    rcases hsplitR e heR with h | h
    · exact hU h
    · exact hV h
  have hb0 := separating_case_tangent_zero hconf hdisj hcover hspanV hUne hbW hbZero hall
  exact hbne hb0

theorem verifiedM858_m3 (hM852 : M852) (hM854 : M854) (hM855 : M855) (hM856 : M856) :
    M858 := by
  intro X hsmall hp hrep i A hiA hAne hj
  by_contra hno
  rcases cut_partition_cases (R := repeatedEdges X) hiA hAne hj hno with
    ⟨U, V, hpU, hpV, hcover, hsubsing, hU0ne, hV0ne, hsplitR, hRpU, hRpV⟩ |
    ⟨U, V, hcover, hdisj, hUne, hVne, hsplitR⟩
  · have hinter : ∀ k, k ∈ U → k ∈ V → k = i :=
      fun k hkU hkV => hsubsing k i hkU hkV hpU hpV
    rcases card_four_shared hcover hpU hpV hsubsing with hU4 | hV4
    · exact shared_case_false hM852 hM854 hM855 hsmall hp hpV hpU
        (fun q => (hcover q).symm)
        (fun k hkV hkU => hinter k hkU hkV)
        (fun a b haV haU hbV hbU => hsubsing a b haU haV hbU hbV)
        hV0ne hU0ne (fun e he => (hsplitR e he).symm)
        hRpV hRpU hU4 hrep
    · exact shared_case_false hM852 hM854 hM855 hsmall hp hpU hpV hcover hinter
        hsubsing hU0ne hV0ne hsplitR hRpU hRpV hV4 hrep
  · rcases card_four_disjoint hcover hdisj with hU4 | hV4
    · exact disjoint_case_false hM852 hM854 hM855 hsmall hp
        (fun q => (hcover q).symm)
        (fun a haV haU => hdisj a haU haV)
        hVne hUne (fun e he => (hsplitR e he).symm) hU4 hrep
    · exact disjoint_case_false hM852 hM854 hM855 hsmall hp hcover hdisj
        hUne hVne hsplitR hV4 hrep

end Sphere.Proofs.M858Work
