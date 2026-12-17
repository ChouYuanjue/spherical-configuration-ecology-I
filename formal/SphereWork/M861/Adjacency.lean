import SphereWork.M861.BadPerm

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks
open SphereWork.M861
open SphereWork.M861.Recovery
open SphereWork.M861.Finite (mkEdge)

namespace SphereWork.M861

open Classical in
lemma cCount_comm (bad : Finset (Finset (Fin 7))) (e f : ChordIndex 7) :
    Recovery.cCount bad e f = Recovery.cCount bad f e := by
  classical
  unfold Recovery.cCount
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

lemma third_of_two_endpoints_subset_triple {T : Finset (Fin 7)}
    (hT : T.card = 3) {e : ChordIndex 7} (he : e ∈ completeEdgeSet T) :
    ∃ a : Fin 7, a ∈ T ∧ a ∉ Recovery.endpoints e ∧
      T = insert a (Recovery.endpoints e) := by
  classical
  have hsub : Recovery.endpoints e ⊆ T := endpoints_subset_of_mem_completeEdgeSet he
  have hcardE : (Recovery.endpoints e).card = 2 := Recovery.endpoints_card e
  have hex : ∃ a ∈ T, a ∉ Recovery.endpoints e := by
    by_contra h
    push Not at h
    have hTeq : T ⊆ Recovery.endpoints e := h
    have : T = Recovery.endpoints e :=
      Finset.eq_of_subset_of_card_le hTeq (by rw [hcardE, hT]; norm_num)
    rw [this] at hT
    omega
  obtain ⟨a, haT, haE⟩ := hex
  refine ⟨a, haT, haE, ?_⟩
  have hinsub : insert a (Recovery.endpoints e) ⊆ T :=
    Finset.insert_subset_iff.mpr ⟨haT, hsub⟩
  have hcard_ins : (insert a (Recovery.endpoints e)).card = 3 := by
    rw [Finset.card_insert_of_notMem haE, hcardE]
  exact (Finset.eq_of_subset_of_card_le hinsub (by omega)).symm

open Classical in
lemma cCount_eq_one_of_badTriangles_disjoint {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {T1 T2 : Finset (Fin 7)}
    (hT1 : T1 ∈ badFinset X) (hT2 : T2 ∈ badFinset X)
    (hdisj : T1 ∩ T2 = ∅)
    {e f : ChordIndex 7} (he : e ∈ completeEdgeSet T1)
    (hf : f ∈ completeEdgeSet T2) :
    Recovery.cCount (badFinset X) e f = 1 := by
  classical
  have hbad := badFamily_badFinset hG
  have hT1card : T1.card = 3 := hbad.card_eq_three hT1
  have hT2card : T2.card = 3 := hbad.card_eq_three hT2
  obtain ⟨a1, ha1T1, ha1E1, hT1eq⟩ :=
    third_of_two_endpoints_subset_triple hT1card he
  obtain ⟨a2, ha2T2, ha2E2, hT2eq⟩ :=
    third_of_two_endpoints_subset_triple hT2card hf
  obtain ⟨x, y, hxy, hE1eq⟩ := Finset.card_eq_two.mp (Recovery.endpoints_card e)
  obtain ⟨z, w, hzw, hE2eq⟩ := Finset.card_eq_two.mp (Recovery.endpoints_card f)
  have ha1U : a1 ∉ Recovery.endpoints e ∪ Recovery.endpoints f := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact ha1E1 h1
    · have ha1T2 : a1 ∈ T2 := endpoints_subset_of_mem_completeEdgeSet hf h2
      have : a1 ∈ T1 ∩ T2 := Finset.mem_inter.mpr ⟨ha1T1, ha1T2⟩
      rw [hdisj] at this; simp at this
  have ha2U : a2 ∉ Recovery.endpoints e ∪ Recovery.endpoints f := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · have ha2T1 : a2 ∈ T1 := endpoints_subset_of_mem_completeEdgeSet he h1
      have : a2 ∈ T1 ∩ T2 := Finset.mem_inter.mpr ⟨ha2T1, ha2T2⟩
      rw [hdisj] at this; simp at this
    · exact ha2E2 h2
  -- pairwise inequalities of x y z w
  have hxE1 : x ∈ Recovery.endpoints e := by rw [hE1eq]; simp
  have hyE1 : y ∈ Recovery.endpoints e := by rw [hE1eq]; simp
  have hzE2 : z ∈ Recovery.endpoints f := by rw [hE2eq]; simp
  have hwE2 : w ∈ Recovery.endpoints f := by rw [hE2eq]; simp
  have hxy' : x ≠ y := hxy
  have hzw' : z ≠ w := hzw
  have hcross : ∀ u ∈ ({x, y} : Finset (Fin 7)), ∀ v ∈ ({z, w} : Finset (Fin 7)), u ≠ v := by
    intro u hu v hv huv
    have huE1 : u ∈ Recovery.endpoints e := by rwa [hE1eq]
    have hvE2 : v ∈ Recovery.endpoints f := by rwa [hE2eq]
    have huT1 := endpoints_subset_of_mem_completeEdgeSet he huE1
    have hvT2 := endpoints_subset_of_mem_completeEdgeSet hf hvE2
    have hvT1 : v ∈ T1 := huv ▸ huT1
    have : v ∈ T1 ∩ T2 := Finset.mem_inter.mpr ⟨hvT1, hvT2⟩
    rw [hdisj] at this; simp at this
  have hxz : x ≠ z := hcross x (by simp) z (by simp)
  have hxw : x ≠ w := hcross x (by simp) w (by simp)
  have hyz : y ≠ z := hcross y (by simp) z (by simp)
  have hyw : y ≠ w := hcross y (by simp) w (by simp)
  -- rewrite T1 and T2
  have hT1eq' : T1 = ({a1, x, y} : Finset (Fin 7)) := by
    rw [hT1eq, hE1eq]
  have hT2eq' : T2 = ({a2, z, w} : Finset (Fin 7)) := by
    rw [hT2eq, hE2eq]
  have hvalidU : Recovery.valid4 (badFinset X)
      (Recovery.endpoints e ∪ Recovery.endpoints f) := by
    have hUeq : Recovery.endpoints e ∪ Recovery.endpoints f =
        ({x, y, z, w} : Finset (Fin 7)) := by
      rw [hE1eq, hE2eq]
      ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hUeq]
    have hT1'' : ({a1, x, y} : Finset (Fin 7)) ∈ badFinset X := by
      rwa [← hT1eq']
    have hT2'' : ({a2, z, w} : Finset (Fin 7)) ∈ badFinset X := by
      rwa [← hT2eq']
    have ha1U' : a1 ∉ ({x, y, z, w} : Finset (Fin 7)) := by
      rw [← hUeq]; exact ha1U
    have ha2U' : a2 ∉ ({x, y, z, w} : Finset (Fin 7)) := by
      rw [← hUeq]; exact ha2U
    exact valid4_quad_partition hbad hxy hxz hxw hyz hyw hzw
      ha1U' ha2U' hT1'' hT2''
  have hUcard : (Recovery.endpoints e ∪ Recovery.endpoints f).card = 4 := by
    have hUeq : Recovery.endpoints e ∪ Recovery.endpoints f =
        ({x, y, z, w} : Finset (Fin 7)) := by
      rw [hE1eq, hE2eq]
      ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hUeq]
    exact card_quad_eq_four' x y z w hxy hxz hxw hyz hyw hzw
  exact Recovery.cCount_eq_one_of_card4_valid (badFinset X) e f hUcard hvalidU


lemma ne_zero_of_one_le {n : ℕ} (h : 1 ≤ n) : n ≠ 0 := by omega

open Classical in
lemma intersect_triangles_zero_counts {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {a b c d e : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hT1 : ({a, b, c} : Finset (Fin 7)) ∈ badFinset X)
    (hT2 : ({a, d, e} : Finset (Fin 7)) ∈ badFinset X) :
    ((completeEdgeSet ({a, d, e} : Finset (Fin 7))).filter
        (fun f => Recovery.cCount (badFinset X) (mkEdge b c hbc) f = 0)).card = 2 ∧
    ((completeEdgeSet ({a, d, e} : Finset (Fin 7))).filter
        (fun f => Recovery.cCount (badFinset X) (mkEdge a b hab) f = 0)).card = 1 ∧
    ((completeEdgeSet ({a, d, e} : Finset (Fin 7))).filter
        (fun f => Recovery.cCount (badFinset X) (mkEdge a c hac) f = 0)).card = 1 ∧
    ((completeEdgeSet ({a, b, c} : Finset (Fin 7))).filter
        (fun g => Recovery.cCount (badFinset X) g (mkEdge d e hde) = 0)).card = 2 ∧
    ((completeEdgeSet ({a, b, c} : Finset (Fin 7))).filter
        (fun g => Recovery.cCount (badFinset X) g (mkEdge a d had) = 0)).card = 1 ∧
    ((completeEdgeSet ({a, b, c} : Finset (Fin 7))).filter
        (fun g => Recovery.cCount (badFinset X) g (mkEdge a e hae) = 0)).card = 1 := by
  classical
  obtain ⟨hzc1, hzc2, hopp, hzc3, hzc4, hp1, hp2, hp3, hp4⟩ :=
    intersect_triangles_table hG hab hac had hae hbc hbd hbe hcd hce hde hT1 hT2
  have hnz1 : Recovery.cCount (badFinset X) (mkEdge a b hab) (mkEdge a d had) ≠ 0 :=
    ne_zero_of_one_le hp1
  have hnz2 : Recovery.cCount (badFinset X) (mkEdge a b hab) (mkEdge a e hae) ≠ 0 :=
    ne_zero_of_one_le hp2
  have hnz3 : Recovery.cCount (badFinset X) (mkEdge a c hac) (mkEdge a d had) ≠ 0 :=
    ne_zero_of_one_le hp3
  have hnz4 : Recovery.cCount (badFinset X) (mkEdge a c hac) (mkEdge a e hae) ≠ 0 :=
    ne_zero_of_one_le hp4
  -- row bc: zeros at ad, ae
  have hrow_bc : ((completeEdgeSet ({a, d, e} : Finset (Fin 7))).filter
      (fun f => Recovery.cCount (badFinset X) (mkEdge b c hbc) f = 0)) =
      ({mkEdge a d had, mkEdge a e hae} : Finset (ChordIndex 7)) := by
    ext f
    rw [Finset.mem_filter, mem_completeEdgeSet_triple_iff had hae hde]
    constructor
    · rintro ⟨hf, hzero⟩
      rcases hf with rfl | rfl | rfl
      · simp
      · simp
      · exfalso
        rw [hopp] at hzero
        norm_num at hzero
    · intro hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact ⟨Or.inl rfl, hzc1⟩
      · exact ⟨Or.inr (Or.inl rfl), hzc2⟩
  have hrow_bc_card : ((completeEdgeSet ({a, d, e} : Finset (Fin 7))).filter
      (fun f => Recovery.cCount (badFinset X) (mkEdge b c hbc) f = 0)).card = 2 := by
    rw [hrow_bc, Finset.card_pair]
    intro h
    have hp := congrArg Recovery.endpoints h
    rw [endpoints_mkEdge, endpoints_mkEdge] at hp
    have hdmem : d ∈ ({a, e} : Finset (Fin 7)) := by rw [← hp]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdmem
    exact hdmem.elim (fun hda => had hda.symm) hde
  -- row ab: zero only at de
  have hrow_ab : ((completeEdgeSet ({a, d, e} : Finset (Fin 7))).filter
      (fun f => Recovery.cCount (badFinset X) (mkEdge a b hab) f = 0)) =
      ({mkEdge d e hde} : Finset (ChordIndex 7)) := by
    ext f
    rw [Finset.mem_filter, mem_completeEdgeSet_triple_iff had hae hde]
    constructor
    · rintro ⟨hf, hzero⟩
      rcases hf with rfl | rfl | rfl
      · exact absurd hzero hnz1
      · exact absurd hzero hnz2
      · simp
    · intro hf
      simp only [Finset.mem_singleton] at hf
      subst hf
      exact ⟨Or.inr (Or.inr rfl), hzc3⟩
  have hrow_ab_card : ((completeEdgeSet ({a, d, e} : Finset (Fin 7))).filter
      (fun f => Recovery.cCount (badFinset X) (mkEdge a b hab) f = 0)).card = 1 := by
    rw [hrow_ab, Finset.card_singleton]
  -- row ac: zero only at de
  have hrow_ac : ((completeEdgeSet ({a, d, e} : Finset (Fin 7))).filter
      (fun f => Recovery.cCount (badFinset X) (mkEdge a c hac) f = 0)) =
      ({mkEdge d e hde} : Finset (ChordIndex 7)) := by
    ext f
    rw [Finset.mem_filter, mem_completeEdgeSet_triple_iff had hae hde]
    constructor
    · rintro ⟨hf, hzero⟩
      rcases hf with rfl | rfl | rfl
      · exact absurd hzero hnz3
      · exact absurd hzero hnz4
      · simp
    · intro hf
      simp only [Finset.mem_singleton] at hf
      subst hf
      exact ⟨Or.inr (Or.inr rfl), hzc4⟩
  have hrow_ac_card : ((completeEdgeSet ({a, d, e} : Finset (Fin 7))).filter
      (fun f => Recovery.cCount (badFinset X) (mkEdge a c hac) f = 0)).card = 1 := by
    rw [hrow_ac, Finset.card_singleton]
  -- columns using cCount_comm
  have hcol_de : ((completeEdgeSet ({a, b, c} : Finset (Fin 7))).filter
      (fun g => Recovery.cCount (badFinset X) g (mkEdge d e hde) = 0)) =
      ({mkEdge a b hab, mkEdge a c hac} : Finset (ChordIndex 7)) := by
    ext g
    rw [Finset.mem_filter, mem_completeEdgeSet_triple_iff hab hac hbc]
    constructor
    · rintro ⟨hg, hzero⟩
      rcases hg with rfl | rfl | rfl
      · simp
      · simp
      · exfalso
        rw [hopp] at hzero
        norm_num at hzero
    · intro hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact ⟨Or.inl rfl, hzc3⟩
      · exact ⟨Or.inr (Or.inl rfl), hzc4⟩
  have hcol_de_card : ((completeEdgeSet ({a, b, c} : Finset (Fin 7))).filter
      (fun g => Recovery.cCount (badFinset X) g (mkEdge d e hde) = 0)).card = 2 := by
    rw [hcol_de, Finset.card_pair]
    intro h
    have hp := congrArg Recovery.endpoints h
    rw [endpoints_mkEdge, endpoints_mkEdge] at hp
    have hbmem : b ∈ ({a, c} : Finset (Fin 7)) := by rw [← hp]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbmem
    exact hbmem.elim (fun hba => hab hba.symm) hbc
  have hcol_ad : ((completeEdgeSet ({a, b, c} : Finset (Fin 7))).filter
      (fun g => Recovery.cCount (badFinset X) g (mkEdge a d had) = 0)) =
      ({mkEdge b c hbc} : Finset (ChordIndex 7)) := by
    ext g
    rw [Finset.mem_filter, mem_completeEdgeSet_triple_iff hab hac hbc]
    constructor
    · rintro ⟨hg, hzero⟩
      rcases hg with rfl | rfl | rfl
      · exact absurd hzero hnz1
      · exact absurd hzero hnz3
      · simp
    · intro hg
      simp only [Finset.mem_singleton] at hg
      subst hg
      exact ⟨Or.inr (Or.inr rfl), hzc1⟩
  have hcol_ad_card : ((completeEdgeSet ({a, b, c} : Finset (Fin 7))).filter
      (fun g => Recovery.cCount (badFinset X) g (mkEdge a d had) = 0)).card = 1 := by
    rw [hcol_ad, Finset.card_singleton]
  have hcol_ae : ((completeEdgeSet ({a, b, c} : Finset (Fin 7))).filter
      (fun g => Recovery.cCount (badFinset X) g (mkEdge a e hae) = 0)) =
      ({mkEdge b c hbc} : Finset (ChordIndex 7)) := by
    ext g
    rw [Finset.mem_filter, mem_completeEdgeSet_triple_iff hab hac hbc]
    constructor
    · rintro ⟨hg, hzero⟩
      rcases hg with rfl | rfl | rfl
      · exact absurd hzero hnz2
      · exact absurd hzero hnz4
      · simp
    · intro hg
      simp only [Finset.mem_singleton] at hg
      subst hg
      exact ⟨Or.inr (Or.inr rfl), hzc2⟩
  have hcol_ae_card : ((completeEdgeSet ({a, b, c} : Finset (Fin 7))).filter
      (fun g => Recovery.cCount (badFinset X) g (mkEdge a e hae) = 0)).card = 1 := by
    rw [hcol_ae, Finset.card_singleton]
  exact ⟨hrow_bc_card, hrow_ab_card, hrow_ac_card, hcol_de_card, hcol_ad_card, hcol_ae_card⟩


lemma exists_five_of_intersect_badTriples {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {T1 T2 : Finset (Fin 7)}
    (h1 : T1 ∈ badFinset X) (h2 : T2 ∈ badFinset X) (hne : T1 ≠ T2)
    (hint : (T1 ∩ T2).Nonempty) :
    ∃ a b c d e : Fin 7,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧
      b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      T1 = ({a, b, c} : Finset (Fin 7)) ∧
      T2 = ({a, d, e} : Finset (Fin 7)) ∧
      T1 ∩ T2 = ({a} : Finset (Fin 7)) := by
  classical
  have hbad := badFamily_badFinset hG
  have hinter_le := hbad.inter_le_one h1 h2 hne
  have hcard_pos : 0 < (T1 ∩ T2).card := Finset.card_pos.mpr hint
  have hcard1 : (T1 ∩ T2).card = 1 := by omega
  obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hcard1
  have ha1 : a ∈ T1 := (Finset.mem_inter.mp (by rw [haEq]; simp)).1
  have ha2 : a ∈ T2 := (Finset.mem_inter.mp (by rw [haEq]; simp)).2
  have hT1card : T1.card = 3 := hbad.card_eq_three h1
  have hT2card : T2.card = 3 := hbad.card_eq_three h2
  have hT1erase : (T1.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha1, hT1card]
  have hT2erase : (T2.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha2, hT2card]
  obtain ⟨b, c, hbc, hT1eraseEq⟩ := Finset.card_eq_two.mp hT1erase
  obtain ⟨d, e, hde, hT2eraseEq⟩ := Finset.card_eq_two.mp hT2erase
  have hbT1 : b ∈ T1 := (Finset.mem_erase.mp (by rw [hT1eraseEq]; simp)).2
  have hcT1 : c ∈ T1 := (Finset.mem_erase.mp (by rw [hT1eraseEq]; simp)).2
  have hdT2 : d ∈ T2 := (Finset.mem_erase.mp (by rw [hT2eraseEq]; simp)).2
  have heT2 : e ∈ T2 := (Finset.mem_erase.mp (by rw [hT2eraseEq]; simp)).2
  have hba : b ≠ a := (Finset.mem_erase.mp (by rw [hT1eraseEq]; simp)).1
  have hca : c ≠ a := (Finset.mem_erase.mp (by rw [hT1eraseEq]; simp)).1
  have hda : d ≠ a := (Finset.mem_erase.mp (by rw [hT2eraseEq]; simp)).1
  have hea : e ≠ a := (Finset.mem_erase.mp (by rw [hT2eraseEq]; simp)).1
  have hT1eq : T1 = ({a, b, c} : Finset (Fin 7)) := by
    have : T1 = insert a (T1.erase a) := (Finset.insert_erase ha1).symm
    rw [this, hT1eraseEq]
  have hT2eq : T2 = ({a, d, e} : Finset (Fin 7)) := by
    have : T2 = insert a (T2.erase a) := (Finset.insert_erase ha2).symm
    rw [this, hT2eraseEq]
  have cross_ne : ∀ x ∈ ({b, c} : Finset (Fin 7)), ∀ y ∈ ({d, e} : Finset (Fin 7)), x ≠ y := by
    intro x hx y hy hxy
    have hxT1 : x ∈ T1 := by
      rw [hT1eq]; simp at hx ⊢; tauto
    have hyT2 : y ∈ T2 := by
      rw [hT2eq]; simp at hy ⊢; tauto
    have hyT1 : y ∈ T1 := hxy ▸ hxT1
    have hyinter : y ∈ T1 ∩ T2 := Finset.mem_inter.mpr ⟨hyT1, hyT2⟩
    rw [haEq] at hyinter
    simp only [Finset.mem_singleton] at hyinter
    have hy2 : y = d ∨ y = e := by simpa using hy
    rcases hy2 with rfl | rfl
    · exact hda hyinter
    · exact hea hyinter
  have hbd : b ≠ d := cross_ne b (by simp) d (by simp)
  have hbe : b ≠ e := cross_ne b (by simp) e (by simp)
  have hcd : c ≠ d := cross_ne c (by simp) d (by simp)
  have hce : c ≠ e := cross_ne c (by simp) e (by simp)
  exact ⟨a, b, c, d, e, hba.symm, hca.symm, hda.symm, hea.symm,
    hbc, hbd, hbe, hcd, hce, hde, hT1eq, hT2eq, haEq⟩

def zeroRow (X : Points 7) (T2 : Finset (Fin 7)) (e : ChordIndex 7) : ℕ :=
  ((completeEdgeSet T2).filter (fun f =>
    Recovery.cCount (badFinset X) e f = 0)).card

open Classical in
lemma zeroRow_pushBad_eq {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2)
    {T2 : Finset (Fin 7)} (hT2 : T2 ∈ badFinset X) (e : ChordIndex 7) :
    zeroRow X (pushBad hG hpres hcard T2) (edgePerm X hcard e) = zeroRow X T2 e := by
  classical
  let p := edgePerm X hcard
  let A := (completeEdgeSet T2).filter (fun f : ChordIndex 7 =>
    Recovery.cCount (badFinset X) e f = 0)
  let B := (completeEdgeSet (pushBad hG hpres hcard T2)).filter (fun f : ChordIndex 7 =>
    Recovery.cCount (badFinset X) (p e) f = 0)
  obtain ⟨_, himg⟩ := pushBad_props (X := X) hG hpres hcard hT2
  change B.card = A.card
  symm
  refine Finset.card_bij (fun f _ => p f) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    obtain ⟨hfmem, hfzero⟩ := hf
    refine ⟨?_, ?_⟩
    · rw [← himg]
      exact Finset.mem_map.mpr ⟨f, hfmem, rfl⟩
    · rw [cCount_edgePerm_eq hG hpres hcard e f]
      exact hfzero
  · intro f1 _ f2 _ hEq
    exact p.injective hEq
  · intro f' hf'
    rw [Finset.mem_filter] at hf'
    obtain ⟨hf'mem, hf'zero⟩ := hf'
    have hfmem : p f' ∈ completeEdgeSet T2 := by
      have hfmap : f' ∈ (completeEdgeSet T2).map p.toEmbedding := by
        rw [himg]; exact hf'mem
      obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp hfmap
      have hx' : x = p f' := by
        have := congrArg (fun z => p z) hxe
        simpa [p, edgePerm_involutive hcard] using this
      rwa [← hx']
    refine ⟨p f', ?_, by simp [p, edgePerm_involutive hcard]⟩
    rw [Finset.mem_filter]
    refine ⟨hfmem, ?_⟩
    have hpe2 : p (p e) = e := edgePerm_involutive hcard e
    have hcz := cCount_edgePerm_eq hG hpres hcard (p e) f'
    rw [hpe2, hf'zero] at hcz
    exact hcz


lemma mkEdge_ne_of_left_not_mem {a b c d : Fin 7} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ∉ ({c, d} : Finset (Fin 7))) :
    mkEdge a b hab ≠ mkEdge c d hcd := by
  intro h
  have hp := congrArg Recovery.endpoints h
  rw [endpoints_mkEdge, endpoints_mkEdge] at hp
  apply hac
  have ha_mem : a ∈ ({a, b} : Finset (Fin 7)) := by simp
  rwa [hp] at ha_mem

open Classical in
lemma zeroRow_intersect_values {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {a b c d e : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hT1 : ({a, b, c} : Finset (Fin 7)) ∈ badFinset X)
    (hT2 : ({a, d, e} : Finset (Fin 7)) ∈ badFinset X) :
    zeroRow X ({a, d, e} : Finset (Fin 7)) (mkEdge b c hbc) = 2 ∧
    zeroRow X ({a, d, e} : Finset (Fin 7)) (mkEdge a b hab) = 1 ∧
    zeroRow X ({a, d, e} : Finset (Fin 7)) (mkEdge a c hac) = 1 ∧
    zeroRow X ({a, b, c} : Finset (Fin 7)) (mkEdge d e hde) = 2 ∧
    zeroRow X ({a, b, c} : Finset (Fin 7)) (mkEdge a d had) = 1 ∧
    zeroRow X ({a, b, c} : Finset (Fin 7)) (mkEdge a e hae) = 1 := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    intersect_triangles_zero_counts hG hab hac had hae hbc hbd hbe hcd hce hde hT1 hT2
  have swap_filter : ∀ (T : Finset (Fin 7)) (e0 : ChordIndex 7),
      ((completeEdgeSet T).filter (fun f =>
        Recovery.cCount (badFinset X) e0 f = 0)) =
      ((completeEdgeSet T).filter (fun f =>
        Recovery.cCount (badFinset X) f e0 = 0)) := by
    intro T e0
    apply Finset.filter_congr
    intro x hx
    rw [cCount_comm (badFinset X) e0 x]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [zeroRow] using h1
  · simpa [zeroRow] using h2
  · simpa [zeroRow] using h3
  · simp only [zeroRow]
    rw [swap_filter]
    exact h4
  · simp only [zeroRow]
    rw [swap_filter]
    exact h5
  · simp only [zeroRow]
    rw [swap_filter]
    exact h6

open Classical in
lemma zeroRow_eq_two_iff_not_shared_concrete {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {a b c d e : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hT1 : ({a, b, c} : Finset (Fin 7)) ∈ badFinset X)
    (hT2 : ({a, d, e} : Finset (Fin 7)) ∈ badFinset X)
    {g : ChordIndex 7} (hg : g ∈ completeEdgeSet ({a, b, c} : Finset (Fin 7))) :
    zeroRow X ({a, d, e} : Finset (Fin 7)) g = 2 ↔
      a ∉ Recovery.endpoints g := by
  classical
  obtain ⟨hzb, hzab, hzac, hzde, hzad, hzae⟩ :=
    zeroRow_intersect_values hG hab hac had hae hbc hbd hbe hcd hce hde hT1 hT2
  rcases (mem_completeEdgeSet_triple_iff hab hac hbc).mp hg with rfl | rfl | rfl
  · -- g = ab
    constructor
    · intro h
      rw [hzab] at h
      norm_num at h
    · intro h
      exfalso
      apply h
      rw [endpoints_mkEdge]
      simp
  · -- g = ac
    constructor
    · intro h
      rw [hzac] at h
      norm_num at h
    · intro h
      exfalso
      apply h
      rw [endpoints_mkEdge]
      simp
  · -- g = bc
    constructor
    · intro _
      rw [endpoints_mkEdge]
      simp only [Recovery.endpoints, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · intro _
      exact hzb

open Classical in
lemma zeroRow_eq_two_iff_not_shared_right_concrete {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {a b c d e : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hT1 : ({a, b, c} : Finset (Fin 7)) ∈ badFinset X)
    (hT2 : ({a, d, e} : Finset (Fin 7)) ∈ badFinset X)
    {f : ChordIndex 7} (hf : f ∈ completeEdgeSet ({a, d, e} : Finset (Fin 7))) :
    zeroRow X ({a, b, c} : Finset (Fin 7)) f = 2 ↔
      a ∉ Recovery.endpoints f := by
  classical
  obtain ⟨hzb, hzab, hzac, hzde, hzad, hzae⟩ :=
    zeroRow_intersect_values hG hab hac had hae hbc hbd hbe hcd hce hde hT1 hT2
  rcases (mem_completeEdgeSet_triple_iff had hae hde).mp hf with rfl | rfl | rfl
  · constructor
    · intro h; rw [hzad] at h; norm_num at h
    · intro h; exfalso; apply h; rw [endpoints_mkEdge]; simp
  · constructor
    · intro h; rw [hzae] at h; norm_num at h
    · intro h; exfalso; apply h; rw [endpoints_mkEdge]; simp
  · constructor
    · intro _; rw [endpoints_mkEdge]; simp only [Recovery.endpoints, Finset.mem_insert, Finset.mem_singleton]; tauto
    · intro _; exact hzde

open Classical in
lemma adj_concrete_intersect_iff_shared {X : Points 7}
    {a b c d e : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    {g f : ChordIndex 7}
    (hg : g ∈ completeEdgeSet ({a, b, c} : Finset (Fin 7)))
    (hf : f ∈ completeEdgeSet ({a, d, e} : Finset (Fin 7))) :
    Recovery.Adj g f ↔ a ∈ Recovery.endpoints g ∧ a ∈ Recovery.endpoints f := by
  classical
  constructor
  · intro hadj
    have hgy : g = mkEdge a b hab ∨ g = mkEdge a c hac ∨ g = mkEdge b c hbc :=
      (mem_completeEdgeSet_triple_iff hab hac hbc).mp hg
    have hfy : f = mkEdge a d had ∨ f = mkEdge a e hae ∨ f = mkEdge d e hde :=
      (mem_completeEdgeSet_triple_iff had hae hde).mp hf
    have ha_g : a ∈ Recovery.endpoints g := by
      rcases hgy with rfl | rfl | rfl
      · rw [endpoints_mkEdge]; simp
      · rw [endpoints_mkEdge]; simp
      · exfalso
        obtain ⟨hne, v, hv1, hv2⟩ := hadj
        -- g=bc and f in T2; g endpoints {b,c}; no element of T2 equals b/c
        have hv1m : v ∈ Recovery.endpoints (mkEdge b c hbc) := by
          rwa [Recovery.incident_iff_mem] at hv1
        rw [endpoints_mkEdge] at hv1m
        have hmem : v ∈ Recovery.endpoints f := by
          rwa [Recovery.incident_iff_mem] at hv2
        have hvT2 : v ∈ ({a, d, e} : Finset (Fin 7)) :=
          endpoints_subset_of_mem_completeEdgeSet hf hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1m
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvT2
        rcases hv1m with rfl | rfl <;> rcases hvT2 with h | h | h <;> omega
    have ha_f : a ∈ Recovery.endpoints f := by
      rcases hfy with rfl | rfl | rfl
      · rw [endpoints_mkEdge]; simp
      · rw [endpoints_mkEdge]; simp
      · exfalso
        obtain ⟨hne, v, hv1, hv2⟩ := hadj
        have hv2m : v ∈ Recovery.endpoints (mkEdge d e hde) := by
          rwa [Recovery.incident_iff_mem] at hv2
        rw [endpoints_mkEdge] at hv2m
        have hmem : v ∈ Recovery.endpoints g := by
          rwa [Recovery.incident_iff_mem] at hv1
        have hvT1 : v ∈ ({a, b, c} : Finset (Fin 7)) :=
          endpoints_subset_of_mem_completeEdgeSet hg hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv2m
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvT1
        rcases hv2m with rfl | rfl <;> rcases hvT1 with h | h | h <;> omega
    exact ⟨ha_g, ha_f⟩
  · rintro ⟨hag, haf⟩
    refine ⟨?_, a, ?_, ?_⟩
    · intro hEq
      have hsubinter : Recovery.endpoints g ⊆
          (({a, b, c} : Finset (Fin 7)) ∩ ({a, d, e} : Finset (Fin 7))) := by
        intro x hx
        refine Finset.mem_inter.mpr ⟨endpoints_subset_of_mem_completeEdgeSet hg hx, ?_⟩
        rw [hEq] at hx
        exact endpoints_subset_of_mem_completeEdgeSet hf hx
      have hcard_le := Finset.card_le_card hsubinter
      have hinter_card : (({a, b, c} : Finset (Fin 7)) ∩
          ({a, d, e} : Finset (Fin 7))).card = 1 := by
        have hInterEq : (({a, b, c} : Finset (Fin 7)) ∩
            ({a, d, e} : Finset (Fin 7))) = ({a} : Finset (Fin 7)) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩
            rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;> omega
          · intro hx
            subst hx
            constructor <;> simp
        rw [hInterEq, Finset.card_singleton]
      rw [Recovery.endpoints_card, hinter_card] at hcard_le
      omega
    · rwa [Recovery.incident_iff_mem]
    · rwa [Recovery.incident_iff_mem]


lemma two_edges_in_triangle_adj {T : Finset (Fin 7)} (hT : T.card = 3)
    {e f : ChordIndex 7} (he : e ∈ completeEdgeSet T) (hf : f ∈ completeEdgeSet T)
    (hef : e ≠ f) : Recovery.Adj e f := by
  classical
  have hU := two_distinct_edges_in_triangle_union_eq hT he hf hef
  have hce := Recovery.endpoints_card e
  have hcf := Recovery.endpoints_card f
  have hinter_pos : 0 < (Recovery.endpoints e ∩ Recovery.endpoints f).card := by
    have hcard_union := Finset.card_union_add_card_inter
      (Recovery.endpoints e) (Recovery.endpoints f)
    rw [hU, hT, hce, hcf] at hcard_union
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hinter_pos
  refine ⟨hef, v, ?_, ?_⟩
  · rw [Recovery.incident_iff_mem]; exact (Finset.mem_inter.mp hv).1
  · rw [Recovery.incident_iff_mem]; exact (Finset.mem_inter.mp hv).2

lemma badTriple_unique_of_edge {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {T1 T2 : Finset (Fin 7)}
    {e : ChordIndex 7} (h1 : T1 ∈ badFinset X) (h2 : T2 ∈ badFinset X)
    (he1 : e ∈ completeEdgeSet T1) (he2 : e ∈ completeEdgeSet T2) : T1 = T2 := by
  have hbad := badFamily_badFinset hG
  have hmem1 := (mem_completeEdgeSet).mp he1
  have hmem2 := (mem_completeEdgeSet).mp he2
  exact hbad.eq_of_subset_pair h1 h2 (ne_of_lt e.2) hmem1.1 hmem1.2 hmem2.1 hmem2.2

lemma edgePerm_mem_pushBad_iff {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2)
    {T : Finset (Fin 7)} (hT : T ∈ badFinset X) (e : ChordIndex 7) :
    edgePerm X hcard e ∈ completeEdgeSet (pushBad hG hpres hcard T) ↔
      e ∈ completeEdgeSet T := by
  classical
  let p := edgePerm X hcard
  obtain ⟨_, himg⟩ := pushBad_props (X := X) hG hpres hcard hT
  rw [← himg, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hx' : x = e := by
      have := congrArg (fun z => p z) hxe
      simpa [p, edgePerm_involutive hcard] using this
    simpa [hx'] using hx
  · intro h
    exact ⟨e, h, rfl⟩

open Classical in
lemma exists_zero_cCount_of_intersect_badTriangles {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {T1 T2 : Finset (Fin 7)}
    (h1 : T1 ∈ badFinset X) (h2 : T2 ∈ badFinset X) (hne : T1 ≠ T2)
    (hint : (T1 ∩ T2).Nonempty) :
    ∃ e ∈ completeEdgeSet T1, ∃ f ∈ completeEdgeSet T2,
      Recovery.cCount (badFinset X) e f = 0 := by
  classical
  obtain ⟨a, b, c, d, e0, hab, hac, had, hae, hbc, hbd, hbe,
    hcd, hce, hde, hT1eq, hT2eq, hIntEq⟩ :=
    exists_five_of_intersect_badTriples hG h1 h2 hne hint
  refine ⟨mkEdge b c hbc, ?_, mkEdge a d had, ?_, ?_⟩
  · rw [hT1eq]
    exact (mem_completeEdgeSet_triple_iff hab hac hbc).mpr (Or.inr (Or.inr rfl))
  · rw [hT2eq]
    exact (mem_completeEdgeSet_triple_iff had hae hde).mpr (Or.inl rfl)
  · obtain ⟨hz1, _⟩ :=
      intersect_triangles_table hG hab hac had hae hbc hbd hbe hcd hce hde
        (by rwa [← hT1eq]) (by rwa [← hT2eq])
    exact hz1

open Classical in
lemma zeroRow_eq_two_iff_not_shared_of_intersect {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {T1 T2 : Finset (Fin 7)}
    (h1 : T1 ∈ badFinset X) (h2 : T2 ∈ badFinset X) (hne : T1 ≠ T2)
    {a : Fin 7} (hint : T1 ∩ T2 = ({a} : Finset (Fin 7)))
    {g : ChordIndex 7} (hg : g ∈ completeEdgeSet T1) :
    zeroRow X T2 g = 2 ↔ a ∉ Recovery.endpoints g := by
  classical
  have hint_ne : (T1 ∩ T2).Nonempty := by rw [hint]; simp
  obtain ⟨a0, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe,
    hcd, hce, hde, hT1eq, hT2eq, hIntEq⟩ :=
    exists_five_of_intersect_badTriples hG h1 h2 hne hint_ne
  have ha_eq : a = a0 := by
    have hsing : ({a} : Finset (Fin 7)) = {a0} := by
      rw [← hint, ← hIntEq]
    exact Finset.singleton_injective hsing
  subst ha_eq
  subst hT1eq
  subst hT2eq
  exact zeroRow_eq_two_iff_not_shared_concrete hG hab hac had hae hbc hbd hbe
    hcd hce hde (by assumption) (by assumption) hg

open Classical in
lemma zeroRow_eq_two_iff_not_shared_right_of_intersect {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {T1 T2 : Finset (Fin 7)}
    (h1 : T1 ∈ badFinset X) (h2 : T2 ∈ badFinset X) (hne : T1 ≠ T2)
    {a : Fin 7} (hint : T1 ∩ T2 = ({a} : Finset (Fin 7)))
    {f : ChordIndex 7} (hf : f ∈ completeEdgeSet T2) :
    zeroRow X T1 f = 2 ↔ a ∉ Recovery.endpoints f := by
  classical
  have hint_ne : (T1 ∩ T2).Nonempty := by rw [hint]; simp
  obtain ⟨a0, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe,
    hcd, hce, hde, hT1eq, hT2eq, hIntEq⟩ :=
    exists_five_of_intersect_badTriples hG h1 h2 hne hint_ne
  have ha_eq : a = a0 := by
    have hsing : ({a} : Finset (Fin 7)) = {a0} := by
      rw [← hint, ← hIntEq]
    exact Finset.singleton_injective hsing
  subst ha_eq
  subst hT1eq
  subst hT2eq
  exact zeroRow_eq_two_iff_not_shared_right_concrete hG hab hac had hae hbc hbd hbe
    hcd hce hde (by assumption) (by assumption) hf

open Classical in
lemma adj_iff_zeroRow_ne_two_of_intersect {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {T1 T2 : Finset (Fin 7)}
    (h1 : T1 ∈ badFinset X) (h2 : T2 ∈ badFinset X) (hne : T1 ≠ T2)
    {a : Fin 7} (hint : T1 ∩ T2 = ({a} : Finset (Fin 7)))
    {e f : ChordIndex 7} (he : e ∈ completeEdgeSet T1) (hf : f ∈ completeEdgeSet T2) :
    Recovery.Adj e f ↔ zeroRow X T2 e ≠ 2 ∧ zeroRow X T1 f ≠ 2 := by
  classical
  have hint_ne : (T1 ∩ T2).Nonempty := by rw [hint]; simp
  obtain ⟨a0, b, c, d, e0, hab, hac, had, hae, hbc, hbd, hbe,
    hcd, hce, hde, hT1eq, hT2eq, hIntEq⟩ :=
    exists_five_of_intersect_badTriples hG h1 h2 hne hint_ne
  have ha_eq : a = a0 := by
    have hsing : ({a} : Finset (Fin 7)) = {a0} := by
      rw [← hint, ← hIntEq]
    exact Finset.singleton_injective hsing
  subst ha_eq
  subst hT1eq
  subst hT2eq
  have hadj := adj_concrete_intersect_iff_shared (X := X) hab hac had hae hbc hbd hbe
    hcd hce hde he hf
  have hl := zeroRow_eq_two_iff_not_shared_concrete hG hab hac had hae hbc hbd hbe
    hcd hce hde (by assumption) (by assumption) he
  have hr := zeroRow_eq_two_iff_not_shared_right_concrete hG hab hac had hae hbc hbd hbe
    hcd hce hde (by assumption) (by assumption) hf
  rw [hadj]
  constructor
  · rintro ⟨hae, haf⟩
    exact ⟨fun h => (hl.mp h) hae, fun h => (hr.mp h) haf⟩
  · rintro ⟨hzi, hzf⟩
    exact ⟨by by_contra h; exact hzi (hl.mpr h), by by_contra h; exact hzf (hr.mpr h)⟩

end SphereWork.M861

