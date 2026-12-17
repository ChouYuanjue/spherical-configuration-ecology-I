import SphereWork.M861.Adjacency
import SphereWork.M861.Sym

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks
open SphereWork.M861
open SphereWork.M861.Recovery

namespace SphereWork.M861

lemma adj_comm_iff (e f : ChordIndex 7) :
    Recovery.Adj e f ↔ Recovery.Adj f e := by
  unfold Recovery.Adj
  constructor <;> rintro ⟨hne, v, hv1, hv2⟩
  · exact ⟨Ne.symm hne, v, hv2, hv1⟩
  · exact ⟨Ne.symm hne, v, hv2, hv1⟩

open Classical in
lemma adj_iff_two_le_cCount_of_either_not_badTriple {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {e f : ChordIndex 7} (hef : e ≠ f)
    (hnot : (∀ T ∈ badFinset X, e ∉ completeEdgeSet T) ∨
      (∀ T ∈ badFinset X, f ∉ completeEdgeSet T)) :
    Recovery.Adj e f ↔ 2 ≤ Recovery.cCount (badFinset X) e f := by
  classical
  constructor
  · intro hadj
    rcases hnot with he | hf
    · exact cCount_ge_two_of_adj_of_not_badTriple hG hef hadj he
    · have hadj' : Recovery.Adj f e := (adj_comm_iff e f).mp hadj
      have h2 := cCount_ge_two_of_adj_of_not_badTriple hG (Ne.symm hef) hadj' hf
      rwa [cCount_comm (badFinset X) f e] at h2
  · intro h2
    by_contra hnotadj
    have hcard4 : (Recovery.endpoints e ∪ Recovery.endpoints f).card = 4 :=
      Recovery.union_endpoints_card_of_not_adj hef hnotadj
    have hle := Recovery.cCount_le_one_of_card4 (badFinset X) e f hcard4
    omega

lemma badTriple_exists_iff_map {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2) (z : ChordIndex 7) :
    (∃ T ∈ badFinset X, z ∈ completeEdgeSet T) ↔
      ∃ T ∈ badFinset X, edgePerm X hcard z ∈ completeEdgeSet T := by
  classical
  let p := edgePerm X hcard
  constructor
  · rintro ⟨T, hT, hzT⟩
    obtain ⟨hT'mem, _⟩ := pushBad_props (X := X) hG hpres hcard hT
    refine ⟨pushBad hG hpres hcard T, hT'mem, ?_⟩
    exact (edgePerm_mem_pushBad_iff hG hpres hcard hT z).mpr hzT
  · rintro ⟨T, hT, hpzT⟩
    have hT0mem : pushBad hG hpres hcard T ∈ badFinset X :=
      (pushBad_props (X := X) hG hpres hcard hT).1
    refine ⟨pushBad hG hpres hcard T, hT0mem, ?_⟩
    have hinv := pushBad_involutive hG hpres hcard hT
    have hmem_img : p z ∈ completeEdgeSet (pushBad hG hpres hcard (pushBad hG hpres hcard T)) := by
      simpa [hinv] using hpzT
    exact (edgePerm_mem_pushBad_iff hG hpres hcard hT0mem z).mp hmem_img

lemma not_adj_of_disjoint_badTriangles {X : Points 7} {T1 T2 : Finset (Fin 7)}
    (hdisj : T1 ∩ T2 = ∅) {e f : ChordIndex 7}
    (he : e ∈ completeEdgeSet T1) (hf : f ∈ completeEdgeSet T2) :
    ¬ Recovery.Adj e f := by
  intro hadj
  obtain ⟨_, v, hv1, hv2⟩ := hadj
  have hv_e : v ∈ Recovery.endpoints e := by rwa [Recovery.incident_iff_mem] at hv1
  have hv_f : v ∈ Recovery.endpoints f := by rwa [Recovery.incident_iff_mem] at hv2
  have hvT1 : v ∈ T1 := endpoints_subset_of_mem_completeEdgeSet he hv_e
  have hvT2 : v ∈ T2 := endpoints_subset_of_mem_completeEdgeSet hf hv_f
  have hmem : v ∈ T1 ∩ T2 := Finset.mem_inter.mpr ⟨hvT1, hvT2⟩
  rw [hdisj] at hmem
  simp at hmem

open Classical in
lemma edgePerm_preserves_Adj {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X)
    (hpres : preservesClasses X (edgeClasses X))
    (hcard : ∀ e, (gramFiber X e).card ≤ 2) :
    ∀ e f : ChordIndex 7,
      Recovery.Adj (edgePerm X hcard e) (edgePerm X hcard f) ↔ Recovery.Adj e f := by
  classical
  intro e f
  let p := edgePerm X hcard
  have hp_inv : ∀ z, p (p z) = z := fun z => edgePerm_involutive hcard z
  by_cases hef : e = f
  · subst hef
    constructor <;> intro h <;> exact absurd rfl h.1
  · have hpef : p e ≠ p f := fun h => hef (p.injective h)
    have hbad_e := badTriple_exists_iff_map hG hpres hcard e
    have hbad_f := badTriple_exists_iff_map hG hpres hcard f
    by_cases he : ∃ T ∈ badFinset X, e ∈ completeEdgeSet T
    · by_cases hf : ∃ T ∈ badFinset X, f ∈ completeEdgeSet T
      · -- both edges lie in bad triangles
        obtain ⟨Te, heTe, heTemem⟩ := he
        obtain ⟨Tf, hfTf, hfTfmem⟩ := hf
        have hTe' := (pushBad_props (X := X) hG hpres hcard heTe).1
        have hTf' := (pushBad_props (X := X) hG hpres hcard hfTf).1
        by_cases hTeTf : Te = Tf
        · subst hTeTf
          have hleft : Recovery.Adj e f :=
            two_edges_in_triangle_adj (badTriple_card ((mem_badFinset).mp heTe))
              heTemem hfTfmem hef
          have hpe_mem : p e ∈ completeEdgeSet (pushBad hG hpres hcard Te) :=
            (edgePerm_mem_pushBad_iff hG hpres hcard heTe e).mpr heTemem
          have hpf_mem : p f ∈ completeEdgeSet (pushBad hG hpres hcard Te) := by
            -- f ∈ completeEdgeSet Te (heTe= hfTf? after subst Tf=Te, hfTfmem works)
            exact (edgePerm_mem_pushBad_iff hG hpres hcard heTe f).mpr hfTfmem
          have hright : Recovery.Adj (p e) (p f) :=
            two_edges_in_triangle_adj
              (badTriple_card ((mem_badFinset).mp hTe')) hpe_mem hpf_mem hpef
          exact ⟨fun _ => hleft, fun _ => hright⟩
        · -- distinct bad triangles
          have hTe'Tf' : pushBad hG hpres hcard Te ≠ pushBad hG hpres hcard Tf := by
            intro h
            apply hTeTf
            have hinv1 := pushBad_involutive hG hpres hcard heTe
            have hinv2 := pushBad_involutive hG hpres hcard hfTf
            rw [← hinv1, ← hinv2, h]
          by_cases hint : (Te ∩ Tf).Nonempty
          · -- intersecting triangles
            have hInt_card : (Te ∩ Tf).card = 1 := by
              have hle := (badFamily_badFinset hG).inter_le_one heTe hfTf hTeTf
              have hpos := Finset.card_pos.mpr hint
              omega
            obtain ⟨a, haeq⟩ := Finset.card_eq_one.mp hInt_card
            have hint' : (pushBad hG hpres hcard Te ∩
                pushBad hG hpres hcard Tf).Nonempty := by
              by_contra hcon
              have hempty' : pushBad hG hpres hcard Te ∩
                  pushBad hG hpres hcard Tf = ∅ :=
                Finset.not_nonempty_iff_eq_empty.mp hcon
              obtain ⟨e0, he0, f0, hf0, hzero⟩ :=
                exists_zero_cCount_of_intersect_badTriangles hG heTe hfTf hTeTf hint
              have he0' : p e0 ∈ completeEdgeSet (pushBad hG hpres hcard Te) :=
                (edgePerm_mem_pushBad_iff hG hpres hcard heTe e0).mpr he0
              have hf0' : p f0 ∈ completeEdgeSet (pushBad hG hpres hcard Tf) :=
                (edgePerm_mem_pushBad_iff hG hpres hcard hfTf f0).mpr hf0
              have hc1 := cCount_eq_one_of_badTriangles_disjoint hG hTe' hTf'
                hempty' he0' hf0'
              have hc0 := cCount_edgePerm_eq hG hpres hcard e0 f0
              rw [hc0, hzero] at hc1
              norm_num at hc1
            have hInt'_card : (pushBad hG hpres hcard Te ∩
                pushBad hG hpres hcard Tf).card = 1 := by
              have hle := (badFamily_badFinset hG).inter_le_one hTe' hTf' hTe'Tf'
              have hpos := Finset.card_pos.mpr hint'
              omega
            obtain ⟨a', ha'eq⟩ := Finset.card_eq_one.mp hInt'_card
            have hleft_iff := adj_iff_zeroRow_ne_two_of_intersect hG heTe hfTf hTeTf
              haeq heTemem hfTfmem
            have hpe_mem' : p e ∈ completeEdgeSet (pushBad hG hpres hcard Te) :=
              (edgePerm_mem_pushBad_iff hG hpres hcard heTe e).mpr heTemem
            have hpf_mem' : p f ∈ completeEdgeSet (pushBad hG hpres hcard Tf) :=
              (edgePerm_mem_pushBad_iff hG hpres hcard hfTf f).mpr hfTfmem
            have hright_iff := adj_iff_zeroRow_ne_two_of_intersect hG hTe' hTf' hTe'Tf'
              ha'eq hpe_mem' hpf_mem'
            rw [hleft_iff, hright_iff]
            rw [zeroRow_pushBad_eq hG hpres hcard hfTf e,
              zeroRow_pushBad_eq hG hpres hcard heTe f]
          · -- disjoint bad triangles
            have hempty : Te ∩ Tf = ∅ := Finset.not_nonempty_iff_eq_empty.mp hint
            have hempty' : pushBad hG hpres hcard Te ∩
                pushBad hG hpres hcard Tf = ∅ := by
              by_contra hneempty
              have hnex : (pushBad hG hpres hcard Te ∩
                  pushBad hG hpres hcard Tf).Nonempty :=
                Finset.nonempty_iff_ne_empty.mpr hneempty
              obtain ⟨e0, he0, f0, hf0, hzero⟩ :=
                exists_zero_cCount_of_intersect_badTriangles hG hTe' hTf' hTe'Tf' hnex
              -- pull back e0, f0 to Te, Tf
              have hxe : p e0 ∈ completeEdgeSet Te := by
                have := (edgePerm_mem_pushBad_iff hG hpres hcard heTe (p e0)).mp ?_
                · exact this
                · simpa [p, hp_inv] using he0
              have hyf : p f0 ∈ completeEdgeSet Tf := by
                have := (edgePerm_mem_pushBad_iff hG hpres hcard hfTf (p f0)).mp ?_
                · exact this
                · simpa [p, hp_inv] using hf0
              have hc1 := cCount_eq_one_of_badTriangles_disjoint hG heTe hfTf hempty hxe hyf
              have hc0 := cCount_edgePerm_eq hG hpres hcard (p e0) (p f0)
              simp only [p, hp_inv] at hc0
              rw [hc0] at hzero
              have hc1' : Recovery.cCount (badFinset X)
                  (edgePerm X hcard e0) (edgePerm X hcard f0) = 1 := by
                simpa [p] using hc1
              rw [hc1'] at hzero
              norm_num at hzero
            have hleft_not : ¬ Recovery.Adj e f :=
              not_adj_of_disjoint_badTriangles (X := X) hempty heTemem hfTfmem
            have hpe_mem' : p e ∈ completeEdgeSet (pushBad hG hpres hcard Te) :=
              (edgePerm_mem_pushBad_iff hG hpres hcard heTe e).mpr heTemem
            have hpf_mem' : p f ∈ completeEdgeSet (pushBad hG hpres hcard Tf) :=
              (edgePerm_mem_pushBad_iff hG hpres hcard hfTf f).mpr hfTfmem
            have hright_not : ¬ Recovery.Adj (p e) (p f) :=
              not_adj_of_disjoint_badTriangles (X := X) hempty' hpe_mem' hpf_mem'
            constructor
            · intro h; exact absurd h hright_not
            · intro h; exact absurd h hleft_not
      · -- e in a bad triangle, f not
        have hfnot : ∀ T ∈ badFinset X, f ∉ completeEdgeSet T := by
          intro T hT hfT; exact hf ⟨T, hT, hfT⟩
        have hpfnot : ∀ T ∈ badFinset X, p f ∉ completeEdgeSet T := by
          intro T hT hpfT
          exact hf (hbad_f.mpr ⟨T, hT, hpfT⟩)
        have h1 := adj_iff_two_le_cCount_of_either_not_badTriple hG hef (Or.inr hfnot)
        have h2 := adj_iff_two_le_cCount_of_either_not_badTriple hG hpef (Or.inr hpfnot)
        rw [h1, h2]
        have hc := cCount_edgePerm_eq hG hpres hcard e f
        rw [hc]
    · -- e not in any bad triangle
      have hnot : ∀ T ∈ badFinset X, e ∉ completeEdgeSet T := by
        intro T hT heT; exact he ⟨T, hT, heT⟩
      have hpnot : ∀ T ∈ badFinset X, p e ∉ completeEdgeSet T := by
        intro T hT hpeT
        exact he (hbad_e.mpr ⟨T, hT, hpeT⟩)
      have h1 := adj_iff_two_le_cCount_of_either_not_badTriple hG hef (Or.inl hnot)
      have h2 := adj_iff_two_le_cCount_of_either_not_badTriple hG hpef (Or.inl hpnot)
      rw [h1, h2]
      have hc := cCount_edgePerm_eq hG hpres hcard e f
      rw [hc]

end SphereWork.M861
