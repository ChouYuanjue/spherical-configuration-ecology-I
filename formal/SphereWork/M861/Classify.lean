import SphereWork.M861.Stress
import SphereWork.M861.Support
import SphereWork.M861.Graph
import SphereWork.M861.SupportAux
import SphereWork.M861.Finite

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks
open SphereWork.M861

namespace SphereWork.M861

lemma choose_four_two : Nat.choose 4 2 = 6 := by decide

lemma aSym_eq_symCoeff (a : EdgeSpace 7) (i j : Fin 7) :
    aSym a i j = symCoeff a i j := by
  unfold aSym symCoeff
  rfl

lemma symCoeff_eq_aSym (a : EdgeSpace 7) (i j : Fin 7) :
    symCoeff a i j = aSym a i j := (aSym_eq_symCoeff a i j).symm

/-! ## Cardinalities of complete edge sets -/

def edgeEnds (e : ChordIndex 7) : Finset (Fin 7) := {e.1.1, e.1.2}

lemma edgeEnds_card (e : ChordIndex 7) : (edgeEnds e).card = 2 := by
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.property
  simp [edgeEnds, hne]

lemma edgeEnds_injective : Function.Injective edgeEnds := by
  intro e f h
  rcases e with ⟨⟨a, b⟩, hab⟩
  rcases f with ⟨⟨c, d⟩, hcd⟩
  have ha : a ∈ ({c, d} : Finset (Fin 7)) := by
    have : a ∈ edgeEnds (⟨(c,d), hcd⟩ : ChordIndex 7) := by
      rw [← h]; simp [edgeEnds]
    simpa [edgeEnds] using this
  have hb : b ∈ ({c, d} : Finset (Fin 7)) := by
    have : b ∈ edgeEnds (⟨(c,d), hcd⟩ : ChordIndex 7) := by
      rw [← h]; simp [edgeEnds]
    simpa [edgeEnds] using this
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2
  · exact absurd (h1.trans h2.symm) (ne_of_lt hab)
  · apply Subtype.ext; exact Prod.ext h1 h2
  · have hlt1 : a.val < b.val := hab
    have hlt2 : c.val < d.val := hcd
    have e1 : a.val = d.val := congrArg Fin.val h1
    have e2 : b.val = c.val := congrArg Fin.val h2
    omega
  · exact absurd (h1.trans h2.symm) (ne_of_lt hab)

lemma completeEdgeSet_card (S : Finset (Fin 7)) :
    (completeEdgeSet S).card = Nat.choose S.card 2 := by
  classical
  have hbij : (completeEdgeSet S).card = (Finset.powersetCard 2 S).card := by
    refine Finset.card_bij (fun e _ => edgeEnds e) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_powersetCard]
      refine ⟨?_, edgeEnds_card e⟩
      intro v hv
      simp only [edgeEnds, Finset.mem_insert, Finset.mem_singleton] at hv
      have hmem := (mem_completeEdgeSet).mp he
      rcases hv with rfl | rfl
      · exact hmem.1
      · exact hmem.2
    · intro e1 he1 e2 he2 hEq
      exact edgeEnds_injective hEq
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      obtain ⟨hsub, hcard⟩ := hT
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      let e : ChordIndex 7 := if hlt : a < b then ⟨(a, b), hlt⟩
        else ⟨(b, a), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)⟩
      have he : e ∈ completeEdgeSet S := by
        rw [mem_completeEdgeSet]
        have ha : a ∈ S := hsub (by simp)
        have hb : b ∈ S := hsub (by simp)
        unfold e
        by_cases hlt : a < b <;> simp [hlt, ha, hb]
      refine ⟨e, he, ?_⟩
      ext v
      simp only [edgeEnds, Finset.mem_insert, Finset.mem_singleton]
      unfold e
      by_cases hlt : a < b <;> simp [hlt, or_comm]
  rw [hbij, Finset.card_powersetCard]

/-! ## Structural properties of minimal stresses -/

variable {X : Points 7} {a : EdgeSpace 7}

lemma normalStress_bridge : normalStress X a ↔ NormalStress X a := Iff.rfl

/-- A degree-two vertex yields two neighbors and a linear relation supported on the triple. -/
lemma degree_two_data (hconf : Configuration X) (hinner : InnerLower X)
    (ha : NormalStress X a) {i : Fin 7} (hdeg : deg a i = 2) :
    ∃ j k : Fin 7, j ≠ k ∧ nbrs a i = {j, k} ∧
      ∃ c : Fin 7 → ℝ, (∑ v : Fin 7, c v • X v = 0) ∧
        c i ≠ 0 ∧ c j ≠ 0 ∧ c k ≠ 0 ∧
        (∀ v, v ≠ i → v ≠ j → v ≠ k → c v = 0) := by
  obtain ⟨j, k, hjk, hcard⟩ := Finset.card_eq_two.mp hdeg
  exact ⟨j, k, hjk, hcard, exists_relation_deg_two hconf hinner ha hjk hcard⟩

lemma relationSupport_vertices {c : Fin 7 → ℝ} {i j k : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hci : c i ≠ 0) (hcj : c j ≠ 0) (hck : c k ≠ 0)
    (hzero : ∀ v, v ≠ i → v ≠ j → v ≠ k → c v = 0) :
    Finset.univ.filter (fun v : Fin 7 => c v ≠ 0) = {i, j, k} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hv
    by_contra h; push_neg at h
    exact hv (hzero v h.1 h.2.1 h.2.2)
  · rintro (rfl | rfl | rfl) <;> assumption

lemma relationStress_supp_triple {c : Fin 7 → ℝ} {i j k : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hci : c i ≠ 0) (hcj : c j ≠ 0) (hck : c k ≠ 0)
    (hzero : ∀ v, v ≠ i → v ≠ j → v ≠ k → c v = 0) :
    supp (relationStress c) = completeEdgeSet ({i, j, k} : Finset (Fin 7)) := by
  rw [relationStress_supp_eq_completeEdgeSet]
  rw [relationSupport_vertices hij hik hjk hci hcj hck hzero]


/-! ## Degree-two local structure -/

open SphereWork.M861.Finite (mkEdge)

lemma exists_other_of_mem_nbrs_card_two {a : EdgeSpace 7} {i j : Fin 7}
    (hdeg : deg a i = 2) (hj : j ∈ nbrs a i) :
    ∃ k : Fin 7, k ≠ j ∧ nbrs a i = {j, k} := by
  obtain ⟨u, v, huv, hcard⟩ := Finset.card_eq_two.mp hdeg
  rw [hcard] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact ⟨v, Ne.symm huv, hcard⟩
  · refine ⟨u, huv, ?_⟩
    rw [hcard, Finset.pair_comm]

lemma aSym_ne_zero_iff_mkEdge_mem_supp (a : EdgeSpace 7) {i j : Fin 7} (hij : i ≠ j) :
    aSym a i j ≠ 0 ↔ mkEdge i j hij ∈ supp a := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hmk : mkEdge i j hij = ⟨(i, j), hlt⟩ := by
      unfold mkEdge; rw [dif_pos hlt]
    rw [hmk, mem_supp, aSym_of_lt a hlt]
  · have hji : j < i := hgt
    have hmk : mkEdge i j hij = ⟨(j, i), hji⟩ := by
      unfold mkEdge
      have hn : ¬ i < j := not_lt.mpr (le_of_lt hji)
      rw [dif_neg hn]
    rw [hmk, mem_supp, aSym_comm, aSym_of_lt a hji]

lemma relation_span_pair {c : Fin 7 → ℝ} {i j k : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsum : ∑ v : Fin 7, c v • X v = 0)
    (hci : c i ≠ 0) (hcj : c j ≠ 0) (hck : c k ≠ 0)
    (hzero : ∀ v, v ≠ i → v ≠ j → v ≠ k → c v = 0) :
    X i ∈ Submodule.span ℝ ({X j, X k} : Set E) := by
  classical
  have hsubset : ∑ v ∈ ({i, j, k} : Finset (Fin 7)), c v • X v =
      ∑ v : Fin 7, c v • X v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v hv hnot
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
    push_neg at hnot
    simp [hzero v hnot.1 hnot.2.1 hnot.2.2]
  have htriple : c i • X i + c j • X j + c k • X k = 0 := by
    have h := hsubset.trans hsum
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
      Finset.sum_singleton] at h
    simpa [add_assoc] using h
  refine (Submodule.mem_span_pair).mpr ⟨-((c i)⁻¹) * c j, -((c i)⁻¹) * c k, ?_⟩
  have hxi : c i • X i = -(c j • X j + c k • X k) := by
    have h := htriple
    rw [add_assoc] at h
    exact eq_neg_of_add_eq_zero_left h
  have hxi' : c j • X j + c k • X k = -(c i • X i) := by
    rw [hxi, neg_neg]
  calc
    (-((c i)⁻¹) * c j) • X j + (-((c i)⁻¹) * c k) • X k
        = (-((c i)⁻¹)) • (c j • X j + c k • X k) := by
          rw [smul_add, smul_smul, smul_smul]
    _ = (-((c i)⁻¹)) • (-(c i • X i)) := by rw [hxi']
    _ = X i := by
          have hneg : -(c i • X i) = (-(c i)) • X i := by rw [neg_smul]
          rw [hneg, smul_smul]
          have hcoef : (-((c i)⁻¹)) * (-(c i)) = 1 := by
            field_simp [hci]
          rw [hcoef, one_smul]


lemma configuration_of_good {X : Points 7} (hG : Sphere.Proofs.M861.GoodConfig X) :
    Configuration X := ⟨hG.inj, hG.norm_one⟩

lemma innerLower_of_good {X : Points 7} (hG : Sphere.Proofs.M861.GoodConfig X) :
    InnerLower X := by
  intro t ht
  rcases ht with ⟨i, j, hij, rfl⟩
  exact hG.inner_gt i j (ne_of_lt hij)

lemma span_nbrs_of_deg_two {X : Points 7} {a : EdgeSpace 7}
    (hconf : Configuration X) (hinner : InnerLower X) (ha : NormalStress X a)
    {i j k : Fin 7} (hjk : j ≠ k) (hcard : nbrs a i = {j, k}) :
    X i ∈ Submodule.span ℝ ({X j, X k} : Set E) := by
  have hjmem : j ∈ nbrs a i := by rw [hcard]; simp
  have hkmem : k ∈ nbrs a i := by rw [hcard]; simp
  have hij : i ≠ j := (ne_self_of_mem_nbrs hjmem).symm
  have hik : i ≠ k := (ne_self_of_mem_nbrs hkmem).symm
  obtain ⟨c, hsum, hci, hcj, hck, hzero⟩ :=
    exists_relation_deg_two hconf hinner ha hjk hcard
  exact relation_span_pair hij hik hjk hsum hci hcj hck hzero

lemma span_other_of_relation {c : Fin 7 → ℝ} {i j k : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsum : ∑ v : Fin 7, c v • X v = 0)
    (hci : c i ≠ 0) (hcj : c j ≠ 0) (hck : c k ≠ 0)
    (hzero : ∀ v, v ≠ i → v ≠ j → v ≠ k → c v = 0) :
    X k ∈ Submodule.span ℝ ({X i, X j} : Set E) := by
  exact relation_span_pair (i := k) (j := i) (k := j)
    (Ne.symm hik) (Ne.symm hjk) hij hsum hck hci hcj
    (by intro v hvk hvi hvj; exact hzero v hvi hvj hvk)

lemma span_nbrs_other_of_deg_two {X : Points 7} {a : EdgeSpace 7}
    (hconf : Configuration X) (hinner : InnerLower X) (ha : NormalStress X a)
    {i j k : Fin 7} (hjk : j ≠ k) (hcard : nbrs a i = {j, k}) :
    X k ∈ Submodule.span ℝ ({X i, X j} : Set E) ∧
      X j ∈ Submodule.span ℝ ({X i, X k} : Set E) := by
  have hjmem : j ∈ nbrs a i := by rw [hcard]; simp
  have hkmem : k ∈ nbrs a i := by rw [hcard]; simp
  have hij : i ≠ j := (ne_self_of_mem_nbrs hjmem).symm
  have hik : i ≠ k := (ne_self_of_mem_nbrs hkmem).symm
  obtain ⟨c, hsum, hci, hcj, hck, hzero⟩ :=
    exists_relation_deg_two hconf hinner ha hjk hcard
  refine ⟨?_, ?_⟩
  · exact relation_span_pair (i := k) (j := i) (k := j)
      (Ne.symm hik) (Ne.symm hjk) hij hsum hck hci hcj
      (by intro v hvk hvi hvj; exact hzero v hvi hvj hvk)
  · exact relation_span_pair (i := j) (j := i) (k := k)
      (Ne.symm hij) hjk hik hsum hcj hci hck
      (by intro v hvj hvi hvk; exact hzero v hvi hvj hvk)

lemma completeEdgeSet_triple_subset_supp {a : EdgeSpace 7} {i j k : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij_ne : aSym a i j ≠ 0) (hik_ne : aSym a i k ≠ 0) (hjk_ne : aSym a j k ≠ 0) :
    completeEdgeSet ({i, j, k} : Finset (Fin 7)) ⊆ supp a := by
  intro e he
  rw [mem_supp]
  rcases e with ⟨⟨u, v⟩, huv⟩
  rw [mem_completeEdgeSet] at he
  obtain ⟨hu, hv⟩ := he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have huv_ne : u ≠ v := ne_of_lt huv
  have hsym : aSym a u v = a ⟨(u, v), huv⟩ := aSym_of_lt a huv
  rw [← hsym]
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv_ne
  · exact hij_ne
  · exact hik_ne
  · rw [aSym_comm]; exact hij_ne
  · exact absurd rfl huv_ne
  · exact hjk_ne
  · rw [aSym_comm]; exact hik_ne
  · rw [aSym_comm]; exact hjk_ne
  · exact absurd rfl huv_ne

/-- Two adjacent degree-two vertices in a minimal support force a triangle support. -/
lemma card_triple_eq_three (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ({i, j, k} : Finset (Fin 7)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
    Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]

lemma adjacent_deg_two_eq_triangle {X : Points 7} {a : EdgeSpace 7}
    (hmin : MinimalSupport X a) (hG : Sphere.Proofs.M861.GoodConfig X)
    {i j : Fin 7} (hij : i ≠ j) (hi : deg a i = 2) (hj : deg a j = 2)
    (hadj : aSym a i j ≠ 0) :
    ∃ k : Fin 7, k ≠ i ∧ k ≠ j ∧
      supp a = completeEdgeSet ({i, j, k} : Finset (Fin 7)) := by
  classical
  have hconf := configuration_of_good hG
  have hinner := innerLower_of_good hG
  have haN : NormalStress X a := hmin.1
  have hj_in : j ∈ nbrs a i := by
    rw [mem_nbrs]
    simpa [symCoeff_eq_aSym] using hadj
  obtain ⟨k, hkj, hnbrs_i⟩ := exists_other_of_mem_nbrs_card_two hi hj_in
  have hik : i ≠ k := by
    have hk_in : k ∈ nbrs a i := by rw [hnbrs_i]; simp
    exact (ne_self_of_mem_nbrs hk_in).symm
  have hjk : j ≠ k := Ne.symm hkj
  -- relation at i
  obtain ⟨c, hsum, hci, hcj, hck, hzero⟩ :=
    exists_relation_deg_two hconf hinner haN hjk hnbrs_i
  have hspan_ik : X k ∈ Submodule.span ℝ ({X i, X j} : Set E) :=
    relation_span_pair (i := k) (j := i) (k := j)
      (Ne.symm hik) (Ne.symm hjk) hij hsum hck hci hcj
      (by intro v hvk hvi hvj; exact hzero v hvi hvj hvk)
  -- relation at j
  have hi_in : i ∈ nbrs a j := by
    rw [mem_nbrs]
    simpa [symCoeff_eq_aSym, aSym_comm] using hadj
  obtain ⟨l, hli, hnbrs_j⟩ := exists_other_of_mem_nbrs_card_two hj hi_in
  have hjl : j ≠ l := by
    have hl_in : l ∈ nbrs a j := by rw [hnbrs_j]; simp
    exact (ne_self_of_mem_nbrs hl_in).symm
  have hji : j ≠ i := Ne.symm hij
  obtain ⟨c', hsum', hcj', hci', hcl', hzero'⟩ :=
    exists_relation_deg_two hconf hinner haN (Ne.symm hli) hnbrs_j
  have hspan_jl : X l ∈ Submodule.span ℝ ({X i, X j} : Set E) := by
    exact relation_span_pair (i := l) (j := i) (k := j)
      hli (Ne.symm hjl) hij hsum' hcl' hci' hcj'
      (by intro v hvl hvi hvj; exact hzero' v hvj hvi hvl)
  -- l = k
  have hkl : k = l := by
    by_contra hkl_ne
    have hil : i ≠ l := Ne.symm hli
    have hfour := Sphere.Proofs.M861.no_four_in_span_pair hG
      (i := i) (j := j) (k := k) (l := l) hij hik hil hjk hjl hkl_ne
      hspan_ik hspan_jl
    exact hfour
  subst hkl
  -- neighbors of j are {i,k}, so edge jk is in support
  have hk_in_j : k ∈ nbrs a j := by rw [hnbrs_j]; simp
  have hjk_ne : aSym a j k ≠ 0 := by
    simpa [symCoeff_eq_aSym] using mem_nbrs.mp hk_in_j
  have hik_ne : aSym a i k ≠ 0 := by
    simpa [symCoeff_eq_aSym] using mem_nbrs.mp (by rw [hnbrs_i]; simp)
  have hij_ne : aSym a i j ≠ 0 := hadj
  let ar := relationStress c
  have harN : NormalStress X ar := relationStress_normalStress X c hsum
  have har_supp : supp ar = completeEdgeSet ({i, j, k} : Finset (Fin 7)) :=
    relationStress_supp_triple hij hik hjk hci hcj hck hzero
  have har_ne : ar ≠ 0 := by
    intro h0
    have hcard : (supp ar).card = 3 := by
      rw [har_supp, completeEdgeSet_card, card_triple_eq_three i j k hij hik hjk]; norm_num
    rw [h0] at hcard
    simp [supp] at hcard
  have hsub : supp ar ⊆ supp a := by
    rw [har_supp]
    exact completeEdgeSet_triple_subset_supp hij hik hjk hij_ne hik_ne hjk_ne
  have heq : supp ar = supp a := by
    by_contra hne
    exact hmin.2.2 ar harN har_ne (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  refine ⟨k, Ne.symm hik, hkj, ?_⟩
  rw [← heq, har_supp]

/-- Two distinct degree-two vertices cannot have the same pair of neighbors. -/
lemma deg_two_nbrs_ne {X : Points 7} {a : EdgeSpace 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) (haN : NormalStress X a)
    {i j : Fin 7} (hij : i ≠ j) (hi : deg a i = 2) (hj : deg a j = 2) :
    nbrs a i ≠ nbrs a j := by
  intro heq
  have hconf := configuration_of_good hG
  have hinner := innerLower_of_good hG
  obtain ⟨k, l, hkl, hnbrs_i⟩ := Finset.card_eq_two.mp hi
  have hnbrs_j : nbrs a j = {k, l} := heq ▸ hnbrs_i
  have hk_i : k ∈ nbrs a i := by rw [hnbrs_i]; simp
  have hl_i : l ∈ nbrs a i := by rw [hnbrs_i]; simp
  have hk_j : k ∈ nbrs a j := by rw [hnbrs_j]; simp
  have hl_j : l ∈ nbrs a j := by rw [hnbrs_j]; simp
  have hki : k ≠ i := ne_self_of_mem_nbrs hk_i
  have hli : l ≠ i := ne_self_of_mem_nbrs hl_i
  have hkj : k ≠ j := ne_self_of_mem_nbrs hk_j
  have hlj : l ≠ j := ne_self_of_mem_nbrs hl_j
  have hspan_i : X i ∈ Submodule.span ℝ ({X k, X l} : Set E) :=
    span_nbrs_of_deg_two hconf hinner haN hkl hnbrs_i
  have hspan_j : X j ∈ Submodule.span ℝ ({X k, X l} : Set E) :=
    span_nbrs_of_deg_two hconf hinner haN hkl hnbrs_j
  exact Sphere.Proofs.M861.no_four_in_span_pair hG
    (i := k) (j := l) (k := i) (l := j)
    hkl hki hkj hli hlj hij hspan_i hspan_j


/-! ## Graph-theoretic classification of minimal supports -/

lemma supp_nonempty_of_ne_zero {a : EdgeSpace 7} (ha : a ≠ 0) : (supp a).Nonempty := by
  classical
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply ha
  funext e
  have hnot : e ∉ supp a := by rw [h]; simp
  simpa [mem_supp] using hnot

lemma incident_nonempty_of_ne_zero {a : EdgeSpace 7} (ha : a ≠ 0) : (incident a).Nonempty := by
  obtain ⟨e, he⟩ := supp_nonempty_of_ne_zero ha
  have hae : a e ≠ 0 := (mem_supp).mp he
  have hs : symCoeff a e.1.1 e.1.2 ≠ 0 := by
    rw [symCoeff_eq_chord a e.2]
    exact hae
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  have hmem : e.1.2 ∈ nbrs a e.1.1 := by
    rw [mem_nbrs]
    simpa [symCoeff_symm] using hs
  have hdeg : deg a e.1.1 ≠ 0 := by
    unfold deg
    exact Finset.card_ne_zero.mpr ⟨e.1.2, hmem⟩
  exact ⟨e.1.1, by simpa [incident] using hdeg⟩

lemma nbrs_subset_incident_erase (a : EdgeSpace 7) (i : Fin 7) :
    nbrs a i ⊆ (incident a).erase i := by
  intro j hj
  have hsym : symCoeff a i j ≠ 0 := mem_nbrs.mp hj
  have hji : j ≠ i := ne_self_of_mem_nbrs hj
  rw [Finset.mem_erase]
  refine ⟨hji, ?_⟩
  rw [mem_incident]
  intro hdeg0
  have hmem : i ∈ nbrs a j := by
    rw [mem_nbrs]
    simpa [symCoeff_symm] using hsym
  have hpos : 0 < deg a j := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

lemma deg_le_incident_card_sub_one {a : EdgeSpace 7} {i : Fin 7}
    (hi : i ∈ incident a) : deg a i + 1 ≤ (incident a).card := by
  have hsub := nbrs_subset_incident_erase a i
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hi] at hcard
  have hpos : 0 < (incident a).card := Finset.card_pos.mpr ⟨i, hi⟩
  change (nbrs a i).card + 1 ≤ (incident a).card
  omega

lemma sum_deg_incident_eq (a : EdgeSpace 7) :
    (∑ i ∈ incident a, deg a i) = 2 * (supp a).card := by
  have hall := sum_deg_eq_two_supp a
  rw [← hall]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i hi hnot
  have hzero : deg a i = 0 := by
    by_contra h
    exact hnot (by simpa [incident] using h)
  exact hzero

lemma minimalSupport_card_le_six_classification {X : Points 7} {a : EdgeSpace 7}
    (hmin : MinimalSupport X a) (hG : Sphere.Proofs.M861.GoodConfig X)
    (hm : (supp a).card ≤ 6) :
    (∃ i j k : Fin 7, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        supp a = completeEdgeSet ({i, j, k} : Finset (Fin 7))) ∨
    (∃ Q : Finset (Fin 7), Q.card = 4 ∧ supp a = completeEdgeSet Q) := by
  classical
  have hconf := configuration_of_good hG
  have hinner := innerLower_of_good hG
  have haN : NormalStress X a := hmin.1
  have ha0 : a ≠ 0 := hmin.2.1
  let V := incident a
  let D := V.filter (fun i => deg a i = 2)
  let H := V.filter (fun i => 3 ≤ deg a i)
  -- all incident vertices have degree at least 2
  have hdeg_ge_two : ∀ i ∈ V, 2 ≤ deg a i := by
    intro i hiV
    have hne : deg a i ≠ 0 := by simpa [V, incident] using hiV
    have hnot1 : deg a i ≠ 1 := by
      intro h1
      exact not_deg_one hconf hinner haN h1
    omega
  -- partition V = D ∪ H
  have hV_eq : V = D ∪ H := by
    ext i
    simp only [D, H, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hiV
      have hge := hdeg_ge_two i hiV
      by_cases h2 : deg a i = 2
      · exact Or.inl ⟨hiV, h2⟩
      · exact Or.inr ⟨hiV, by omega⟩
    · rintro (⟨hiV, _⟩ | ⟨hiV, _⟩) <;> exact hiV
  have hDH_disj : Disjoint D H := by
    rw [Finset.disjoint_left]
    intro i hiD hiH
    simp only [D, H, Finset.mem_filter] at hiD hiH
    omega
  have hsum_partition : (∑ i ∈ V, deg a i) =
      (∑ i ∈ D, deg a i) + (∑ i ∈ H, deg a i) := by
    rw [hV_eq, Finset.sum_union hDH_disj]
  have hsumD : (∑ i ∈ D, deg a i) = 2 * D.card := by
    calc
      (∑ i ∈ D, deg a i) = ∑ i ∈ D, 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (Finset.mem_filter.mp hi).2
      _ = 2 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumH_ge : 3 * H.card ≤ ∑ i ∈ H, deg a i := by
    calc
      3 * H.card = ∑ i ∈ H, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ H, deg a i := by
        apply Finset.sum_le_sum
        intro i hi
        exact (Finset.mem_filter.mp hi).2
  have hsumV : (∑ i ∈ V, deg a i) = 2 * (supp a).card := sum_deg_incident_eq a
  have hdeg_sum : 2 * D.card + 3 * H.card ≤ 2 * (supp a).card := by
    rw [← hsumD, ← hsumV, hsum_partition]
    exact Nat.add_le_add_left hsumH_ge _
  -- case 1: there is an adjacent pair of degree-two vertices
  by_cases hadjD : ∃ i ∈ D, ∃ j ∈ D, i ≠ j ∧ aSym a i j ≠ 0
  · obtain ⟨i, hiD, j, hjD, hij, hadj⟩ := hadjD
    have hi : deg a i = 2 := (Finset.mem_filter.mp hiD).2
    have hj : deg a j = 2 := (Finset.mem_filter.mp hjD).2
    obtain ⟨k, hki, hkj, hsupp⟩ :=
      adjacent_deg_two_eq_triangle hmin hG hij hi hj hadj
    exact Or.inl ⟨i, j, k, hij, Ne.symm hki, Ne.symm hkj, hsupp⟩
  · push Not at hadjD
    -- D is independent
    have hD_indep : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → aSym a i j = 0 :=
      hadjD
    -- each D vertex has two distinct neighbors in H
    have hD_nbrs_subset_H : ∀ i ∈ D, nbrs a i ⊆ H := by
      intro i hiD j hj
      have hsym : symCoeff a i j ≠ 0 := mem_nbrs.mp hj
      have hiV : i ∈ V := (Finset.mem_filter.mp hiD).1
      have hi_deg : deg a i = 2 := (Finset.mem_filter.mp hiD).2
      have hji : j ≠ i := ne_self_of_mem_nbrs hj
      have hjV : j ∈ V := by
        change j ∈ incident a
        rw [mem_incident]
        intro hdeg0
        have hmem : i ∈ nbrs a j := by
          rw [mem_nbrs]
          simpa [symCoeff_symm] using hsym
        have hpos : 0 < deg a j := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      have hj_deg_ne : deg a j ≠ 0 := by simpa [V, incident] using hjV
      have hj_ge : 2 ≤ deg a j := hdeg_ge_two j hjV
      have hj_ne_two : deg a j ≠ 2 := by
        intro h2
        have hjD : j ∈ D := by simp [D, hjV, h2]
        have hadj : aSym a i j = 0 := hD_indep i hiD j hjD (Ne.symm hji)
        have hsymA : aSym a i j ≠ 0 := by simpa [symCoeff_eq_aSym] using hsym
        exact hsymA hadj
      simp only [H, Finset.mem_filter, hjV, true_and]
      omega
    have hD_nbrs_card : ∀ i ∈ D, (nbrs a i).card = 2 := by
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    -- neighbor map injective on D
    have hD_inj : Set.InjOn (fun i => nbrs a i) (D : Set (Fin 7)) := by
      intro i hi j hj hEq
      by_contra hij
      exact deg_two_nbrs_ne hG haN hij (hD_nbrs_card i hi) (hD_nbrs_card j hj) hEq
    -- bound |D| ≤ choose |H| 2
    have hH_choose : H.card.choose 2 = (H.powersetCard 2).card :=
      (Finset.card_powersetCard 2 H).symm
    have hD_image_sub : D.image (fun i => nbrs a i) ⊆ H.powersetCard 2 := by
      intro S hS
      rw [Finset.mem_image] at hS
      obtain ⟨i, hiD, rfl⟩ := hS
      rw [Finset.mem_powersetCard]
      exact ⟨hD_nbrs_subset_H i hiD, hD_nbrs_card i hiD⟩
    have hD_card_le : D.card ≤ H.card.choose 2 := by
      calc
        D.card = (D.image (fun i => nbrs a i)).card :=
          (Finset.card_image_of_injOn hD_inj).symm
        _ ≤ (H.powersetCard 2).card := Finset.card_le_card hD_image_sub
        _ = H.card.choose 2 := (Finset.card_powersetCard 2 H)
    -- upper bound on degrees in H
    have hH_deg_le : ∀ i ∈ H, deg a i + 1 ≤ V.card := by
      intro i hiH
      have hiV : i ∈ V := (Finset.mem_filter.mp hiH).1
      exact deg_le_incident_card_sub_one hiV
    -- V = D ∪ H gives |V| = d + h
    have hV_card : V.card = D.card + H.card := by
      rw [hV_eq, Finset.card_union_of_disjoint hDH_disj]
    -- exclude H = 0
    have hH_ne_zero : H.card ≠ 0 := by
      intro hH0
      have hD_eq_V : D = V := by
        ext i
        constructor
        · intro hiD
          rw [hV_eq]
          exact Finset.mem_union_left H hiD
        · intro hiV
          rw [hV_eq] at hiV
          rcases Finset.mem_union.mp hiV with hiD | hiH
          · exact hiD
          · have hHempty : H = ∅ := Finset.card_eq_zero.mp hH0
            rw [hHempty] at hiH
            simp at hiH
      obtain ⟨i, hiV⟩ := incident_nonempty_of_ne_zero ha0
      have hiD : i ∈ D := by rw [hD_eq_V]; exact hiV
      have hdeg2 : deg a i = 2 := (Finset.mem_filter.mp hiD).2
      have hpos_deg : 0 < (nbrs a i).card := by
        have : 0 < deg a i := by omega
        simpa [deg] using this
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos_deg
      have hji : j ≠ i := ne_self_of_mem_nbrs hj
      have hjD : j ∈ D := by
        rw [hD_eq_V]
        exact (Finset.mem_erase.mp (nbrs_subset_incident_erase a i hj)).2
      have hsym : aSym a i j ≠ 0 := by
        have := mem_nbrs.mp hj
        simpa [symCoeff_eq_aSym] using this
      exact hsym (hD_indep i hiD j hjD (Ne.symm hji))
    have hH_pos : 1 ≤ H.card := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hH_ne_zero)
    -- degree sums
    have hV_bound : V.card ≤ (supp a).card := by
      have h2 : 2 * V.card ≤ ∑ i ∈ V, deg a i := by
        calc
          2 * V.card = ∑ _i ∈ V, (2 : ℕ) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ V, deg a i := by
            apply Finset.sum_le_sum
            intro i hi
            exact hdeg_ge_two i hi
      rw [hsumV] at h2
      omega
    -- derive h ≤ 4
    have hH_le_four : H.card ≤ 4 := by omega
    -- case split H.card
    have hcases : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 := by
      omega
    rcases hcases with h0 | h1 | h2 | h3 | h4
    · exact (hH_ne_zero h0).elim
    · -- H.card = 1
      rw [h1] at hD_card_le hsumH_ge hdeg_sum hV_card
      by_cases hD0 : D.card = 0
      · have hV1 : V.card = 1 := by omega
        have hv1 : (incident a).card = 1 := by simpa [V] using hV1
        obtain ⟨i, hiV⟩ := incident_nonempty_of_ne_zero ha0
        have hge := hdeg_ge_two i hiV
        have hle := deg_le_incident_card_sub_one hiV
        omega
      · have hDpos : 0 < D.card := Nat.pos_of_ne_zero hD0
        obtain ⟨i, hiD⟩ := Finset.card_pos.mp hDpos
        have hsub := hD_nbrs_subset_H i hiD
        have hcard2 : (nbrs a i).card = 2 := hD_nbrs_card i hiD
        have hle := Finset.card_le_card hsub
        omega
    · -- H.card = 2
      rw [h2] at hD_card_le hsumH_ge hdeg_sum hV_card
      have hd_le : D.card ≤ 1 := by
        have hch : Nat.choose 2 2 = 1 := by decide
        omega
      by_cases hD0 : D.card = 0
      · have hV2 : V.card = 2 := by omega
        have hv2 : (incident a).card = 2 := by simpa [V] using hV2
        obtain ⟨i, hiV⟩ := incident_nonempty_of_ne_zero ha0
        have hge := hdeg_ge_two i hiV
        have hle := deg_le_incident_card_sub_one hiV
        omega
      · have hD1 : D.card = 1 := by omega
        have hV3 : V.card = 3 := by omega
        have hv3 : (incident a).card = 3 := by simpa [V] using hV3
        have hHsum_le : ∑ i ∈ H, deg a i ≤ 2 * H.card := by
          calc
            ∑ i ∈ H, deg a i ≤ ∑ i ∈ H, (2 : ℕ) := by
              apply Finset.sum_le_sum
              intro i hi
              have hiV := (Finset.mem_filter.mp hi).1
              have hle := deg_le_incident_card_sub_one hiV
              omega
            _ = 2 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hsumD_eq : ∑ i ∈ D, deg a i = 2 := by
          rw [hsumD, hD1]
        have hdeg_sum_eq : 2 * (supp a).card =
            (∑ i ∈ D, deg a i) + (∑ i ∈ H, deg a i) := by
          rw [← hsumV, hsum_partition]
        have hge := hsumH_ge
        omega
    · -- H.card = 3
      rw [h3] at hD_card_le hsumH_ge hdeg_sum hV_card
      have hd_le : D.card ≤ 1 := by
        have hch : Nat.choose 3 2 = 3 := by decide
        omega
      by_cases hD0 : D.card = 0
      · have hV3 : V.card = 3 := by omega
        have hv3 : (incident a).card = 3 := by simpa [V] using hV3
        obtain ⟨i, hiV⟩ := incident_nonempty_of_ne_zero ha0
        have hDempty : D = ∅ := Finset.card_eq_zero.mp hD0
        have hiH : i ∈ H := by
          have hi : i ∈ D ∪ H := by rw [← hV_eq]; exact hiV
          rw [hDempty] at hi
          simpa using hi
        have hge3 : 3 ≤ deg a i := (Finset.mem_filter.mp hiH).2
        have hle := deg_le_incident_card_sub_one hiV
        omega
      · have hD1 : D.card = 1 := by omega
        have hV4 : V.card = 4 := by omega
        have hv4 : (incident a).card = 4 := by simpa [V] using hV4
        have hHsum_le : ∑ i ∈ H, deg a i ≤ 3 * H.card := by
          calc
            ∑ i ∈ H, deg a i ≤ ∑ i ∈ H, (3 : ℕ) := by
              apply Finset.sum_le_sum
              intro i hi
              have hiV := (Finset.mem_filter.mp hi).1
              have hle := deg_le_incident_card_sub_one hiV
              omega
            _ = 3 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hsumD_eq : ∑ i ∈ D, deg a i = 2 := by
          rw [hsumD, hD1]
        have hdeg_sum_eq : 2 * (supp a).card =
            (∑ i ∈ D, deg a i) + (∑ i ∈ H, deg a i) := by
          rw [← hsumV, hsum_partition]
        omega
    · -- H.card = 4
      rw [h4] at hD_card_le hsumH_ge hdeg_sum hV_card
      have hd0 : D.card = 0 := by omega
      have hV4 : V.card = 4 := by omega
      have hv4 : (incident a).card = 4 := by simpa [V] using hV4
      have hHsum_le : ∑ i ∈ H, deg a i ≤ 3 * H.card := by
        calc
          ∑ i ∈ H, deg a i ≤ ∑ i ∈ H, (3 : ℕ) := by
            apply Finset.sum_le_sum
            intro i hi
            have hiV := (Finset.mem_filter.mp hi).1
            have hle := deg_le_incident_card_sub_one hiV
            omega
          _ = 3 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hH_ge : ∀ i ∈ H, 3 ≤ deg a i := by
        intro i hi; exact (Finset.mem_filter.mp hi).2
      have hsumH_eq : ∑ i ∈ H, deg a i = 3 * H.card := by
        apply le_antisymm hHsum_le
        calc
          3 * H.card = ∑ _i ∈ H, (3 : ℕ) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ H, deg a i := by
            apply Finset.sum_le_sum
            intro i hi
            exact hH_ge i hi
      have hH_deg3 : ∀ i ∈ H, deg a i = 3 := by
        have hle_all : ∀ i ∈ H, deg a i ≤ 3 := by
          intro i hi
          have hiV := (Finset.mem_filter.mp hi).1
          have hle := deg_le_incident_card_sub_one hiV
          omega
        have hsum_eq : ∑ i ∈ H, deg a i = ∑ _i ∈ H, (3 : ℕ) := by
          simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hsumH_eq
        exact (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq
      have hVH : V = H := by
        have hDempty : D = ∅ := Finset.card_eq_zero.mp hd0
        rw [hV_eq, hDempty]
        simp
      have hnbrs_eq : ∀ i ∈ V, nbrs a i = V.erase i := by
        intro i hiV
        have hsub : nbrs a i ⊆ V.erase i := by
          simpa [V] using nbrs_subset_incident_erase a i
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_erase_of_mem hiV]
        have hiH : i ∈ H := by rw [← hVH]; exact hiV
        have hdeg_i : deg a i = 3 := hH_deg3 i hiH
        have hcard_i : (nbrs a i).card = 3 := by simpa [deg] using hdeg_i
        omega
      refine Or.inr ⟨V, by omega, ?_⟩
      ext e
      rw [mem_supp, mem_completeEdgeSet]
      constructor
      · intro hae
        have hs : symCoeff a e.1.1 e.1.2 ≠ 0 := by
          rw [symCoeff_eq_chord a e.2]; exact hae
        have hmem2 : e.1.2 ∈ nbrs a e.1.1 := mem_nbrs.mpr hs
        have hmem1 : e.1.1 ∈ nbrs a e.1.2 := by
          rw [mem_nbrs]; simpa [symCoeff_symm] using hs
        constructor
        · have h := (Finset.mem_erase.mp (nbrs_subset_incident_erase a e.1.2 hmem1)).2
          simpa [V] using h
        · have h := (Finset.mem_erase.mp (nbrs_subset_incident_erase a e.1.1 hmem2)).2
          simpa [V] using h
      · rintro ⟨h1, h2⟩
        have h1V : e.1.1 ∈ V := h1
        have heq := hnbrs_eq e.1.1 h1V
        have hmem : e.1.2 ∈ nbrs a e.1.1 := by
          rw [heq]
          exact Finset.mem_erase.mpr ⟨(ne_of_lt e.2).symm, h2⟩
        have hs : symCoeff a e.1.1 e.1.2 ≠ 0 := mem_nbrs.mp hmem
        rw [symCoeff_eq_chord a e.2] at hs
        exact hs


lemma mkEdge_incident_left' (i j : Fin 7) (hij : i ≠ j) :
    (mkEdge i j hij).1.1 = i ∨ (mkEdge i j hij).1.2 = i := by
  unfold mkEdge
  by_cases hlt : i < j <;> simp [hlt]

lemma mkEdge_incident_right' (i j : Fin 7) (hij : i ≠ j) :
    (mkEdge i j hij).1.1 = j ∨ (mkEdge i j hij).1.2 = j := by
  unfold mkEdge
  by_cases hlt : i < j <;> simp [hlt]

lemma symCoeff_eq_zero_of_supp_subset_completeEdgeSet {b : EdgeSpace 7}
    {S : Finset (Fin 7)} (hsub : supp b ⊆ completeEdgeSet S)
    {i j : Fin 7} (hij_not : i ∉ S ∨ j ∉ S) :
    symCoeff b i j = 0 := by
  by_contra hne
  have hneA : aSym b i j ≠ 0 := by simpa [aSym_eq_symCoeff] using hne
  have hij : i ≠ j := by
    intro h
    subst h
    exact hneA (aSym_self b i)
  have hmem : mkEdge i j hij ∈ supp b := by
    rw [← aSym_ne_zero_iff_mkEdge_mem_supp b hij]
    exact hneA
  have hmemC := hsub hmem
  rw [mem_completeEdgeSet] at hmemC
  rcases hij_not with hi | hj
  · rcases mkEdge_incident_left' i j hij with h1 | h1
    · exact hi (by simpa [h1] using hmemC.1)
    · exact hi (by simpa [h1] using hmemC.2)
  · rcases mkEdge_incident_right' i j hij with h1 | h1
    · exact hj (by simpa [h1] using hmemC.1)
    · exact hj (by simpa [h1] using hmemC.2)

lemma rowVec_restrict_completeEdgeSet {X : Points 7} {b : EdgeSpace 7}
    {S : Finset (Fin 7)} (hsub : supp b ⊆ completeEdgeSet S)
    {p : Fin 7} (hp : p ∈ S) :
    rowVec X b p = ∑ l ∈ S, symCoeff b p l • X l := by
  unfold rowVec
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro l _ hl
  have hnot : l ∉ S := hl
  have hz : symCoeff b p l = 0 :=
    symCoeff_eq_zero_of_supp_subset_completeEdgeSet hsub (Or.inr hnot)
  simp [hz]

lemma stress_eq_zero_of_supp_subset_independent_triple {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {b : EdgeSpace 7}
    (hbN : NormalStress X b) {i j k : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hli : LinearIndependent ℝ ![X i, X j, X k])
    (hsub : supp b ⊆ completeEdgeSet ({i, j, k} : Finset (Fin 7))) :
    b = 0 := by
  classical
  have hunit : ∀ v, ‖X v‖ = 1 := hG.norm_one
  have hpar := (normalStress_iff_rowParallel X b hunit).mp hbN
  have hzero_coeff : ∀ p q : Fin 7, p ∈ ({i, j, k} : Finset (Fin 7)) →
      q ∈ ({i, j, k} : Finset (Fin 7)) → symCoeff b p q = 0 := by
    intro p q hp hq
    -- reduce p cases; use row parallelism at p
    have hrow := hpar p
    obtain ⟨lam, hlam⟩ := hrow
    have hrestr := rowVec_restrict_completeEdgeSet (X := X) (b := b) hsub hp
    -- handle p = i, j, k by cases on hp; then q by cases on hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with hpi | hpj | hpk
    · subst p
      -- p = i
      have hrow_eq : rowVec X b i = symCoeff b i j • X j + symCoeff b i k • X k := by
        rw [hrestr]
        rw [show ({i, j, k} : Finset (Fin 7)) = insert i (insert j {k}) by rfl]
        rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
          Finset.sum_singleton]
        simp [symCoeff_self, add_assoc]
      rw [hrow_eq] at hlam
      have hrel : (-lam) • X i + symCoeff b i j • X j + symCoeff b i k • X k = 0 := by
        rw [neg_smul]
        calc
          -(lam • X i) + symCoeff b i j • X j + symCoeff b i k • X k
              = -(lam • X i) + (symCoeff b i j • X j + symCoeff b i k • X k) := by abel
          _ = -(lam • X i) + lam • X i := by rw [hlam]
          _ = 0 := neg_add_cancel _
      let cf : Fin 3 → ℝ := ![-lam, symCoeff b i j, symCoeff b i k]
      have hcf : cf 0 • X i + cf 1 • X j + cf 2 • X k = 0 := by
        simpa [cf] using hrel
      have hz := (Sphere.Proofs.M861.tripleVec_linearIndependent_iff hG hij hik hjk).mp hli cf hcf
      rcases hq with hqi | hqj | hqk
      · rw [hqi]; exact symCoeff_self b i
      · simpa [hqj, cf] using hz 1
      · simpa [hqk, cf] using hz 2
    · subst p
      -- p = j
      have hrow_eq : rowVec X b j = symCoeff b j i • X i + symCoeff b j k • X k := by
        rw [hrestr]
        rw [show ({i, j, k} : Finset (Fin 7)) = insert i (insert j {k}) by rfl]
        rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
          Finset.sum_singleton]
        simp [symCoeff_self, add_assoc, add_comm]
      rw [hrow_eq] at hlam
      have hrel : symCoeff b j i • X i + (-lam) • X j + symCoeff b j k • X k = 0 := by
        rw [neg_smul]
        calc
          symCoeff b j i • X i + -(lam • X j) + symCoeff b j k • X k
              = (symCoeff b j i • X i + symCoeff b j k • X k) + -(lam • X j) := by abel
          _ = lam • X j + -(lam • X j) := by rw [hlam]
          _ = 0 := add_neg_cancel _
      let cf : Fin 3 → ℝ := ![symCoeff b j i, -lam, symCoeff b j k]
      have hcf : cf 0 • X i + cf 1 • X j + cf 2 • X k = 0 := by simpa [cf] using hrel
      have hz := (Sphere.Proofs.M861.tripleVec_linearIndependent_iff hG hij hik hjk).mp hli cf hcf
      rcases hq with hqi | hqj | hqk
      · simpa [hqi, cf] using hz 0
      · rw [hqj]; exact symCoeff_self b j
      · simpa [hqk, cf] using hz 2
    · subst p
      -- p = k
      have hrow_eq : rowVec X b k = symCoeff b k i • X i + symCoeff b k j • X j := by
        rw [hrestr]
        rw [show ({i, j, k} : Finset (Fin 7)) = insert i (insert j {k}) by rfl]
        rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
          Finset.sum_singleton]
        simp [symCoeff_self, add_assoc, add_comm]
      rw [hrow_eq] at hlam
      have hrel : symCoeff b k i • X i + symCoeff b k j • X j + (-lam) • X k = 0 := by
        rw [neg_smul]
        calc
          symCoeff b k i • X i + symCoeff b k j • X j + -(lam • X k)
              = (symCoeff b k i • X i + symCoeff b k j • X j) + -(lam • X k) := by rfl
          _ = lam • X k + -(lam • X k) := by rw [hlam]
          _ = 0 := add_neg_cancel _
      let cf : Fin 3 → ℝ := ![symCoeff b k i, symCoeff b k j, -lam]
      have hcf : cf 0 • X i + cf 1 • X j + cf 2 • X k = 0 := by simpa [cf] using hrel
      have hz := (Sphere.Proofs.M861.tripleVec_linearIndependent_iff hG hij hik hjk).mp hli cf hcf
      rcases hq with hqi | hqj | hqk
      · simpa [hqi, cf] using hz 0
      · simpa [hqj, cf] using hz 1
      · rw [hqk]; exact symCoeff_self b k
  funext e
  by_contra he
  have he_supp : e ∈ supp b := mem_supp.mpr he
  have heC := hsub he_supp
  rw [mem_completeEdgeSet] at heC
  have hz := hzero_coeff e.1.1 e.1.2 heC.1 heC.2
  rw [symCoeff_eq_chord b e.2] at hz
  exact he hz


lemma exists_minimalSupport_sub {X : Points 7} {b : EdgeSpace 7}
    (hN : NormalStress X b) (h0 : b ≠ 0) :
    ∃ a : EdgeSpace 7, MinimalSupport X a ∧ supp a ⊆ supp b := by
  classical
  let P : ℕ → Prop := fun n =>
    ∀ b : EdgeSpace 7, (supp b).card ≤ n → NormalStress X b → b ≠ 0 →
      ∃ a : EdgeSpace 7, MinimalSupport X a ∧ supp a ⊆ supp b
  have hP : ∀ n, P n := by
    intro n
    induction n with
    | zero =>
      intro b hcard hbN hb0
      have hpos : 0 < (supp b).card := Finset.card_pos.mpr (supp_nonempty_of_ne_zero hb0)
      omega
    | succ n ih =>
      intro b hcard hbN hb0
      by_cases hmin : MinimalSupport X b
      · exact ⟨b, hmin, Finset.Subset.refl _⟩
      · have hex : ∃ c : EdgeSpace 7,
            NormalStress X c ∧ c ≠ 0 ∧ supp c ⊂ supp b := by
          by_contra h
          apply hmin
          refine ⟨hbN, hb0, ?_⟩
          intro c hc hc0 hsub
          exact h ⟨c, hc, hc0, hsub⟩
        obtain ⟨c, hcN, hc0, hsub⟩ := hex
        have hcard_lt : (supp c).card < (supp b).card := Finset.card_lt_card hsub
        have hc_le : (supp c).card ≤ n := by omega
        obtain ⟨a, ha_min, ha_sub⟩ := ih c hc_le hcN hc0
        exact ⟨a, ha_min, ha_sub.trans (le_of_lt hsub)⟩
  exact hP (supp b).card b le_rfl hN h0

lemma dependent_triple_minimalSupport {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {i j k : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdep : ¬ LinearIndependent ℝ ![X i, X j, X k]) :
    ∃ a : EdgeSpace 7, MinimalSupport X a ∧
      supp a = completeEdgeSet ({i, j, k} : Finset (Fin 7)) := by
  classical
  obtain ⟨g, hg_ne, hg_rel⟩ := Sphere.Proofs.M861.dep_triple_coeffs hG hij hik hjk hdep
  let c : Fin 7 → ℝ := fun v =>
    if v = i then g 0 else if v = j then g 1 else if v = k then g 2 else 0
  have hci : c i = g 0 := by simp [c]
  have hcj : c j = g 1 := by simp [c, Ne.symm hij]
  have hck : c k = g 2 := by simp [c, Ne.symm hik, Ne.symm hjk]
  have hzero : ∀ v, v ≠ i → v ≠ j → v ≠ k → c v = 0 := by
    intro v hvi hvj hvk; simp [c, hvi, hvj, hvk]
  have hsum : ∑ v : Fin 7, c v • X v = 0 := by
    have hsub : ∑ v ∈ ({i, j, k} : Finset (Fin 7)), c v • X v =
        ∑ v : Fin 7, c v • X v := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      push Not at hv
      simp [hzero v hv.1 hv.2.1 hv.2.2]
    rw [← hsub]
    rw [show ({i, j, k} : Finset (Fin 7)) = insert i (insert j {k}) by rfl]
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
      Finset.sum_singleton, hci, hcj, hck]
    simpa [add_assoc] using hg_rel
  let a := relationStress c
  have haN : NormalStress X a := relationStress_normalStress X c hsum
  have hasupp : supp a = completeEdgeSet ({i, j, k} : Finset (Fin 7)) :=
    relationStress_supp_triple hij hik hjk (by simpa [hci] using hg_ne 0)
      (by simpa [hcj] using hg_ne 1) (by simpa [hck] using hg_ne 2) hzero
  have ha_ne : a ≠ 0 := by
    intro h0
    have hcard : (supp a).card = 3 := by
      rw [hasupp, completeEdgeSet_card, card_triple_eq_three i j k hij hik hjk]
      norm_num
    rw [h0] at hcard
    simp [supp] at hcard
  refine ⟨a, ⟨haN, ha_ne, ?_⟩, hasupp⟩
  intro b hbN hb0 hsub
  obtain ⟨a', ha'min, ha'sub⟩ := exists_minimalSupport_sub hbN hb0
  have hcard_b : (supp b).card ≤ 2 := by
    have hlt := Finset.card_lt_card hsub
    rw [hasupp, completeEdgeSet_card, card_triple_eq_three i j k hij hik hjk] at hlt
    norm_num at hlt
    omega
  have hcard_a' : (supp a').card ≤ 6 := by
    have := Finset.card_le_card ha'sub
    omega
  rcases minimalSupport_card_le_six_classification ha'min hG hcard_a' with
    ⟨u, v, w, huv, huw, hvw, hsup⟩ | ⟨Q, hQ4, hsup⟩
  · have hcard3 : (supp a').card = 3 := by
      rw [hsup, completeEdgeSet_card, card_triple_eq_three u v w huv huw hvw]
      norm_num
    have := Finset.card_le_card ha'sub
    omega
  · have hcard6 : (supp a').card = 6 := by
      rw [hsup, completeEdgeSet_card, hQ4, choose_four_two]
    have := Finset.card_le_card ha'sub
    omega

lemma coeffs_zero_of_triple_relation {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {u v w : Fin 7}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hli : LinearIndependent ℝ ![X u, X v, X w]) {g1 g2 g3 : ℝ}
    (h : g1 • X u + g2 • X v + g3 • X w = 0) :
    g1 = 0 ∧ g2 = 0 ∧ g3 = 0 := by
  let cf : Fin 3 → ℝ := ![g1, g2, g3]
  have hcf : cf 0 • X u + cf 1 • X v + cf 2 • X w = 0 := by
    simpa [cf] using h
  have hz := (Sphere.Proofs.M861.tripleVec_linearIndependent_iff hG huv huw hvw).mp hli cf hcf
  exact ⟨by simpa [cf] using hz 0, by simpa [cf] using hz 1, by simpa [cf] using hz 2⟩

lemma card_quad_eq_four (a b c d : Fin 7)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset (Fin 7)).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]

lemma mkEdge_first_eq (x y : Fin 7) (hxy : x ≠ y) :
    (mkEdge x y hxy).1.1 = x ∨ (mkEdge x y hxy).1.1 = y := by
  unfold mkEdge
  by_cases hlt : x < y <;> simp [hlt]

lemma mkEdge_second_eq (x y : Fin 7) (hxy : x ≠ y) :
    (mkEdge x y hxy).1.2 = x ∨ (mkEdge x y hxy).1.2 = y := by
  unfold mkEdge
  by_cases hlt : x < y <;> simp [hlt]

lemma completeEdgeSet_subset_of_card_ge_two {S T : Finset (Fin 7)}
    (hS : 2 ≤ S.card) (h : completeEdgeSet S ⊆ completeEdgeSet T) : S ⊆ T := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) x
  have hxy : x ≠ y := Ne.symm hyx
  let e : ChordIndex 7 := mkEdge x y hxy
  have heS : e ∈ completeEdgeSet S := by
    rw [mem_completeEdgeSet]
    constructor
    · rcases mkEdge_first_eq x y hxy with h1 | h1
      · simpa [e, h1] using hx
      · simpa [e, h1] using hy
    · rcases mkEdge_second_eq x y hxy with h2 | h2
      · simpa [e, h2] using hx
      · simpa [e, h2] using hy
  have heT := h heS
  rw [mem_completeEdgeSet] at heT
  rcases mkEdge_first_eq x y hxy with h1 | h1
  · have hx1 : e.1.1 = x := h1
    simpa [hx1] using heT.1
  · have hx2 : e.1.2 = x := by
      rcases mkEdge_second_eq x y hxy with h2 | h2
      · exact h2
      · exfalso
        have hEq : e.1.1 = e.1.2 := h1.trans h2.symm
        exact (ne_of_lt e.2) hEq
    simpa [hx2] using heT.2

lemma k4_minimalSupport {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) (Q : Finset (Fin 7)) (hQ4 : Q.card = 4)
    (hvalid : ∀ i j k : Fin 7, i ∈ Q → j ∈ Q → k ∈ Q →
      i ≠ j → i ≠ k → j ≠ k → LinearIndependent ℝ ![X i, X j, X k]) :
    ∃ a : EdgeSpace 7, MinimalSupport X a ∧ supp a = completeEdgeSet Q := by
  classical
  obtain ⟨a0, b0, c0, d0, hab, hac, had, hbc, hbd, hcd, hQeq⟩ :=
    Finset.card_eq_four.mp hQ4
  subst Q
  let q : Fin 4 → Fin 7 := ![a0, b0, c0, d0]
  have hq_inj : Function.Injective q := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp [q] at huv ⊢ <;>
      first | rfl | exact absurd huv (by assumption) | exact absurd huv.symm (by assumption)
  have hq_mem : ∀ i : Fin 4, q i ∈ ({a0, b0, c0, d0} : Finset (Fin 7)) := by
    intro i; fin_cases i <;> simp [q]
  have hnotLI : ¬ LinearIndependent ℝ (fun i : Fin 4 => X (q i)) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    have hfin : Module.finrank ℝ E = 3 := by
      simpa [Sphere.E] using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    rw [hfin] at hle
    norm_num at hle
  obtain ⟨g, hgsum, t0, ht0⟩ := Fintype.not_linearIndependent_iff.mp hnotLI
  have hg_ne : ∀ i : Fin 4, g i ≠ 0 := by
    intro i
    fin_cases i
    · intro hg0
      have hg0' : g 0 = 0 := by simpa using hg0
      have hrel : g 1 • X b0 + g 2 • X c0 + g 3 • X d0 = 0 := by
        have h := hgsum
        rw [Fin.sum_univ_four] at h
        rw [hg0'] at h
        simpa [q, zero_smul, zero_add, add_assoc] using h
      have hli := hvalid b0 c0 d0 (by simp) (by simp) (by simp) hbc hbd hcd
      obtain ⟨h1, h2, h3⟩ := coeffs_zero_of_triple_relation hG hbc hbd hcd hli hrel
      apply ht0
      fin_cases t0 <;> simp_all
    · intro hg0
      have hg0' : g 1 = 0 := by simpa using hg0
      have hrel : g 0 • X a0 + g 2 • X c0 + g 3 • X d0 = 0 := by
        have h := hgsum
        rw [Fin.sum_univ_four] at h
        rw [hg0'] at h
        simpa [q, zero_smul, zero_add, add_zero, add_assoc] using h
      have hli := hvalid a0 c0 d0 (by simp) (by simp) (by simp) hac had hcd
      obtain ⟨h1, h2, h3⟩ := coeffs_zero_of_triple_relation hG hac had hcd hli hrel
      apply ht0
      fin_cases t0 <;> simp_all
    · intro hg0
      have hg0' : g 2 = 0 := by simpa using hg0
      have hrel : g 0 • X a0 + g 1 • X b0 + g 3 • X d0 = 0 := by
        have h := hgsum
        rw [Fin.sum_univ_four] at h
        rw [hg0'] at h
        simpa [q, zero_smul, zero_add, add_zero, add_assoc] using h
      have hli := hvalid a0 b0 d0 (by simp) (by simp) (by simp) hab had hbd
      obtain ⟨h1, h2, h3⟩ := coeffs_zero_of_triple_relation hG hab had hbd hli hrel
      apply ht0
      fin_cases t0 <;> simp_all
    · intro hg0
      have hg0' : g 3 = 0 := by simpa using hg0
      have hrel : g 0 • X a0 + g 1 • X b0 + g 2 • X c0 = 0 := by
        have h := hgsum
        rw [Fin.sum_univ_four] at h
        rw [hg0'] at h
        simpa [q, zero_smul, zero_add, add_zero, add_assoc] using h
      have hli := hvalid a0 b0 c0 (by simp) (by simp) (by simp) hab hac hbc
      obtain ⟨h1, h2, h3⟩ := coeffs_zero_of_triple_relation hG hab hac hbc hli hrel
      apply ht0
      fin_cases t0 <;> simp_all
  let c : Fin 7 → ℝ := fun v =>
    if v = a0 then g 0 else if v = b0 then g 1 else if v = c0 then g 2 else if v = d0 then g 3 else 0
  have hc_a0 : c a0 = g 0 := by simp [c]
  have hc_b0 : c b0 = g 1 := by simp [c, Ne.symm hab]
  have hc_c0 : c c0 = g 2 := by simp [c, Ne.symm hac, Ne.symm hbc]
  have hc_d0 : c d0 = g 3 := by simp [c, Ne.symm had, Ne.symm hbd, Ne.symm hcd]
  have hc_support : Finset.univ.filter (fun v : Fin 7 => c v ≠ 0) = {a0, b0, c0, d0} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hv
      by_contra hnot
      push Not at hnot
      simp [c, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2] at hv
    · rintro (rfl | rfl | rfl | rfl)
      · simpa [hc_a0] using hg_ne 0
      · simpa [hc_b0] using hg_ne 1
      · simpa [hc_c0] using hg_ne 2
      · simpa [hc_d0] using hg_ne 3
  have hrel7 : ∑ v : Fin 7, c v • X v = 0 := by
    have hsub : ∑ v ∈ ({a0, b0, c0, d0} : Finset (Fin 7)), c v • X v =
        ∑ v : Fin 7, c v • X v := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      push Not at hv
      simp [c, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
    rw [← hsub]
    rw [show ({a0, b0, c0, d0} : Finset (Fin 7)) =
      insert a0 (insert b0 (insert c0 {d0})) by rfl]
    rw [Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]), Finset.sum_singleton,
      hc_a0, hc_b0, hc_c0, hc_d0]
    have h := hgsum
    rw [Fin.sum_univ_four] at h
    simpa [q, add_assoc] using h
  let ar := relationStress c
  have harN : NormalStress X ar := relationStress_normalStress X c hrel7
  have harsupp : supp ar = completeEdgeSet ({a0, b0, c0, d0} : Finset (Fin 7)) := by
    rw [relationStress_supp_eq_completeEdgeSet, hc_support]
  have har_ne : ar ≠ 0 := by
    intro h0
    have hcard : (supp ar).card = 6 := by
      rw [harsupp, completeEdgeSet_card, card_quad_eq_four a0 b0 c0 d0 hab hac had hbc hbd hcd]
      exact choose_four_two
    rw [h0] at hcard
    simp [supp] at hcard
  refine ⟨ar, ⟨harN, har_ne, ?_⟩, harsupp⟩
  intro b hbN hb0 hsub
  obtain ⟨ap, hapmin, hapsub⟩ := exists_minimalSupport_sub hbN hb0
  have hsubQ : supp ap ⊆ completeEdgeSet ({a0, b0, c0, d0} : Finset (Fin 7)) := by
    rw [← harsupp]
    exact hapsub.trans (le_of_lt hsub)
  have hcardap : (supp ap).card ≤ 6 := by
    have hle := Finset.card_le_card hsubQ
    have hcardQ : (completeEdgeSet ({a0, b0, c0, d0} : Finset (Fin 7))).card = 6 := by
      rw [completeEdgeSet_card, card_quad_eq_four a0 b0 c0 d0 hab hac had hbc hbd hcd]
      exact choose_four_two
    omega
  rcases minimalSupport_card_le_six_classification hapmin hG hcardap with
    ⟨u, v, w, huv, huw, hvw, hsup⟩ | ⟨Q', hQ'4, hsup⟩
  · have htriSub : completeEdgeSet ({u, v, w} : Finset (Fin 7)) ⊆
        completeEdgeSet ({a0, b0, c0, d0} : Finset (Fin 7)) := by
      rw [← hsup]
      exact hsubQ
    have hvc := completeEdgeSet_subset_of_card_ge_two
      (S := ({u, v, w} : Finset (Fin 7)))
      (T := ({a0, b0, c0, d0} : Finset (Fin 7)))
      (by rw [card_triple_eq_three u v w huv huw hvw]; norm_num) htriSub
    have huQ : u ∈ ({a0, b0, c0, d0} : Finset (Fin 7)) := hvc (by simp)
    have hvQ : v ∈ ({a0, b0, c0, d0} : Finset (Fin 7)) := hvc (by simp)
    have hwQ : w ∈ ({a0, b0, c0, d0} : Finset (Fin 7)) := hvc (by simp)
    have hli := hvalid u v w huQ hvQ hwQ huv huw hvw
    have hz := stress_eq_zero_of_supp_subset_independent_triple hG hapmin.1
      huv huw hvw hli (by rw [hsup])
    exact hapmin.2.1 hz
  · have hcard6 : (supp ap).card = 6 := by
      rw [hsup, completeEdgeSet_card, hQ'4, choose_four_two]
    have hstrict : (supp ap).card < (supp ar).card := by
      calc
        (supp ap).card ≤ (supp b).card := Finset.card_le_card hapsub
        _ < (supp ar).card := Finset.card_lt_card hsub
    rw [harsupp, completeEdgeSet_card,
      card_quad_eq_four a0 b0 c0 d0 hab hac had hbc hbd hcd, choose_four_two] at hstrict
    omega

end SphereWork.M861
