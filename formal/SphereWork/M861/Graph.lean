import SphereWork.M861.Support
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

namespace SphereWork.M861

lemma sum_all_eq_two_sum_upper (f : Fin 7 → Fin 7 → ℕ)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (∑ i : Fin 7, ∑ j : Fin 7, f i j) =
      2 * ∑ p : Fin 7 × Fin 7, if p.1 < p.2 then f p.1 p.2 else 0 := by
  classical
  have hprod : (∑ i : Fin 7, ∑ j : Fin 7, f i j) =
      ∑ p : Fin 7 × Fin 7, f p.1 p.2 := by
    simpa using (Fintype.sum_prod_type (fun p : Fin 7 × Fin 7 => f p.1 p.2)).symm
  rw [hprod]
  have hsplit : (∑ p : Fin 7 × Fin 7, f p.1 p.2) =
      (∑ p : Fin 7 × Fin 7, if p.1 < p.2 then f p.1 p.2 else 0) +
      (∑ p : Fin 7 × Fin 7, if p.2 < p.1 then f p.1 p.2 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rcases p with ⟨i, j⟩
    by_cases h : i < j
    · have h2 : ¬ j < i := by omega
      simp [h, h2]
    · by_cases h' : j < i
      · simp [h, h']
      · have hij : i = j := by omega
        subst hij
        simp [hdiag]
  have hsecond : (∑ p : Fin 7 × Fin 7, if p.2 < p.1 then f p.1 p.2 else 0) =
      (∑ p : Fin 7 × Fin 7, if p.1 < p.2 then f p.1 p.2 else 0) := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin 7) (Fin 7))
      (fun q : Fin 7 × Fin 7 => if q.2 < q.1 then f q.1 q.2 else 0)]
    apply Finset.sum_congr rfl
    intro p hp
    rcases p with ⟨i, j⟩
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    by_cases h : i < j
    · have h2 : ¬ j < i := by omega
      have hs := hsym j i
      simp [h, h2, hs]
    · by_cases h' : j < i
      · simp [h, h']
      · have hij : i = j := by omega
        subst hij; simp
  rw [hsplit, hsecond, two_mul]

lemma sum_deg_eq_two_supp (a : EdgeSpace 7) :
    (∑ i : Fin 7, deg a i) = 2 * (supp a).card := by
  classical
  have hdeg : ∀ i, deg a i = ∑ j : Fin 7, if symCoeff a i j ≠ 0 then (1 : ℕ) else 0 := by
    intro i
    simp [deg, nbrs, Finset.card_filter]
  simp_rw [hdeg]
  rw [sum_all_eq_two_sum_upper (fun i j => if symCoeff a i j ≠ 0 then (1:ℕ) else 0)
    (by intro i j; rw [symCoeff_symm]) (by intro i; simp)]
  have hupper :
      (∑ p : Fin 7 × Fin 7,
        if p.1 < p.2 then (if symCoeff a p.1 p.2 ≠ 0 then (1 : ℕ) else 0) else 0) =
      (supp a).card := by
    have hcard : (supp a).card =
        ∑ e : ChordIndex 7, if a e ≠ 0 then (1 : ℕ) else 0 := by
      simp [supp, Finset.card_filter]
    rw [hcard, sum_chord_eq_ite']
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : p.1 < p.2
    · simp only [h, dif_pos]
      rw [symCoeff_eq_chord a h]
      simp
    · simp [h]
  rw [hupper]

/-- The support graph of a stress. -/
def stressGraph (a : EdgeSpace 7) : SimpleGraph (Fin 7) where
  Adj i j := symCoeff a i j ≠ 0
  symm := ⟨by intro i j h; rwa [symCoeff_symm]⟩
  loopless := ⟨by intro i h; exact h (symCoeff_self a i)⟩

/-- Vertices incident to at least one support edge. -/
def incident (a : EdgeSpace 7) : Finset (Fin 7) :=
  Finset.univ.filter (fun i => deg a i ≠ 0)

lemma mem_incident {a : EdgeSpace 7} {i : Fin 7} :
    i ∈ incident a ↔ deg a i ≠ 0 := by
  simp [incident]

lemma card_incident_le_supp {a : EdgeSpace 7}
    (hdeg : ∀ i : Fin 7, deg a i ≠ 0 → 2 ≤ deg a i) :
    (incident a).card ≤ (supp a).card := by
  have hsum : 2 * (incident a).card ≤ ∑ i : Fin 7, deg a i := by
    calc
      2 * (incident a).card = ∑ i ∈ incident a, 2 := by
        rw [Finset.sum_const, Finset.card_eq_sum_ones]; simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ incident a, deg a i := by
            apply Finset.sum_le_sum
            intro i hi
            exact hdeg i (mem_incident.mp hi)
      _ ≤ ∑ i : Fin 7, deg a i := by
            apply Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [sum_deg_eq_two_supp] at hsum
  omega

/-- Restrict a stress to the connected component of a vertex `v`. -/
def componentTrunc (a : EdgeSpace 7) (v : Fin 7) : EdgeSpace 7 := by
  classical
  exact fun e =>
    if e.val.1 ∈ (stressGraph a).connectedComponentMk v ∧
       e.val.2 ∈ (stressGraph a).connectedComponentMk v then a e else 0

lemma symCoeff_componentTrunc_eq {a : EdgeSpace 7} {v : Fin 7}
    (i j : Fin 7) (hi : i ∈ (stressGraph a).connectedComponentMk v)
    (hj : j ∈ (stressGraph a).connectedComponentMk v) :
    symCoeff (componentTrunc a v) i j = symCoeff a i j := by
  classical
  unfold symCoeff componentTrunc
  by_cases hij : i < j
  · have hcond : i ∈ (stressGraph a).connectedComponentMk v ∧
        j ∈ (stressGraph a).connectedComponentMk v := ⟨hi, hj⟩
    simp [hij, hcond]
  · by_cases hji : j < i
    · have hcond : j ∈ (stressGraph a).connectedComponentMk v ∧
          i ∈ (stressGraph a).connectedComponentMk v := ⟨hj, hi⟩
      simp [hij, hji, hcond]
    · have heq : i = j := by omega
      subst heq; simp [symCoeff_self]

lemma symCoeff_componentTrunc_eq_zero_of_not_mem {a : EdgeSpace 7} {v i j : Fin 7}
    (hi : i ∉ (stressGraph a).connectedComponentMk v) :
    symCoeff (componentTrunc a v) i j = 0 := by
  classical
  unfold symCoeff componentTrunc
  by_cases hij : i < j
  · have hnot : ¬ (i ∈ (stressGraph a).connectedComponentMk v ∧
        j ∈ (stressGraph a).connectedComponentMk v) := fun h => hi h.1
    simp [hij, hnot]
  · by_cases hji : j < i
    · have hnot : ¬ (j ∈ (stressGraph a).connectedComponentMk v ∧
          i ∈ (stressGraph a).connectedComponentMk v) := fun h => hi h.2
      simp [hij, hji, hnot]
    · have heq : i = j := by omega
      subst heq; simp [symCoeff_self]

lemma symCoeff_eq_zero_of_not_mem_component {a : EdgeSpace 7} {v i j : Fin 7}
    (hi : i ∈ (stressGraph a).connectedComponentMk v)
    (hj : j ∉ (stressGraph a).connectedComponentMk v) :
    symCoeff a i j = 0 := by
  by_contra h
  have hadj : (stressGraph a).Adj i j := h
  have hiff := SimpleGraph.ConnectedComponent.mem_supp_congr_adj
    ((stressGraph a).connectedComponentMk v) hadj
  exact hj ((hiff.mp hi))

lemma componentTrunc_normalStress {X : Points 7} (hunit : ∀ i, ‖X i‖ = 1)
    {a : EdgeSpace 7} (ha : NormalStress X a) (v : Fin 7) :
    NormalStress X (componentTrunc a v) := by
  classical
  apply normalStress_of_rowParallel
  intro i
  let C := (stressGraph a).connectedComponentMk v
  by_cases hi : i ∈ C
  · obtain ⟨c, hc⟩ := (normalStress_iff_rowParallel X a hunit).1 ha i
    refine ⟨c, ?_⟩
    have hrow : rowVec X (componentTrunc a v) i = rowVec X a i := by
      unfold rowVec
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hjC : j ∈ C
      · rw [symCoeff_componentTrunc_eq i j hi hjC]
      · have hbi : symCoeff (componentTrunc a v) i j = 0 := by
          rw [symCoeff_symm]
          exact symCoeff_componentTrunc_eq_zero_of_not_mem hjC
        have hai : symCoeff a i j = 0 := symCoeff_eq_zero_of_not_mem_component hi hjC
        simp [hbi, hai]
    rw [hrow, hc]
  · refine ⟨0, ?_⟩
    simp only [rowVec, zero_smul]
    apply Finset.sum_eq_zero
    intro j hj
    rw [symCoeff_componentTrunc_eq_zero_of_not_mem hi, zero_smul]

lemma minimalSupport_componentTrunc_support_subset {a : EdgeSpace 7} (v : Fin 7) :
    supp (componentTrunc a v) ⊆ supp a := by
  classical
  intro e he
  rw [mem_supp] at he ⊢
  unfold componentTrunc at he
  by_cases h : e.val.1 ∈ (stressGraph a).connectedComponentMk v ∧
      e.val.2 ∈ (stressGraph a).connectedComponentMk v
  · simpa [h] using he
  · simp [h] at he

/-- A minimal support stress has connected support graph on its incident vertices. -/
lemma minimalSupport_connected {X : Points 7} (hunit : ∀ i, ‖X i‖ = 1)
    {a : EdgeSpace 7} (hmin : MinimalSupport X a) :
    ∃ v : Fin 7, ∀ i ∈ incident a, i ∈ (stressGraph a).connectedComponentMk v := by
  classical
  have ha_ne : a ≠ 0 := hmin.2.1
  obtain ⟨e, he⟩ : ∃ e : ChordIndex 7, a e ≠ 0 := by
    by_contra h
    push_neg at h
    apply ha_ne
    funext e
    exact h e
  let v : Fin 7 := e.val.1
  refine ⟨v, ?_⟩
  intro i hi
  by_contra hiC
  let b := componentTrunc a v
  have hb_normal : NormalStress X b := componentTrunc_normalStress hunit hmin.1 v
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hmem : e ∈ supp b := by
      rw [mem_supp]
      simp only [b, componentTrunc]
      have he1 : e.val.1 ∈ (stressGraph a).connectedComponentMk v := by
        change e.val.1 ∈ (stressGraph a).connectedComponentMk e.val.1
        exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem
      have he2 : e.val.2 ∈ (stressGraph a).connectedComponentMk v := by
        have hadj : (stressGraph a).Adj e.val.1 e.val.2 := by
          change symCoeff a e.val.1 e.val.2 ≠ 0
          rw [symCoeff_eq_chord a e.property]
          exact he
        exact (SimpleGraph.ConnectedComponent.mem_supp_congr_adj
          ((stressGraph a).connectedComponentMk v) hadj).mp he1
      simp [he1, he2, he]
    rw [mem_supp, hb0] at hmem
    exact hmem rfl
  have hsubset : supp b ⊂ supp a := by
    refine ⟨minimalSupport_componentTrunc_support_subset v, ?_⟩
    intro hsub
    -- find a support edge incident to i
    have hdeg_ne : deg a i ≠ 0 := mem_incident.mp hi
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hdeg_ne)
    have hji : j ≠ i := ne_self_of_mem_nbrs hj
    have hs : symCoeff a i j ≠ 0 := mem_nbrs.mp hj
    let eij : ChordIndex 7 :=
      if h : i < j then ⟨(i, j), h⟩
      else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h) hji⟩
    have hae : a eij ≠ 0 := by
      have hsym : symCoeff a i j =
          if h : i < j then a ⟨(i,j),h⟩
          else a ⟨(j,i), lt_of_le_of_ne (le_of_not_gt h) hji⟩ := by
        by_cases h : i < j
        · simp [symCoeff, h]
        · have hji' : j < i := lt_of_le_of_ne (le_of_not_gt h) hji
          simp [symCoeff, h, hji']
      rw [hsym] at hs
      split_ifs at hs with h
      · simpa [eij, h] using hs
      · have hji' : j < i := lt_of_le_of_ne (le_of_not_gt h) hji
        simpa [eij, h, hji'] using hs
    have hmem_a : eij ∈ supp a := by simpa [mem_supp] using hae
    have hmem_b : eij ∉ supp b := by
      rw [mem_supp]
      simp only [b, componentTrunc]
      have hcond : ¬ (eij.val.1 ∈ (stressGraph a).connectedComponentMk v ∧
          eij.val.2 ∈ (stressGraph a).connectedComponentMk v) := by
        by_cases h : i < j
        · simp [eij, h, hiC]
        · have hji' : j < i := lt_of_le_of_ne (le_of_not_gt h) hji
          simp [eij, h, hji', hiC]
      simp [hcond]
    exact hmem_b (hsub hmem_a)
  exact hmin.2.2 b hb_normal hb_ne hsubset

end SphereWork.M861
