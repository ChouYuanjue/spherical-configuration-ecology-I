import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private def edgeSet : Finset (Fin 8 × Fin 8) :=
  (Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun p => p.1 < p.2)

private lemma sum_lt_eq_edgeSet (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j : Fin 8, if i < j then f i j else 0)
      = ∑ p ∈ edgeSet, f p.1 p.2 := by
  rw [← Fintype.sum_prod_type' (fun i j => if i < j then f i j else 0)]
  unfold edgeSet
  rw [Finset.sum_filter]

private lemma sum_lt_mem_eq_edgeSet (I : Finset (Fin 8)) (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, if i < j then f i j else 0)
      = ∑ p ∈ edgeSet, if p.1 ∈ I ∧ p.2 ∈ I then f p.1 p.2 else 0 := by
  rw [← Finset.sum_product I I (fun p : Fin 8 × Fin 8 => if p.1 < p.2 then f p.1 p.2 else 0)]
  rw [← Finset.sum_filter (s := I ×ˢ I) (p := fun p : Fin 8 × Fin 8 => p.1 < p.2)
        (f := fun p : Fin 8 × Fin 8 => f p.1 p.2)]
  rw [← Finset.sum_filter (s := edgeSet) (p := fun p : Fin 8 × Fin 8 => p.1 ∈ I ∧ p.2 ∈ I)
        (f := fun p : Fin 8 × Fin 8 => f p.1 p.2)]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, edgeSet, Finset.mem_univ, true_and]
  tauto

private lemma sum_indicator_subset_four (s : Finset (Fin 8)) (hs : s.card ≤ 4) :
    (∑ I ∈ fourSubsets, (if s ⊆ I then (1 : ℝ) else 0))
      = (Nat.choose (8 - s.card) (4 - s.card) : ℝ) := by
  classical
  have h := Finset.card_filter_powersetCard_subset s (Finset.univ : Finset (Fin 8)) 4 (by simp) hs
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have hsum : (∑ I ∈ fourSubsets, (if s ⊆ I then (1 : ℝ) else 0))
      = (((fourSubsets.filter (fun I => s ⊆ I)).card : ℕ) : ℝ) := by
    simp [Finset.sum_boole]
  rw [hsum]
  have h' : (fourSubsets.filter (fun I => s ⊆ I)).card = Nat.choose (8 - s.card) (4 - s.card) := by
    simpa [fourSubsets] using h
  rw [h']

private lemma sum_pair_indicator (i j : Fin 8) (hij : i < j) :
    (∑ I ∈ fourSubsets, (if i ∈ I ∧ j ∈ I then (1 : ℝ) else 0)) = 15 := by
  classical
  have hne : i ≠ j := ne_of_lt hij
  have hs : ({i, j} : Finset (Fin 8)).card ≤ 4 := by
    rw [Finset.card_pair hne]; norm_num
  have h := sum_indicator_subset_four ({i, j} : Finset (Fin 8)) hs
  have hcard : ({i, j} : Finset (Fin 8)).card = 2 := Finset.card_pair hne
  rw [hcard] at h
  have h15 : ((Nat.choose (8 - 2) (4 - 2) : ℕ) : ℝ) = 15 := by norm_num [Nat.choose]
  rw [h15] at h
  have hsub : ∀ I : Finset (Fin 8), ({i, j} : Finset (Fin 8)) ⊆ I ↔ i ∈ I ∧ j ∈ I := by
    intro I
    simp [Finset.insert_subset_iff]
  simp_rw [hsub] at h
  exact h

private lemma edge_eq_of_inter_card_two (p q : Fin 8 × Fin 8) (hp : p.1 < p.2) (hq : q.1 < q.2)
    (h : ({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin 8)).card = 2) : p = q := by
  have hA : ({p.1, p.2} : Finset (Fin 8)).card = 2 := Finset.card_pair (ne_of_lt hp)
  have h1 : ({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin 8)) = {p.1, p.2} :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h, hA])
  have hsub : ({p.1, p.2} : Finset (Fin 8)) ⊆ {q.1, q.2} := by
    rw [← h1]
    exact Finset.inter_subset_right
  have hm1 : p.1 = q.1 ∨ p.1 = q.2 := by
    have := hsub (by simp : p.1 ∈ ({p.1, p.2} : Finset (Fin 8)))
    simpa using this
  have hm2 : p.2 = q.1 ∨ p.2 = q.2 := by
    have := hsub (by simp : p.2 ∈ ({p.1, p.2} : Finset (Fin 8)))
    simpa using this
  rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2'
  · exfalso
    have hp' : p.1 < p.2 := hp
    rw [h1', h2'] at hp'
    exact lt_irrefl _ hp'
  · exact Prod.ext h1' h2'
  · exfalso
    have hp' : p.1 < p.2 := hp
    have hq' : q.1 < q.2 := hq
    rw [h1', h2'] at hp'
    exact lt_asymm hp' hq'
  · exfalso
    have hp' : p.1 < p.2 := hp
    rw [h1', h2'] at hp'
    exact lt_irrefl _ hp'

private lemma sum_edges_indicator (p q : Fin 8 × Fin 8) (hp : p.1 < p.2) (hq : q.1 < q.2) :
    (∑ I ∈ fourSubsets, (if p.1 ∈ I ∧ p.2 ∈ I ∧ q.1 ∈ I ∧ q.2 ∈ I then (1 : ℝ) else 0))
      = 1 + 4 * ((({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin 8)).card : ℕ) : ℝ)
          + 6 * (if p = q then (1 : ℝ) else 0) := by
  classical
  let A : Finset (Fin 8) := {p.1, p.2}
  let B : Finset (Fin 8) := {q.1, q.2}
  set c : ℕ := (A ∩ B).card with hcdef
  change (∑ I ∈ fourSubsets, (if p.1 ∈ I ∧ p.2 ∈ I ∧ q.1 ∈ I ∧ q.2 ∈ I then (1 : ℝ) else 0))
      = 1 + 4 * (c : ℝ) + 6 * (if p = q then (1 : ℝ) else 0)
  have hA : A.card = 2 := Finset.card_pair (ne_of_lt hp)
  have hB : B.card = 2 := Finset.card_pair (ne_of_lt hq)
  have hc : c ≤ 2 := by
    have hle : c ≤ A.card := by
      rw [hcdef]
      exact Finset.card_le_card Finset.inter_subset_left
    omega
  have hs_card : (A ∪ B).card + c = 4 := by
    have h := Finset.card_union_add_card_inter A B
    change (A ∪ B).card + (A ∩ B).card = A.card + B.card at h
    rw [← hcdef] at h
    omega
  have hs : (A ∪ B).card ≤ 4 := by omega
  have hsub : ∀ I : Finset (Fin 8), (A ∪ B) ⊆ I ↔
      p.1 ∈ I ∧ p.2 ∈ I ∧ q.1 ∈ I ∧ q.2 ∈ I := by
    intro I
    simp only [A, B, Finset.union_subset_iff, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    tauto
  have hinter : (if p = q then (1 : ℝ) else 0) = if c = 2 then (1 : ℝ) else 0 := by
    by_cases hpq : p = q
    · have hc2 : c = 2 := by
        have hAB : A = B := by simp [A, B, hpq]
        have hinterA : A ∩ B = A := by rw [hAB, Finset.inter_self]
        rw [hcdef, hinterA, hA]
      simp [hpq, hc2]
    · have hc2 : c ≠ 2 := by
        intro h
        exact hpq (edge_eq_of_inter_card_two p q hp hq (by simpa [hcdef, A, B] using h))
      simp [hpq, hc2]
  have hmain := sum_indicator_subset_four (A ∪ B) hs
  have hL : (∑ I ∈ fourSubsets, (if p.1 ∈ I ∧ p.2 ∈ I ∧ q.1 ∈ I ∧ q.2 ∈ I then (1 : ℝ) else 0))
      = (∑ I ∈ fourSubsets, (if (A ∪ B) ⊆ I then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : (A ∪ B) ⊆ I
    · have hP := (hsub I).mp h
      simp [h, hP]
    · have hP : ¬ (p.1 ∈ I ∧ p.2 ∈ I ∧ q.1 ∈ I ∧ q.2 ∈ I) := fun hP => h ((hsub I).mpr hP)
      simp [h, hP]
  rw [hL, hmain, hinter]
  have hs_expr : (A ∪ B).card = 4 - c := by omega
  rw [hs_expr]
  interval_cases c <;> norm_num [Nat.choose]


private lemma incident_eq_row (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i) (v : Fin 8) :
    (∑ p ∈ edgeSet, if v ∈ ({p.1, p.2} : Finset (Fin 8)) then t p.1 p.2 else 0)
      = ∑ u : Fin 8, if u ≠ v then t v u else 0 := by
  classical
  have hL : (∑ p ∈ edgeSet, if v ∈ ({p.1, p.2} : Finset (Fin 8)) then t p.1 p.2 else 0)
      = ∑ i : Fin 8, ∑ j : Fin 8, if i < j then (if i = v ∨ j = v then t i j else 0) else 0 := by
    rw [sum_lt_eq_edgeSet (fun i j => if i = v ∨ j = v then t i j else 0)]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmem : v ∈ ({p.1, p.2} : Finset (Fin 8)) ↔ (p.1 = v ∨ p.2 = v) := by
      simp [eq_comm]
    simp only [hmem]
  have hsplitpoint (i j : Fin 8) :
      (if i < j then (if i = v ∨ j = v then t i j else 0) else 0)
      = (if i = v then (if i < j then t i j else 0) else 0)
        + (if j = v then (if i < j then t i j else 0) else 0) := by
    by_cases hij : i < j
    · by_cases hiv : i = v <;> by_cases hjv : j = v
      · rw [hiv, hjv] at hij
        exact absurd hij (lt_irrefl v)
      · simp [hij, hiv, hjv]
      · simp [hij, hiv, hjv]
      · simp [hij, hiv, hjv]
    · simp [hij]
  have hL1 : (∑ i : Fin 8, ∑ j : Fin 8, if i = v then (if i < j then t i j else 0) else 0)
      = ∑ j : Fin 8, if v < j then t v j else 0 := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv
      apply Finset.sum_eq_zero
      intro j _
      simp [hiv]
    · intro hv
      simp at hv
  have hL2 : (∑ i : Fin 8, ∑ j : Fin 8, if j = v then (if i < j then t i j else 0) else 0)
      = ∑ i : Fin 8, if i < v then t v i else 0 := by
    calc
      (∑ i : Fin 8, ∑ j : Fin 8, if j = v then (if i < j then t i j else 0) else 0)
          = ∑ i : Fin 8, if i < v then t i v else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single v]
            · simp
            · intro j _ hjv
              simp [hjv]
            · intro hv
              simp at hv
      _ = ∑ i : Fin 8, if i < v then t v i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h : i < v <;> simp [h, htsym i v]
  rw [hL]
  simp_rw [hsplitpoint]
  simp_rw [Finset.sum_add_distrib]
  rw [hL1, hL2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases huv : u = v
  · subst u
    simp
  · rcases lt_or_gt_of_ne huv with hlt | hgt
    · simp [huv, hlt, not_lt.mpr hlt.le]
    · simp [huv, hgt, not_lt.mpr hgt.le]


private def xiEdge (t : Fin 8 → Fin 8 → ℝ) (I : Finset (Fin 8)) : ℝ :=
  ∑ p ∈ edgeSet, if p.1 ∈ I ∧ p.2 ∈ I then t p.1 p.2 else 0

private lemma sum_xiEdge (t : Fin 8 → Fin 8 → ℝ) :
    (∑ I ∈ fourSubsets, xiEdge t I) = 15 * ∑ p ∈ edgeSet, t p.1 p.2 := by
  classical
  unfold xiEdge
  rw [Finset.sum_comm]
  calc
    (∑ p ∈ edgeSet, ∑ I ∈ fourSubsets, (if p.1 ∈ I ∧ p.2 ∈ I then t p.1 p.2 else 0))
        = ∑ p ∈ edgeSet, t p.1 p.2 *
            (∑ I ∈ fourSubsets, (if p.1 ∈ I ∧ p.2 ∈ I then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases h : p.1 ∈ I ∧ p.2 ∈ I <;> simp [h]
    _ = ∑ p ∈ edgeSet, t p.1 p.2 * 15 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          rw [sum_pair_indicator p.1 p.2 hp']
    _ = 15 * ∑ p ∈ edgeSet, t p.1 p.2 := by
          rw [mul_comm 15, Finset.sum_mul]

private lemma sum_common_edges (t : Fin 8 → Fin 8 → ℝ) :
    (∑ p ∈ edgeSet, ∑ q ∈ edgeSet,
        t p.1 p.2 * t q.1 q.2 *
          ((({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin 8)).card : ℕ) : ℝ))
      = ∑ v : Fin 8, (∑ p ∈ edgeSet,
          if v ∈ ({p.1, p.2} : Finset (Fin 8)) then t p.1 p.2 else 0)^2 := by
  classical
  have hcard (A B : Finset (Fin 8)) :
      ((A ∩ B).card : ℝ) = ∑ v : Fin 8, (if v ∈ A ∧ v ∈ B then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]
    have hset : ({v ∈ (Finset.univ : Finset (Fin 8)) | v ∈ A ∧ v ∈ B} : Finset (Fin 8)) = A ∩ B := by
      ext v
      simp
    rw [hset]
  calc
    (∑ p ∈ edgeSet, ∑ q ∈ edgeSet,
        t p.1 p.2 * t q.1 q.2 *
          ((({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin 8)).card : ℕ) : ℝ))
        = ∑ p ∈ edgeSet, ∑ q ∈ edgeSet, ∑ v : Fin 8,
            (t p.1 p.2 * (if v ∈ ({p.1, p.2} : Finset (Fin 8)) then (1 : ℝ) else 0)) *
            (t q.1 q.2 * (if v ∈ ({q.1, q.2} : Finset (Fin 8)) then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
          rw [hcard]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases h1 : v ∈ ({p.1, p.2} : Finset (Fin 8)) <;>
            by_cases h2 : v ∈ ({q.1, q.2} : Finset (Fin 8)) <;> simp [h1, h2]
    _ = ∑ v : Fin 8,
          (∑ p ∈ edgeSet, t p.1 p.2 *
            (if v ∈ ({p.1, p.2} : Finset (Fin 8)) then (1 : ℝ) else 0)) *
          (∑ q ∈ edgeSet, t q.1 q.2 *
            (if v ∈ ({q.1, q.2} : Finset (Fin 8)) then (1 : ℝ) else 0)) := by
          calc
            (∑ p ∈ edgeSet, ∑ q ∈ edgeSet, ∑ v : Fin 8,
                (t p.1 p.2 * (if v ∈ ({p.1, p.2} : Finset (Fin 8)) then (1 : ℝ) else 0)) *
                (t q.1 q.2 * (if v ∈ ({q.1, q.2} : Finset (Fin 8)) then (1 : ℝ) else 0)))
                = ∑ p ∈ edgeSet, ∑ v : Fin 8, ∑ q ∈ edgeSet,
                    (t p.1 p.2 * (if v ∈ ({p.1, p.2} : Finset (Fin 8)) then (1 : ℝ) else 0)) *
                    (t q.1 q.2 * (if v ∈ ({q.1, q.2} : Finset (Fin 8)) then (1 : ℝ) else 0)) := by
                  refine Finset.sum_congr rfl fun p hp => ?_
                  exact Finset.sum_comm
            _ = ∑ p ∈ edgeSet, ∑ v : Fin 8,
                    (t p.1 p.2 * (if v ∈ ({p.1, p.2} : Finset (Fin 8)) then (1 : ℝ) else 0)) *
                    (∑ q ∈ edgeSet, t q.1 q.2 *
                      (if v ∈ ({q.1, q.2} : Finset (Fin 8)) then (1 : ℝ) else 0)) := by
                  refine Finset.sum_congr rfl fun p hp => ?_
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [Finset.mul_sum]
            _ = ∑ v : Fin 8,
                  (∑ p ∈ edgeSet, t p.1 p.2 *
                    (if v ∈ ({p.1, p.2} : Finset (Fin 8)) then (1 : ℝ) else 0)) *
                  (∑ q ∈ edgeSet, t q.1 q.2 *
                    (if v ∈ ({q.1, q.2} : Finset (Fin 8)) then (1 : ℝ) else 0)) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [Finset.sum_mul]
    _ = ∑ v : Fin 8, (∑ p ∈ edgeSet,
          if v ∈ ({p.1, p.2} : Finset (Fin 8)) then t p.1 p.2 else 0)^2 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          have hsum_eq : (∑ p ∈ edgeSet, t p.1 p.2 *
              (if v ∈ ({p.1, p.2} : Finset (Fin 8)) then (1 : ℝ) else 0))
              = ∑ p ∈ edgeSet, if v ∈ ({p.1, p.2} : Finset (Fin 8)) then t p.1 p.2 else 0 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            by_cases h : v ∈ ({p.1, p.2} : Finset (Fin 8)) <;> simp [h]
          rw [hsum_eq, sq]


private lemma sum_xiEdge_sq (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i) :
    (∑ I ∈ fourSubsets, (xiEdge t I)^2)
      = (∑ p ∈ edgeSet, t p.1 p.2)^2
        + 6 * (∑ p ∈ edgeSet, (t p.1 p.2)^2)
        + 4 * (∑ v : Fin 8, (∑ u : Fin 8, if u ≠ v then t v u else 0)^2) := by
  classical
  have hexp : ∀ I, (xiEdge t I)^2 = ∑ p ∈ edgeSet, ∑ q ∈ edgeSet,
      (if p.1 ∈ I ∧ p.2 ∈ I then t p.1 p.2 else 0) *
      (if q.1 ∈ I ∧ q.2 ∈ I then t q.1 q.2 else 0) := by
    intro I
    unfold xiEdge
    rw [sq, Finset.sum_mul_sum]
  have hsplit : (∑ p ∈ edgeSet, ∑ q ∈ edgeSet,
        (t p.1 p.2 * t q.1 q.2) *
          (1 + 4 * ((({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin 8)).card : ℕ) : ℝ)
             + 6 * (if p = q then (1 : ℝ) else 0)))
      = (∑ p ∈ edgeSet, ∑ q ∈ edgeSet, t p.1 p.2 * t q.1 q.2)
        + 4 * (∑ p ∈ edgeSet, ∑ q ∈ edgeSet, t p.1 p.2 * t q.1 q.2 *
            ((({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin 8)).card : ℕ) : ℝ))
        + 6 * (∑ p ∈ edgeSet, ∑ q ∈ edgeSet, t p.1 p.2 * t q.1 q.2 *
            (if p = q then (1 : ℝ) else 0)) := by
    have hdist : ∀ p q : Fin 8 × Fin 8,
        (t p.1 p.2 * t q.1 q.2) *
          (1 + 4 * ((({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin 8)).card : ℕ) : ℝ)
             + 6 * (if p = q then (1 : ℝ) else 0))
        = t p.1 p.2 * t q.1 q.2
          + 4 * (t p.1 p.2 * t q.1 q.2 *
              ((({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin 8)).card : ℕ) : ℝ))
          + 6 * (t p.1 p.2 * t q.1 q.2 * (if p = q then (1 : ℝ) else 0)) := by
      intro p q
      ring
    simp_rw [hdist]
    simp_rw [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
  have hsq : (∑ p ∈ edgeSet, ∑ q ∈ edgeSet, t p.1 p.2 * t q.1 q.2)
      = (∑ p ∈ edgeSet, t p.1 p.2)^2 := by
    rw [sq, Finset.sum_mul_sum]
  have hdiag : (∑ p ∈ edgeSet, ∑ q ∈ edgeSet,
        t p.1 p.2 * t q.1 q.2 * (if p = q then (1 : ℝ) else 0))
      = ∑ p ∈ edgeSet, (t p.1 p.2)^2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_eq_single p]
    · simp [sq]
    · intro q hq hqp
      have hpq : p ≠ q := Ne.symm hqp
      simp [hpq]
    · intro hpnot
      exact absurd hp hpnot
  have hrow : (∑ v : Fin 8, (∑ p ∈ edgeSet,
        if v ∈ ({p.1, p.2} : Finset (Fin 8)) then t p.1 p.2 else 0)^2)
      = ∑ v : Fin 8, (∑ u : Fin 8, if u ≠ v then t v u else 0)^2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [incident_eq_row t htsym v]
  calc
    (∑ I ∈ fourSubsets, (xiEdge t I)^2)
        = ∑ I ∈ fourSubsets, ∑ p ∈ edgeSet, ∑ q ∈ edgeSet,
            (if p.1 ∈ I ∧ p.2 ∈ I then t p.1 p.2 else 0) *
            (if q.1 ∈ I ∧ q.2 ∈ I then t q.1 q.2 else 0) := by
          simp_rw [hexp]
    _ = ∑ p ∈ edgeSet, ∑ q ∈ edgeSet, ∑ I ∈ fourSubsets,
            (if p.1 ∈ I ∧ p.2 ∈ I then t p.1 p.2 else 0) *
            (if q.1 ∈ I ∧ q.2 ∈ I then t q.1 q.2 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p hp => ?_
          exact Finset.sum_comm
    _ = ∑ p ∈ edgeSet, ∑ q ∈ edgeSet,
            (t p.1 p.2 * t q.1 q.2) *
              (1 + 4 * ((({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin 8)).card : ℕ) : ℝ)
                 + 6 * (if p = q then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
          have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
          have h1 : (∑ I ∈ fourSubsets,
              (if p.1 ∈ I ∧ p.2 ∈ I then t p.1 p.2 else 0) *
              (if q.1 ∈ I ∧ q.2 ∈ I then t q.1 q.2 else 0))
              = (t p.1 p.2 * t q.1 q.2) *
                (∑ I ∈ fourSubsets,
                  (if p.1 ∈ I ∧ p.2 ∈ I ∧ q.1 ∈ I ∧ q.2 ∈ I then (1 : ℝ) else 0)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun I _ => ?_
            by_cases h : p.1 ∈ I ∧ p.2 ∈ I ∧ q.1 ∈ I ∧ q.2 ∈ I
            · rcases h with ⟨h1, h2, h3, h4⟩
              simp [h1, h2, h3, h4]
            · by_cases hpI : p.1 ∈ I ∧ p.2 ∈ I
              · have hqnot : ¬ (q.1 ∈ I ∧ q.2 ∈ I) := fun hqI =>
                  h ⟨hpI.1, hpI.2, hqI.1, hqI.2⟩
                have hnf : ¬ (p.1 ∈ I ∧ p.2 ∈ I ∧ q.1 ∈ I ∧ q.2 ∈ I) := h
                simp [hpI, hqnot, hnf]
              · have hnf : ¬ (p.1 ∈ I ∧ p.2 ∈ I ∧ q.1 ∈ I ∧ q.2 ∈ I) := h
                simp [hpI, hnf]
          rw [h1, sum_edges_indicator p q hp' hq']
    _ = (∑ p ∈ edgeSet, t p.1 p.2)^2
        + 6 * (∑ p ∈ edgeSet, (t p.1 p.2)^2)
        + 4 * (∑ v : Fin 8, (∑ u : Fin 8, if u ≠ v then t v u else 0)^2) := by
          rw [hsplit, hsq, sum_common_edges t, hdiag, hrow]
          ring


private lemma sum_offdiag_mem_eq_two_lt (I : Finset (Fin 8)) (f : Fin 8 → Fin 8 → ℝ)
    (hfsym : ∀ i j, f i j = f j i) :
    (∑ i ∈ I, ∑ j ∈ I, if i ≠ j then f i j else 0)
      = 2 * (∑ i ∈ I, ∑ j ∈ I, if i < j then f i j else 0) := by
  classical
  have hpt (i j : Fin 8) :
      (if i ≠ j then f i j else 0)
        = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    by_cases hij : i < j
    · have hne : i ≠ j := ne_of_lt hij
      have hji : ¬ j < i := not_lt.mpr hij.le
      simp [hij, hne, hji]
    · by_cases hji : j < i
      · have hne : i ≠ j := ne_of_gt hji
        simp [hij, hji, hne]
      · have heq : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
        subst heq
        simp
  have hsym_sum : (∑ i ∈ I, ∑ j ∈ I, if j < i then f i j else 0)
      = (∑ i ∈ I, ∑ j ∈ I, if i < j then f i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · have hji : ¬ j < i := not_lt.mpr hij.le
      simp [hij, hji, hfsym i j]
    · by_cases hji : j < i
      · simp [hij, hji]
      · simp [hij, hji]
  calc
    (∑ i ∈ I, ∑ j ∈ I, if i ≠ j then f i j else 0)
        = ∑ i ∈ I, ∑ j ∈ I,
            ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
          simp_rw [hpt]
    _ = (∑ i ∈ I, ∑ j ∈ I, if i < j then f i j else 0)
          + (∑ i ∈ I, ∑ j ∈ I, if j < i then f i j else 0) := by
          simp_rw [Finset.sum_add_distrib]
    _ = 2 * (∑ i ∈ I, ∑ j ∈ I, if i < j then f i j else 0) := by
          rw [hsym_sum]
          ring

private lemma sum_offdiag_eq_two_edge (f : Fin 8 → Fin 8 → ℝ)
    (hfsym : ∀ i j, f i j = f j i) :
    (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then f i j else 0)
      = 2 * (∑ p ∈ edgeSet, f p.1 p.2) := by
  rw [sum_offdiag_mem_eq_two_lt (Finset.univ : Finset (Fin 8)) f hfsym]
  rw [sum_lt_eq_edgeSet]

private lemma sum_dGram_subset (X : Points 8) (hunit : UnitPoints X) (I : Finset (Fin 8)) :
    (∑ i ∈ I, ∑ j ∈ I, dGram X i j)
      = (I.card : ℝ)
        + 2 * (∑ p ∈ edgeSet, if p.1 ∈ I ∧ p.2 ∈ I then dGram X p.1 p.2 else 0) := by
  classical
  have hdiag : ∀ i : Fin 8, dGram X i i = 1 := by
    intro i
    unfold dGram
    rw [real_inner_self_eq_norm_sq, hunit i]
    norm_num
  have hsymG : ∀ i j : Fin 8, dGram X i j = dGram X j i := by
    intro i j; unfold dGram; rw [real_inner_comm]
  have hsplit_i : ∀ i ∈ I,
      (∑ j ∈ I, dGram X i j)
        = dGram X i i + ∑ j ∈ I, if i ≠ j then dGram X i j else 0 := by
    intro i hi
    have h := Finset.sum_erase_add I (fun j => dGram X i j) hi
    rw [← h]
    have hf : (∑ j ∈ I.erase i, dGram X i j)
        = ∑ j ∈ I, if i ≠ j then dGram X i j else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp [eq_comm, and_comm]
    rw [hf]
    ring
  have hdiag_sum : (∑ i ∈ I, dGram X i i) = (I.card : ℝ) := by
    calc
      (∑ i ∈ I, dGram X i i) = ∑ _i ∈ I, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => hdiag i
      _ = (I.card : ℝ) := by simp
  calc
    (∑ i ∈ I, ∑ j ∈ I, dGram X i j)
        = ∑ i ∈ I, (dGram X i i + ∑ j ∈ I, if i ≠ j then dGram X i j else 0) := by
          refine Finset.sum_congr rfl fun i hi => hsplit_i i hi
    _ = (∑ i ∈ I, dGram X i i)
          + (∑ i ∈ I, ∑ j ∈ I, if i ≠ j then dGram X i j else 0) := by
          simp_rw [Finset.sum_add_distrib]
    _ = (I.card : ℝ)
          + 2 * (∑ i ∈ I, ∑ j ∈ I, if i < j then dGram X i j else 0) := by
          rw [hdiag_sum, sum_offdiag_mem_eq_two_lt I (fun i j => dGram X i j) hsymG]
    _ = (I.card : ℝ)
          + 2 * (∑ p ∈ edgeSet, if p.1 ∈ I ∧ p.2 ∈ I then dGram X p.1 p.2 else 0) := by
          rw [sum_lt_mem_eq_edgeSet I (fun i j => dGram X i j)]

private lemma fourHeight_eq_xiEdge (X : Points 8) (hunit : UnitPoints X)
    (I : Finset (Fin 8)) (hI : I.card = 4) :
    fourHeight X I = 3 / 4 + xiEdge (fun i j => 3 * dGram X i j) I / 8 := by
  classical
  have hnorm : ‖∑ i ∈ I, X i‖^2 = ∑ i ∈ I, ∑ j ∈ I, dGram X i j := by
    rw [← real_inner_self_eq_norm_sq]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    rfl
  have hsub := sum_dGram_subset X hunit I
  have hxi : xiEdge (fun i j => 3 * dGram X i j) I
      = 3 * (∑ p ∈ edgeSet, if p.1 ∈ I ∧ p.2 ∈ I then dGram X p.1 p.2 else 0) := by
    unfold xiEdge
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases h : p.1 ∈ I ∧ p.2 ∈ I <;> simp [h]
  unfold fourHeight
  rw [hnorm, hsub, hI, hxi]
  norm_num
  ring



private lemma sum_offdiag_eq_total_sub_diag (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then f i j else 0)
      = (∑ i : Fin 8, ∑ j : Fin 8, f i j) - ∑ i : Fin 8, f i i := by
  have hrow (i : Fin 8) :
      (∑ j : Fin 8, if i ≠ j then f i j else 0)
        = (∑ j : Fin 8, f i j) - f i i := by
    have h := Finset.sum_erase_eq_sub (s := (Finset.univ : Finset (Fin 8)))
      (f := fun j => f i j) (a := i) (Finset.mem_univ i)
    rw [← h, ← Finset.sum_filter]
    congr 1
    ext j
    simp [eq_comm]
  calc
    (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then f i j else 0)
        = ∑ i : Fin 8, ((∑ j : Fin 8, f i j) - f i i) := by
          refine Finset.sum_congr rfl fun i _ => hrow i
    _ = (∑ i : Fin 8, ∑ j : Fin 8, f i j) - ∑ i : Fin 8, f i i := by
          rw [Finset.sum_sub_distrib]

private lemma quad_le_norm_sq (P : Fin 8 → Fin 8 → ℝ)
    (hsym : ∀ i j, P i j = P j i)
    (hidem : ∀ i j, ∑ k, P i k * P k j = P i j)
    (ε : Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j : Fin 8, ε i * P i j * ε j) ≤ ∑ i : Fin 8, (ε i)^2 := by
  classical
  let z : Fin 8 → ℝ := fun i => ∑ j, P i j * ε j
  let S : ℝ := ∑ i, ∑ j, ε i * P i j * ε j
  have hcross : (∑ i, ε i * z i) = S := by
    unfold z S
    calc
      (∑ i, ε i * ∑ j, P i j * ε j)
          = ∑ i, ∑ j, ε i * (P i j * ε j) := by
            simp_rw [Finset.mul_sum]
      _ = ∑ i, ∑ j, ε i * P i j * ε j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
  have hz_sq : (∑ i, (z i)^2) = S := by
    unfold z S
    calc
      (∑ i, (∑ j, P i j * ε j)^2)
          = ∑ i, ∑ j, ∑ k, (P i j * ε j) * (P i k * ε k) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul_sum]
      _ = ∑ j, ∑ k, (∑ i, P i j * P i k) * (ε j * ε k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = ∑ j, ∑ k, P j k * (ε j * ε k) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            have hik : (∑ i, P i j * P i k) = P j k := by
              rw [← hidem j k]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hsym i j]
            rw [hik]
      _ = ∑ i, ∑ j, ε i * P i j * ε j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
  have hexpand : (∑ i, (ε i - z i)^2) = (∑ i, (ε i)^2) - S := by
    calc
      (∑ i, (ε i - z i)^2)
          = ∑ i, ((ε i)^2 - 2 * (ε i * z i) + (z i)^2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = (∑ i, (ε i)^2) - 2 * (∑ i, ε i * z i) + (∑ i, (z i)^2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i, (ε i)^2) - S := by
            rw [hcross, hz_sq]
            ring
  have hnonneg : 0 ≤ ∑ i, (ε i - z i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private lemma quad_sign_eq (P : Fin 8 → Fin 8 → ℝ)
    (hsym : ∀ i j, P i j = P j i) (hrow : ∀ i, ∑ j, P i j = 0)
    (I : Finset (Fin 8)) :
    (∑ i : Fin 8, ∑ j : Fin 8,
        (if i ∈ I then (1 : ℝ) else -1) * P i j * (if j ∈ I then (1 : ℝ) else -1))
      = 4 * (∑ i ∈ I, ∑ j ∈ I, P i j) := by
  classical
  let s : Fin 8 → ℝ := fun j => if j ∈ I then (1 : ℝ) else -1
  have hrow_col (j : Fin 8) : (∑ i, P i j) = 0 := by
    calc
      (∑ i, P i j) = ∑ i, P j i := by
        refine Finset.sum_congr rfl fun i _ => hsym i j
      _ = 0 := hrow j
  have hs_mul (i : Fin 8) : (∑ j, P i j * s j) = 2 * (∑ j ∈ I, P i j) := by
    have h1 : (∑ j, P i j * s j)
        = ∑ j, (2 * (if j ∈ I then P i j else 0) - P i j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold s
      by_cases h : j ∈ I <;> simp [h] <;> ring
    rw [h1, Finset.sum_sub_distrib]
    have h2 : (∑ j, 2 * (if j ∈ I then P i j else 0)) = 2 * (∑ j ∈ I, P i j) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    rw [h2, hrow i]
    ring
  have hS1 : (∑ i, ∑ j, s i * P i j * s j)
      = 2 * (∑ i, s i * (∑ j ∈ I, P i j)) := by
    calc
      (∑ i, ∑ j, s i * P i j * s j)
          = ∑ i, s i * (∑ j, P i j * s j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = ∑ i, s i * (2 * (∑ j ∈ I, P i j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hs_mul i]
      _ = 2 * (∑ i, s i * (∑ j ∈ I, P i j)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
  have hs_expand : (∑ i, s i * (∑ j ∈ I, P i j))
      = 2 * (∑ i ∈ I, ∑ j ∈ I, P i j) - ∑ i, ∑ j ∈ I, P i j := by
    have hpt : ∀ i, s i * (∑ j ∈ I, P i j)
        = 2 * (if i ∈ I then (∑ j ∈ I, P i j) else 0) - (∑ j ∈ I, P i j) := by
      intro i
      unfold s
      by_cases h : i ∈ I <;> simp [h] <;> ring
    calc
      (∑ i, s i * (∑ j ∈ I, P i j))
          = ∑ i, (2 * (if i ∈ I then (∑ j ∈ I, P i j) else 0)
              - (∑ j ∈ I, P i j)) := by
            simp_rw [hpt]
      _ = 2 * (∑ i, if i ∈ I then (∑ j ∈ I, P i j) else 0)
            - ∑ i, ∑ j ∈ I, P i j := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 2 * (∑ i ∈ I, ∑ j ∈ I, P i j) - ∑ i, ∑ j ∈ I, P i j := by
            congr 2
            rw [← Finset.sum_filter]
            congr 1
            ext i
            simp
  have hzero : (∑ i, ∑ j ∈ I, P i j) = 0 := by
    calc
      (∑ i, ∑ j ∈ I, P i j) = ∑ j ∈ I, ∑ i, P i j := Finset.sum_comm
      _ = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        exact hrow_col j
  rw [show (∑ i : Fin 8, ∑ j : Fin 8,
        (if i ∈ I then (1 : ℝ) else -1) * P i j * (if j ∈ I then (1 : ℝ) else -1))
      = ∑ i, ∑ j, s i * P i j * s j from rfl]
  rw [hS1, hs_expand, hzero]
  ring


theorem verifiedM334 (hM301 : M301) : M334 := by
  intro X hX
  classical
  have hunit : UnitPoints X := hX.1.2
  have hcent : Centered X := hX.2.1
  have hiso : ∀ a b : Fin 3, (∑ i, X i a * X i b) = if a = b then (8 : ℝ) / 3 else 0 := hX.2.2
  have hIsDesign2 : IsDesign2 X := ⟨hcent, hiso⟩
  let P : Fin 8 → Fin 8 → ℝ := fun i j => (3 / 8 : ℝ) * dGram X i j
  have hproj : projCondition 8 P :=
    (hM301 8 (by norm_num) P).mpr ⟨X, hunit, hIsDesign2, fun i j => rfl⟩
  have hPsym : ∀ i j, P i j = P j i := hproj.1
  have hPidem : ∀ i j, ∑ k, P i k * P k j = P i j := hproj.2.1
  have hProw : ∀ i, ∑ j, P i j = 0 := hproj.2.2.1
  have hPdiag : ∀ i, P i i = 3 / 8 := hproj.2.2.2
  let t : Fin 8 → Fin 8 → ℝ := fun i j => 3 * dGram X i j
  have htP : ∀ i j, t i j = 8 * P i j := by
    intro i j
    unfold t P
    ring
  have htsym : ∀ i j, t i j = t j i := by
    intro i j
    unfold t dGram
    rw [real_inner_comm]
  have hdiag_t : ∀ i, t i i = 3 := by
    intro i
    unfold t dGram
    rw [real_inner_self_eq_norm_sq, hunit i]
    norm_num
  have hrow_t : ∀ i, ∑ j, t i j = 0 := by
    intro i
    have hp := hProw i
    have hcalc : (∑ j : Fin 8, P i j) = (3 / 8 : ℝ) * (∑ j : Fin 8, dGram X i j) := by
      unfold P
      rw [Finset.mul_sum]
    rw [hcalc] at hp
    have hG : (∑ j : Fin 8, dGram X i j) = 0 := by
      rcases mul_eq_zero.mp hp with h3 | hG
      · norm_num at h3
      · exact hG
    calc
      (∑ j : Fin 8, t i j) = 3 * (∑ j : Fin 8, dGram X i j) := by
        unfold t
        rw [Finset.mul_sum]
      _ = 0 := by rw [hG, mul_zero]
  have hPcol : ∀ j, ∑ i, P i j = 0 := by
    intro j
    calc
      (∑ i : Fin 8, P i j) = ∑ i : Fin 8, P j i := by
        refine Finset.sum_congr rfl fun i _ => hPsym i j
      _ = 0 := hProw j
  have hP_sqsum : (∑ i : Fin 8, ∑ j : Fin 8, (P i j)^2) = 3 := by
    calc
      (∑ i : Fin 8, ∑ j : Fin 8, (P i j)^2)
          = ∑ i : Fin 8, ∑ j : Fin 8, P i j * P j i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [sq, hPsym i j]
      _ = ∑ i : Fin 8, P i i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact hPidem i i
      _ = ∑ i : Fin 8, (3 / 8 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => hPdiag i
      _ = 3 := by norm_num
  have ht_sqsum : (∑ i : Fin 8, ∑ j : Fin 8, (t i j)^2) = 192 := by
    have hterm : ∀ i j : Fin 8, (t i j)^2 = 64 * (P i j)^2 := by
      intro i j
      rw [htP i j]
      ring
    calc
      (∑ i : Fin 8, ∑ j : Fin 8, (t i j)^2)
          = ∑ i : Fin 8, ∑ j : Fin 8, 64 * (P i j)^2 := by
            simp_rw [hterm]
      _ = 64 * (∑ i : Fin 8, ∑ j : Fin 8, (P i j)^2) := by
            simp_rw [← Finset.mul_sum]
      _ = 192 := by
            rw [hP_sqsum]
            norm_num
  have hdiag_sq_t : (∑ i : Fin 8, (t i i)^2) = 72 := by
    calc
      (∑ i : Fin 8, (t i i)^2) = ∑ _i : Fin 8, (9 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdiag_t i]
        norm_num
      _ = 72 := by norm_num
  have hoff1 : (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then t i j else 0)
      = 2 * (∑ p ∈ edgeSet, t p.1 p.2) :=
    sum_offdiag_eq_two_edge t htsym
  have hoff1_val : (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then t i j else 0) = -24 := by
    have htotal : (∑ i : Fin 8, ∑ j : Fin 8, t i j) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact hrow_t i
    have hdiag_sum : (∑ i : Fin 8, t i i) = 24 := by
      calc
        (∑ i : Fin 8, t i i) = ∑ _i : Fin 8, (3 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => hdiag_t i
        _ = 24 := by norm_num
    rw [sum_offdiag_eq_total_sub_diag t, htotal, hdiag_sum]
    norm_num
  have hE1 : (∑ p ∈ edgeSet, t p.1 p.2) = -12 := by
    have h := hoff1
    rw [hoff1_val] at h
    linarith
  have hoff2 : (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then (t i j)^2 else 0)
      = 2 * (∑ p ∈ edgeSet, (t p.1 p.2)^2) := by
    refine sum_offdiag_eq_two_edge (fun i j => (t i j)^2) ?_
    intro i j
    rw [htsym i j]
  have hoff2_val : (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then (t i j)^2 else 0) = 120 := by
    rw [sum_offdiag_eq_total_sub_diag (fun i j => (t i j)^2), ht_sqsum, hdiag_sq_t]
    norm_num
  have hE2 : (∑ p ∈ edgeSet, (t p.1 p.2)^2) = 60 := by
    have h := hoff2
    rw [hoff2_val] at h
    linarith
  have hA : ∀ v : Fin 8, (∑ u : Fin 8, if u ≠ v then t v u else 0) = -3 := by
    intro v
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 8)) (fun u => t v u)
      (Finset.mem_univ v)
    have herase : (∑ u ∈ (Finset.univ : Finset (Fin 8)).erase v, t v u)
        = ∑ u : Fin 8, if u ≠ v then t v u else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext u
      simp [eq_comm, and_comm]
    rw [herase, hrow_t v, hdiag_t v] at h
    linarith
  have hA_sq : (∑ v : Fin 8, (∑ u : Fin 8, if u ≠ v then t v u else 0)^2) = 72 := by
    calc
      (∑ v : Fin 8, (∑ u : Fin 8, if u ≠ v then t v u else 0)^2)
          = ∑ _v : Fin 8, ((-3 : ℝ)^2) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [hA v]
      _ = 72 := by norm_num
  have hxi1 : (∑ I ∈ fourSubsets, xiEdge t I) = -180 := by
    rw [sum_xiEdge t, hE1]
    norm_num
  have hxi2 : (∑ I ∈ fourSubsets, (xiEdge t I)^2) = 792 := by
    rw [sum_xiEdge_sq t htsym, hE1, hE2, hA_sq]
    norm_num
  have hcard4 : fourSubsets.card = 70 := by
    unfold fourSubsets
    rw [Finset.card_powersetCard]
    norm_num [Nat.choose]
  have hH (I : Finset (Fin 8)) (hI : I ∈ fourSubsets) :
      fourHeight X I = 3 / 4 + xiEdge t I / 8 := by
    have hcardI : I.card = 4 := by
      simpa [fourSubsets] using hI
    exact fourHeight_eq_xiEdge X hunit I hcardI
  have hsumH : (∑ I ∈ fourSubsets, fourHeight X I) = 30 := by
    calc
      (∑ I ∈ fourSubsets, fourHeight X I)
          = ∑ I ∈ fourSubsets, (3 / 4 + xiEdge t I / 8) := by
            refine Finset.sum_congr rfl fun I hI => hH I hI
      _ = (∑ I ∈ fourSubsets, (3 / 4 : ℝ)) + (∑ I ∈ fourSubsets, xiEdge t I / 8) := by
            rw [Finset.sum_add_distrib]
      _ = (fourSubsets.card : ℝ) * (3 / 4) + (∑ I ∈ fourSubsets, xiEdge t I) / 8 := by
            have hconst : (∑ I ∈ fourSubsets, (3 / 4 : ℝ)) = (fourSubsets.card : ℝ) * (3 / 4) := by
              simp
            have hdiv : (∑ I ∈ fourSubsets, xiEdge t I / 8)
                = (∑ I ∈ fourSubsets, xiEdge t I) / 8 := by
              rw [← Finset.sum_div]
            rw [hconst, hdiv]
      _ = 30 := by
            rw [hcard4, hxi1]
            norm_num
  have hm1 : fourMoment X 1 = 15 := by
    unfold fourMoment
    simp only [pow_one]
    rw [hsumH]
    norm_num
  have hsumH2 : (∑ I ∈ fourSubsets, fourHeight X I ^ 2) = 18 := by
    calc
      (∑ I ∈ fourSubsets, fourHeight X I ^ 2)
          = ∑ I ∈ fourSubsets, ((3 / 4 : ℝ)^2 + (3 / 16) * xiEdge t I
              + (1 / 64) * (xiEdge t I)^2) := by
            refine Finset.sum_congr rfl fun I hI => ?_
            rw [hH I hI]
            ring
      _ = (∑ I ∈ fourSubsets, ((3 / 4 : ℝ)^2))
            + (3 / 16) * (∑ I ∈ fourSubsets, xiEdge t I)
            + (1 / 64) * (∑ I ∈ fourSubsets, (xiEdge t I)^2) := by
            simp_rw [Finset.sum_add_distrib]
            simp_rw [← Finset.mul_sum]
      _ = 18 := by
            have hconst : (∑ I ∈ fourSubsets, ((3 / 4 : ℝ)^2))
                = (fourSubsets.card : ℝ) * ((3 / 4 : ℝ)^2) := by
              simp
            rw [hconst, hcard4, hxi1, hxi2]
            norm_num
  have hm2 : fourMoment X 2 = 9 := by
    unfold fourMoment
    rw [hsumH2]
    norm_num
  have hbound (I : Finset (Fin 8)) (hI : I ∈ fourSubsets) : fourHeight X I ≤ 1 := by
    let ε : Fin 8 → ℝ := fun j => if j ∈ I then (1 : ℝ) else -1
    have hle := quad_le_norm_sq P hPsym hPidem ε
    have hsum_eps : (∑ i : Fin 8, (ε i)^2) = 8 := by
      simp [ε]
    have hPsum : (∑ i ∈ I, ∑ j ∈ I, P i j)
        = (3 / 8 : ℝ) * (∑ i ∈ I, ∑ j ∈ I, dGram X i j) := by
      unfold P
      simp_rw [Finset.mul_sum]
    have hnorm : ‖∑ i ∈ I, X i‖^2 = ∑ i ∈ I, ∑ j ∈ I, dGram X i j := by
      rw [← real_inner_self_eq_norm_sq]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      rfl
    have hH_Q : fourHeight X I = (3 / 16) * (∑ i ∈ I, ∑ j ∈ I, dGram X i j) := by
      unfold fourHeight
      rw [hnorm]
      ring
    have hquad := quad_sign_eq P hPsym hProw I
    have hquad' : (∑ i : Fin 8, ∑ j : Fin 8, ε i * P i j * ε j)
        = 8 * fourHeight X I := by
      rw [show (∑ i : Fin 8, ∑ j : Fin 8, ε i * P i j * ε j)
          = ∑ i : Fin 8, ∑ j : Fin 8,
              (if i ∈ I then (1 : ℝ) else -1) * P i j * (if j ∈ I then (1 : ℝ) else -1)
          from rfl]
      rw [hquad, hPsum, hH_Q]
      ring
    have : 8 * fourHeight X I ≤ 8 := by
      calc
        8 * fourHeight X I = (∑ i : Fin 8, ∑ j : Fin 8, ε i * P i j * ε j) := hquad'.symm
        _ ≤ ∑ i : Fin 8, (ε i)^2 := hle
        _ = 8 := hsum_eps
    linarith
  have hne : fourSubsets.Nonempty := by
    rw [fourSubsets]
    exact Finset.powersetCard_nonempty.mpr (by simp)
  obtain ⟨I0, hI0, hmax⟩ := Finset.exists_max_image fourSubsets (fourHeight X) hne
  refine ⟨hm1, hm2, ?_⟩
  refine ⟨fourHeight X I0, ⟨⟨I0, hI0, rfl⟩, ?_⟩, ?_⟩
  · intro I hI
    exact hmax I hI
  · exact hbound I0 hI0

end Sphere.Proofs

