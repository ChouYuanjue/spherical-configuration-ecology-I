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


private lemma t_props_of_design8 (hM301 : M301) (X : Points 8) (hX : design8 X) :
    let t : Fin 8 → Fin 8 → ℝ := fun i j => 3 * dGram X i j
    (∀ i j, t i j = t j i) ∧ (∀ i, t i i = 3) ∧ (∀ i, ∑ j, t i j = 0) ∧
      (∀ i j, ∑ k, t i k * t k j = 8 * t i j) ∧
      (∀ i, ∑ j, (t i j) ^ 2 = 24) := by
  classical
  intro t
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
  have hsq_t : ∀ i j, ∑ k, t i k * t k j = 8 * t i j := by
    intro i j
    calc
      (∑ k : Fin 8, t i k * t k j)
          = ∑ k : Fin 8, 64 * (P i k * P k j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [htP i k, htP k j]
            ring
      _ = 64 * ∑ k : Fin 8, P i k * P k j := by
            rw [Finset.mul_sum]
      _ = 64 * P i j := by rw [hPidem i j]
      _ = 8 * t i j := by rw [htP i j]; ring
  have hself_sq : ∀ i, ∑ j, (t i j) ^ 2 = 24 := by
    intro i
    have h := hsq_t i i
    have hcalc : (∑ j : Fin 8, t i j * t j i) = ∑ j : Fin 8, (t i j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [htsym j i, sq]
    rw [hcalc, hdiag_t i] at h
    linarith
  exact ⟨htsym, hdiag_t, hrow_t, hsq_t, hself_sq⟩
private lemma xiEdge_eq_half_offdiag (t : Fin 8 → Fin 8 → ℝ)
    (htsym : ∀ i j, t i j = t j i) (I : Finset (Fin 8)) :
    xiEdge t I = (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, if i ≠ j then t i j else 0 := by
  have h1 := sum_offdiag_mem_eq_two_lt I (fun i j => t i j) htsym
  have h2 := sum_lt_mem_eq_edgeSet I (fun i j => t i j)
  calc
    xiEdge t I = ∑ p ∈ edgeSet, if p.1 ∈ I ∧ p.2 ∈ I then t p.1 p.2 else 0 := rfl
    _ = ∑ i ∈ I, ∑ j ∈ I, if i < j then t i j else 0 := h2.symm
    _ = (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, if i ≠ j then t i j else 0 := by
          rw [h1]
          ring

private lemma xiEdge_four_eq (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i)
    {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    xiEdge t (insert a (insert b {c, d}))
      = t a b + t a c + t a d + t b c + t b d + t c d := by
  rw [xiEdge_eq_half_offdiag t htsym]
  have hsum : (∑ i ∈ insert a (insert b {c, d}),
      ∑ j ∈ insert a (insert b {c, d}), if i ≠ j then t i j else 0)
      = 2 * (t a b + t a c + t a d + t b c + t b d + t c d) := by
    simp [Finset.sum_insert, Finset.sum_pair, hab, hac, had, hbc, hbd, hcd,
      hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, htsym]
    ring
  rw [hsum]
  ring
private lemma sum_powersetCard_two_aux {α : Type*} [DecidableEq α] (s : Finset α)
    (G : Finset α → ℝ) :
    (∑ J ∈ s.powersetCard 2, G J)
      = (1 / 2 : ℝ) * ∑ x ∈ s, ∑ y ∈ s, if x ≠ y then G {x, y} else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (Finset.powersetCard 2 (∅ : Finset α)) = ∅ := by
        rw [Finset.powersetCard_eq_empty]
        simp
      rw [h0]
      simp
  | @insert a s ha ih =>
      rw [Finset.powersetCard_succ_insert ha 1]
      have hdisj : Disjoint (Finset.powersetCard 2 s)
          (Finset.image (insert a) (Finset.powersetCard 1 s)) := by
        rw [Finset.disjoint_left]
        intro J hJ hJ'
        rcases Finset.mem_image.mp hJ' with ⟨K, hK, rfl⟩
        have haK : a ∉ K := by
          have hKsub : K ⊆ s := (Finset.mem_powersetCard.mp hK).1
          intro hmem
          exact ha (hKsub hmem)
        have hJsub : insert a K ⊆ s := (Finset.mem_powersetCard.mp hJ).1
        exact ha (hJsub (Finset.mem_insert_self a K))
      rw [Finset.sum_union hdisj]
      have himg : (∑ J ∈ Finset.image (insert a) (Finset.powersetCard 1 s), G J)
          = ∑ y ∈ s, G {a, y} := by
        have hinj : Set.InjOn (insert a)
            ((Finset.powersetCard 1 s : Finset (Finset α)) : Set (Finset α)) := by
          intro K hK L hL hKL
          have hKsub : K ⊆ s := (Finset.mem_powersetCard.mp hK).1
          have hLsub : L ⊆ s := (Finset.mem_powersetCard.mp hL).1
          have haK : a ∉ K := fun hmem => ha (hKsub hmem)
          have haL : a ∉ L := fun hmem => ha (hLsub hmem)
          have h1 : (insert a K).erase a = K := Finset.erase_insert haK
          have h2 : (insert a L).erase a = L := Finset.erase_insert haL
          rw [← h1, hKL, h2]
        rw [Finset.sum_image hinj]
        rw [Finset.powersetCard_one, Finset.sum_map]
        simp
      rw [himg, ih]
      have hrow : ∀ x ∈ s,
          (∑ y ∈ insert a s, if x ≠ y then G {x, y} else 0)
            = (∑ y ∈ s, if x ≠ y then G {x, y} else 0) + G {x, a} := by
        intro x hx
        rw [Finset.sum_insert ha]
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        simp [hne]
        ring
      have hL : (∑ x ∈ s, ∑ y ∈ insert a s,
          if x ≠ y then G {x, y} else 0)
          = (∑ x ∈ s, ∑ y ∈ s, if x ≠ y then G {x, y} else 0)
            + ∑ x ∈ s, G {x, a} := by
        calc
          (∑ x ∈ s, ∑ y ∈ insert a s, if x ≠ y then G {x, y} else 0)
              = ∑ x ∈ s, ((∑ y ∈ s, if x ≠ y then G {x, y} else 0) + G {x, a}) := by
                refine Finset.sum_congr rfl fun x hx => hrow x hx
          _ = (∑ x ∈ s, ∑ y ∈ s, if x ≠ y then G {x, y} else 0)
                + ∑ x ∈ s, G {x, a} := by
                rw [Finset.sum_add_distrib]
      have haRow : (∑ y ∈ insert a s, if a ≠ y then G {a, y} else 0)
          = ∑ y ∈ s, G {a, y} := by
        rw [Finset.sum_insert ha]
        simp only [ne_eq, not_true_eq_false, ite_false, zero_add]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hay : a ≠ y := fun h => ha (h ▸ hy)
        simp [hay]
      have hsym : (∑ x ∈ insert a s, ∑ y ∈ insert a s,
          if x ≠ y then G {x, y} else 0)
          = (∑ x ∈ s, ∑ y ∈ s, if x ≠ y then G {x, y} else 0)
            + 2 * ∑ y ∈ s, G {a, y} := by
        calc
          (∑ x ∈ insert a s, ∑ y ∈ insert a s,
              if x ≠ y then G {x, y} else 0)
              = (∑ y ∈ insert a s, if a ≠ y then G {a, y} else 0)
                + (∑ x ∈ s, ∑ y ∈ insert a s,
                    if x ≠ y then G {x, y} else 0) := by
                  rw [Finset.sum_insert ha]
          _ = (∑ y ∈ s, G {a, y})
                + ((∑ x ∈ s, ∑ y ∈ s, if x ≠ y then G {x, y} else 0)
                    + ∑ x ∈ s, G {x, a}) := by rw [haRow, hL]
          _ = (∑ x ∈ s, ∑ y ∈ s, if x ≠ y then G {x, y} else 0)
                + 2 * ∑ y ∈ s, G {a, y} := by
                have hpair : (∑ x ∈ s, G {x, a}) = ∑ y ∈ s, G {a, y} := by
                  refine Finset.sum_congr rfl fun x hx => ?_
                  rw [Finset.pair_comm]
                rw [hpair]
                ring
      rw [hsym]
      ring

private def Rpair (a b : Fin 8) : Finset (Fin 8) :=
  ((Finset.univ : Finset (Fin 8)).erase a).erase b

private lemma mem_Rpair {a b c : Fin 8} : c ∈ Rpair a b ↔ c ≠ a ∧ c ≠ b := by
  unfold Rpair
  simp [Finset.mem_erase, and_assoc, and_left_comm, and_comm]

private lemma card_Rpair {a b : Fin 8} (hab : a ≠ b) : (Rpair a b).card = 6 := by
  unfold Rpair
  rw [Finset.card_erase_of_mem (by simp [hab.symm])]
  rw [Finset.card_erase_of_mem (by simp)]
  norm_num

private lemma sum_Rpair_eq (a b : Fin 8) (hab : a ≠ b) (f : Fin 8 → ℝ) :
    ∑ c ∈ Rpair a b, f c = (∑ c, f c) - f a - f b := by
  unfold Rpair
  rw [Finset.sum_erase_eq_sub (by simp [hab.symm] : b ∈ (Finset.univ : Finset (Fin 8)).erase a)]
  rw [Finset.sum_erase_eq_sub (by simp : a ∈ (Finset.univ : Finset (Fin 8)))]

private lemma sum_fourSubsets_pair_eq (a b : Fin 8) (hab : a < b)
    (F : Finset (Fin 8) → ℝ) :
    (∑ I ∈ fourSubsets, if a ∈ I ∧ b ∈ I then F I else 0)
      = ∑ J ∈ (Rpair a b).powersetCard 2, F (insert a (insert b J)) := by
  classical
  have hne : a ≠ b := ne_of_lt hab
  let sf : Finset (Finset (Fin 8)) := fourSubsets.filter (fun I => a ∈ I ∧ b ∈ I)
  have hL : (∑ I ∈ fourSubsets, if a ∈ I ∧ b ∈ I then F I else 0)
      = ∑ I ∈ sf, F I := by
    rw [Finset.sum_filter]
  rw [hL]
  symm
  refine Finset.sum_bij'
    (fun J hJ => insert a (insert b J))
    (fun I hI => (I.erase a).erase b) ?hi ?hj ?hleft ?hright ?hval
  · -- i: pair J -> filtered four-subset
    intro J hJ
    have hJp := Finset.mem_powersetCard.mp hJ
    have hJsub : J ⊆ Rpair a b := hJp.1
    have hJcard : J.card = 2 := hJp.2
    have haJ : a ∉ J := by
      intro haJmem
      have := hJsub haJmem
      rw [mem_Rpair] at this
      exact this.1 rfl
    have hbJ : b ∉ J := by
      intro hbJmem
      have := hJsub hbJmem
      rw [mem_Rpair] at this
      exact this.2 rfl
    have haNot : a ∉ insert b J := by
      simp [Finset.mem_insert, hne, haJ]
    have hcard4 : (insert a (insert b J)).card = 4 := by
      rw [Finset.card_insert_of_notMem haNot, Finset.card_insert_of_notMem hbJ, hJcard]
    have hfour : insert a (insert b J) ∈ fourSubsets := by
      rw [fourSubsets, Finset.mem_powersetCard]
      exact ⟨by simp, hcard4⟩
    have hmem : insert a (insert b J) ∈ sf := by
      rw [Finset.mem_filter]
      exact ⟨hfour, by simp, by simp⟩
    exact hmem
  · -- j: filtered I -> pair in R
    intro I hI
    have hIfilter := Finset.mem_filter.mp hI
    have hIfour : I ∈ fourSubsets := hIfilter.1
    have habI : a ∈ I ∧ b ∈ I := hIfilter.2
    have hcardI : I.card = 4 := by simpa [fourSubsets] using hIfour
    have haI : a ∈ I := habI.1
    have hbI : b ∈ I := habI.2
    have hb_erase : b ∈ I.erase a := by
      simp only [Finset.mem_erase]
      exact ⟨hne.symm, hbI⟩
    have hcard1 : (I.erase a).card = 3 := by
      rw [Finset.card_erase_of_mem haI, hcardI]
    have hcard2 : ((I.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem hb_erase, hcard1]
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hcard2⟩
    intro x hx
    simp only [Finset.mem_erase] at hx
    rw [mem_Rpair]
    exact ⟨hx.2.1, hx.1⟩
  · -- left_neg: j (i J) = J
    intro J hJ
    have hJp := Finset.mem_powersetCard.mp hJ
    have hJsub : J ⊆ Rpair a b := hJp.1
    have haJ : a ∉ J := by
      intro haJmem
      have := hJsub haJmem
      rw [mem_Rpair] at this
      exact this.1 rfl
    have hbJ : b ∉ J := by
      intro hbJmem
      have := hJsub hbJmem
      rw [mem_Rpair] at this
      exact this.2 rfl
    have haNot : a ∉ insert b J := by
      simp [Finset.mem_insert, hne, haJ]
    rw [Finset.erase_insert haNot, Finset.erase_insert hbJ]
  · -- right_neg: i (j I) = I
    intro I hI
    have hIfilter := Finset.mem_filter.mp hI
    have habI : a ∈ I ∧ b ∈ I := hIfilter.2
    have hb_erase : b ∈ I.erase a := by
      simp only [Finset.mem_erase]
      exact ⟨hne.symm, habI.2⟩
    rw [Finset.insert_erase hb_erase, Finset.insert_erase habI.1]
  · -- value equality
    intro J hJ
    rfl
private lemma row_off_sum (t : Fin 8 → Fin 8 → ℝ) (hdiag : ∀ i, t i i = 3)
    (hrow : ∀ i, ∑ j, t i j = 0) (v : Fin 8) :
    (∑ u : Fin 8, if u ≠ v then t v u else 0) = -3 := by
  have h := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 8)))
    (f := fun u => t v u) (a := v) (Finset.mem_univ v)
  have herase : (∑ u ∈ (Finset.univ : Finset (Fin 8)).erase v, t v u)
      = ∑ u : Fin 8, if u ≠ v then t v u else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext u
    simp [eq_comm, and_comm]
  rw [herase, hrow v, hdiag v] at h
  linarith

private lemma row_off_sq (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 3) (hsq : ∀ i j, ∑ k, t i k * t k j = 8 * t i j)
    (v : Fin 8) :
    (∑ u : Fin 8, if u ≠ v then (t v u) ^ 2 else 0) = 15 := by
  have hself := hsq v v
  have hcalc : (∑ k : Fin 8, t v k * t k v) = ∑ k : Fin 8, (t v k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [htsym k v, sq]
  rw [hcalc, hdiag v] at hself
  have hdiag_sq : (∑ k : Fin 8, (t v k) ^ 2)
      = (∑ k : Fin 8, if k ≠ v then (t v k) ^ 2 else 0) + (t v v) ^ 2 := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 8)))
      (f := fun k => (t v k) ^ 2) (a := v) (Finset.mem_univ v)
    have herase : (∑ k ∈ (Finset.univ : Finset (Fin 8)).erase v, (t v k) ^ 2)
        = ∑ k : Fin 8, if k ≠ v then (t v k) ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp [eq_comm, and_comm]
    rw [herase] at h
    linarith
  rw [hdiag_sq, hdiag v] at hself
  norm_num at hself
  have hconv : (∑ x : Fin 8, if x = v then (0 : ℝ) else (t v x) ^ 2)
      = ∑ x : Fin 8, if x ≠ v then (t v x) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x = v <;> simp [h]
  rw [hconv] at hself
  linarith

private lemma sum_Rpair_double_eq (a b : Fin 8) (hab : a ≠ b)
    (f : Fin 8 → Fin 8 → ℝ) (hfsym : ∀ i j, f i j = f j i) :
    (∑ c ∈ Rpair a b, ∑ d ∈ Rpair a b, if c ≠ d then f c d else 0)
      = (∑ i, ∑ j, if i ≠ j then f i j else 0)
        - 2 * (∑ u ∈ Rpair a b, f a u)
        - 2 * (∑ u ∈ Rpair a b, f b u)
        - 2 * f a b := by
  classical
  let R := Rpair a b
  let G : Fin 8 → ℝ := fun i => ∑ j, if i ≠ j then f i j else 0
  have hT : (∑ i, ∑ j, if i ≠ j then f i j else 0) = ∑ i, G i := rfl
  have hsplit : (∑ i, G i) = (∑ i ∈ R, G i) + G a + G b := by
    have h := sum_Rpair_eq a b hab G
    linarith
  have hGa : G a = (∑ u ∈ R, f a u) + f a b := by
    have h := sum_Rpair_eq a b hab (fun u => if a ≠ u then f a u else 0)
    have h_a : (if a ≠ a then f a a else 0) = 0 := by simp
    have h_b : (if a ≠ b then f a b else 0) = f a b := by simp [hab]
    have haR : (∑ u ∈ Rpair a b, (if a ≠ u then f a u else 0))
        = ∑ u ∈ Rpair a b, f a u := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hau : a ≠ u := fun h => (mem_Rpair.mp hu).1 h.symm
      simp [hau]
    rw [h_a, h_b, haR] at h
    unfold G
    linarith
  have hGb : G b = (∑ u ∈ R, f b u) + f b a := by
    have h := sum_Rpair_eq a b hab (fun u => if b ≠ u then f b u else 0)
    have h_a : (if b ≠ a then f b a else 0) = f b a := by simp [hab.symm]
    have h_b : (if b ≠ b then f b b else 0) = 0 := by simp
    have hbR : (∑ u ∈ Rpair a b, (if b ≠ u then f b u else 0))
        = ∑ u ∈ Rpair a b, f b u := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hbu : b ≠ u := fun h => (mem_Rpair.mp hu).2 h.symm
      simp [hbu]
    rw [h_a, h_b, hbR] at h
    unfold G
    linarith
  have hRsum : (∑ i ∈ R, G i)
      = (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then f c d else 0)
        + (∑ i ∈ R, f i a) + (∑ i ∈ R, f i b) := by
    have hrow : ∀ i ∈ R, G i = (∑ d ∈ R, if i ≠ d then f i d else 0) + f i a + f i b := by
      intro i hi
      have h := sum_Rpair_eq a b hab (fun d => if i ≠ d then f i d else 0)
      have hia : i ≠ a := (mem_Rpair.mp hi).1
      have hib : i ≠ b := (mem_Rpair.mp hi).2
      have h1 : (if i ≠ a then f i a else 0) = f i a := by simp [hia]
      have h2 : (if i ≠ b then f i b else 0) = f i b := by simp [hib]
      rw [h1, h2] at h
      unfold G
      linarith
    calc
      (∑ i ∈ R, G i)
          = ∑ i ∈ R, ((∑ d ∈ R, if i ≠ d then f i d else 0) + f i a + f i b) := by
            refine Finset.sum_congr rfl fun i hi => hrow i hi
      _ = (∑ i ∈ R, ∑ d ∈ R, if i ≠ d then f i d else 0)
            + (∑ i ∈ R, f i a) + (∑ i ∈ R, f i b) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hfa : (∑ i ∈ R, f i a) = ∑ u ∈ R, f a u := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfsym i a]
  have hfb : (∑ i ∈ R, f i b) = ∑ u ∈ R, f b u := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfsym i b]
  have hba : f b a = f a b := hfsym b a
  rw [hT, hsplit, hGa, hGb, hRsum, hfa, hfb, hba]
  ring
private lemma sum_R_t_row_left (t : Fin 8 → Fin 8 → ℝ) (hdiag : ∀ i, t i i = 3)
    (hrow : ∀ i, ∑ j, t i j = 0) (a b : Fin 8) (hab : a ≠ b) :
    ∑ u ∈ Rpair a b, t a u = -3 - t a b := by
  rw [sum_Rpair_eq a b hab (fun u => t a u), hrow a, hdiag a]
  ring

private lemma sum_R_t_row_right (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 3) (hrow : ∀ i, ∑ j, t i j = 0) (a b : Fin 8) (hab : a ≠ b) :
    ∑ u ∈ Rpair a b, t b u = -3 - t a b := by
  rw [sum_Rpair_eq a b hab (fun u => t b u), hrow b, hdiag b, htsym b a]
  ring

private lemma sum_R_t_row_sq_left (t : Fin 8 → Fin 8 → ℝ) (hdiag : ∀ i, t i i = 3)
    (hself : ∀ i, ∑ j, (t i j) ^ 2 = 24) (a b : Fin 8) (hab : a ≠ b) :
    ∑ u ∈ Rpair a b, (t a u) ^ 2 = 15 - (t a b) ^ 2 := by
  rw [sum_Rpair_eq a b hab (fun u => (t a u) ^ 2), hself a, hdiag a]
  norm_num

private lemma sum_R_t_row_sq_right (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 3) (hself : ∀ i, ∑ j, (t i j) ^ 2 = 24)
    (a b : Fin 8) (hab : a ≠ b) :
    ∑ u ∈ Rpair a b, (t b u) ^ 2 = 15 - (t a b) ^ 2 := by
  have h := sum_Rpair_eq a b hab (fun u => (t b u) ^ 2)
  rw [hself b, hdiag b] at h
  have hsym : (t b a) ^ 2 = (t a b) ^ 2 := by rw [htsym b a]
  rw [hsym] at h
  linarith

private lemma sum_R_t_cross (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 3) (hsq : ∀ i j, ∑ k, t i k * t k j = 8 * t i j)
    (a b : Fin 8) (hab : a ≠ b) :
    ∑ u ∈ Rpair a b, t a u * t b u = 2 * t a b := by
  have h := sum_Rpair_eq a b hab (fun u => t a u * t b u)
  have hall : (∑ u : Fin 8, t a u * t b u) = 8 * t a b := by
    have h2 : (∑ u : Fin 8, t a u * t b u) = ∑ u : Fin 8, t a u * t u b := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [htsym u b]
    rw [h2, hsq a b]
  rw [hall, hdiag a, hdiag b, htsym b a] at h
  linarith

private lemma total_offdiag_t (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 3) (hrow : ∀ i, ∑ j, t i j = 0) :
    (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then t i j else 0) = -24 := by
  have htotal : (∑ i : Fin 8, ∑ j : Fin 8, t i j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact hrow i
  have hdiag_sum : (∑ i : Fin 8, t i i) = 24 := by
    calc
      (∑ i : Fin 8, t i i) = ∑ _i : Fin 8, (3 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => hdiag i
      _ = 24 := by norm_num
  rw [sum_offdiag_eq_total_sub_diag t, htotal, hdiag_sum]
  norm_num

private lemma total_offdiag_t_sq (t : Fin 8 → Fin 8 → ℝ)
    (hself : ∀ i, ∑ j, (t i j) ^ 2 = 24) (hdiag : ∀ i, t i i = 3) :
    (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then (t i j) ^ 2 else 0) = 120 := by
  have htotal : (∑ i : Fin 8, ∑ j : Fin 8, (t i j) ^ 2) = 192 := by
    calc
      (∑ i : Fin 8, ∑ j : Fin 8, (t i j) ^ 2) = ∑ _i : Fin 8, (24 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => hself i
      _ = 192 := by norm_num
  have hdiag_sum : (∑ i : Fin 8, (t i i) ^ 2) = 72 := by
    calc
      (∑ i : Fin 8, (t i i) ^ 2) = ∑ _i : Fin 8, ((3 : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdiag i]
      _ = 72 := by norm_num
  rw [sum_offdiag_eq_total_sub_diag (fun i j => (t i j) ^ 2), htotal, hdiag_sum]
  norm_num

private lemma sum_R_double_t (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 3) (hrow : ∀ i, ∑ j, t i j = 0)
    (a b : Fin 8) (hab : a ≠ b) :
    (∑ c ∈ Rpair a b, ∑ d ∈ Rpair a b, if c ≠ d then t c d else 0)
      = -12 + 2 * t a b := by
  rw [sum_Rpair_double_eq a b hab t htsym, total_offdiag_t t htsym hdiag hrow,
    sum_R_t_row_left t hdiag hrow a b hab, sum_R_t_row_right t htsym hdiag hrow a b hab]
  ring

private lemma sum_R_double_t_sq (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 3) (hself : ∀ i, ∑ j, (t i j) ^ 2 = 24)
    (a b : Fin 8) (hab : a ≠ b) :
    (∑ c ∈ Rpair a b, ∑ d ∈ Rpair a b, if c ≠ d then (t c d) ^ 2 else 0)
      = 60 + 2 * (t a b) ^ 2 := by
  rw [sum_Rpair_double_eq a b hab (fun i j => (t i j) ^ 2) (by
        intro i j; rw [htsym i j]),
    total_offdiag_t_sq t hself hdiag,
    sum_R_t_row_sq_left t hdiag hself a b hab,
    sum_R_t_row_sq_right t htsym hdiag hself a b hab]
  ring
private lemma sum_R_row_ite_one (a b c : Fin 8) (hab : a ≠ b) (hc : c ∈ Rpair a b) :
    (∑ d ∈ Rpair a b, if c ≠ d then (1 : ℝ) else 0) = 5 := by
  let R := Rpair a b
  have hfilter : (∑ d ∈ R, if c ≠ d then (1 : ℝ) else 0)
      = ∑ d ∈ R.erase c, (1 : ℝ) := by
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp [R, Finset.mem_erase, eq_comm, and_comm]
  rw [hfilter]
  have hcard := card_Rpair hab
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [mul_one]
  rw [Finset.card_erase_of_mem hc, hcard]
  norm_num

private lemma sum_R_offdiag_left (a b : Fin 8) (hab : a ≠ b) (f : Fin 8 → ℝ) :
    (∑ c ∈ Rpair a b, ∑ d ∈ Rpair a b, if c ≠ d then f c else 0)
      = 5 * ∑ c ∈ Rpair a b, f c := by
  calc
    (∑ c ∈ Rpair a b, ∑ d ∈ Rpair a b, if c ≠ d then f c else 0)
        = ∑ c ∈ Rpair a b, f c * (∑ d ∈ Rpair a b, if c ≠ d then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          by_cases h : c ≠ d <;> simp [h]
    _ = ∑ c ∈ Rpair a b, f c * 5 := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [sum_R_row_ite_one a b c hab hc]
    _ = 5 * ∑ c ∈ Rpair a b, f c := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          ring

private lemma sum_R_offdiag_right (a b : Fin 8) (hab : a ≠ b) (f : Fin 8 → ℝ) :
    (∑ c ∈ Rpair a b, ∑ d ∈ Rpair a b, if c ≠ d then f d else 0)
      = 5 * ∑ c ∈ Rpair a b, f c := by
  calc
    (∑ c ∈ Rpair a b, ∑ d ∈ Rpair a b, if c ≠ d then f d else 0)
        = ∑ d ∈ Rpair a b, ∑ c ∈ Rpair a b, if c ≠ d then f d else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ d ∈ Rpair a b, ∑ c ∈ Rpair a b, if d ≠ c then f d else 0 := by
          refine Finset.sum_congr rfl fun d hd => ?_
          refine Finset.sum_congr rfl fun c hc => ?_
          by_cases h : c = d
          · simp [h]
          · have h' : d ≠ c := fun hh => h hh.symm
            simp [h, h']
    _ = 5 * ∑ d ∈ Rpair a b, f d := sum_R_offdiag_left a b hab f

private lemma sum_R_offdiag_const (a b : Fin 8) (hab : a ≠ b) :
    (∑ c ∈ Rpair a b, ∑ d ∈ Rpair a b, if c ≠ d then (1 : ℝ) else 0) = 30 := by
  rw [sum_R_offdiag_left a b hab (fun _ => (1 : ℝ))]
  have hcard := card_Rpair hab
  simp [hcard]
  norm_num

private lemma sum_R_offdiag_prod (a b : Fin 8) (hab : a ≠ b) (f : Fin 8 → ℝ) :
    (∑ c ∈ Rpair a b, ∑ d ∈ Rpair a b, if c ≠ d then f c * f d else 0)
      = (∑ c ∈ Rpair a b, f c) ^ 2 - ∑ c ∈ Rpair a b, (f c) ^ 2 := by
  have hpt : ∀ c d : Fin 8,
      (if c ≠ d then f c * f d else 0)
        = f c * f d - (if c = d then f c * f d else 0) := by
    intro c d
    by_cases h : c = d <;> simp [h]
  simp_rw [hpt]
  simp_rw [Finset.sum_sub_distrib]
  congr 1
  · rw [sq, Finset.sum_mul_sum]
  · have hdiag : (∑ c ∈ Rpair a b, ∑ d ∈ Rpair a b, if c = d then f c * f d else 0)
        = ∑ c ∈ Rpair a b, (f c) ^ 2 := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.sum_eq_single c]
      · simp [sq]
      · intro d hd hdc
        simp [show c ≠ d from Ne.symm hdc]
      · intro hcnot
        exact absurd hc hcnot
    rw [hdiag]
private lemma sum_R_t_offdiag_row (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 3) (hrow : ∀ i, ∑ j, t i j = 0)
    (a b c : Fin 8) (hab : a ≠ b) (hc : c ∈ Rpair a b) :
    (∑ d ∈ Rpair a b, if c ≠ d then t c d else 0)
      = -3 - (t a c + t b c) := by
  have h := sum_Rpair_eq a b hab (fun d => if c ≠ d then t c d else 0)
  have hca : c ≠ a := (mem_Rpair.mp hc).1
  have hcb : c ≠ b := (mem_Rpair.mp hc).2
  have hfa : (if c ≠ a then t c a else 0) = t a c := by
    simp [hca, htsym c a]
  have hfb : (if c ≠ b then t c b else 0) = t b c := by
    simp [hcb, htsym c b]
  have hrow' : (∑ d : Fin 8, if c ≠ d then t c d else 0) = -3 := by
    have h := row_off_sum t hdiag hrow c
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hcd : c = d
    · simp [hcd]
    · have hdc : d ≠ c := fun hh => hcd hh.symm
      simp [hcd, hdc]
  rw [hfa, hfb, hrow'] at h
  linarith

private lemma sum_xiEdge_sq_containing_pair (t : Fin 8 → Fin 8 → ℝ)
    (htsym : ∀ i j, t i j = t j i) (hdiag : ∀ i, t i i = 3)
    (hrow : ∀ i, ∑ j, t i j = 0) (hsq : ∀ i j, ∑ k, t i k * t k j = 8 * t i j)
    (hself : ∀ i, ∑ j, (t i j) ^ 2 = 24)
    (a b : Fin 8) (hab : a < b) :
    (∑ I ∈ fourSubsets, if a ∈ I ∧ b ∈ I then (xiEdge t I) ^ 2 else 0)
      = 162 - 28 * t a b - 2 * (t a b) ^ 2 := by
  classical
  have hne : a ≠ b := ne_of_lt hab
  let R := Rpair a b
  let x : ℝ := t a b
  let y : Fin 8 → ℝ := fun c => t a c + t b c
  rw [sum_fourSubsets_pair_eq a b hab (fun I => (xiEdge t I) ^ 2)]
  rw [sum_powersetCard_two_aux R (fun J => (xiEdge t (insert a (insert b J))) ^ 2)]
  have hxi : ∀ c d : Fin 8, c ∈ R → d ∈ R → c ≠ d →
      xiEdge t (insert a (insert b {c, d})) = x + y c + y d + t c d := by
    intro c d hc hd hcd
    have hca : c ≠ a := (mem_Rpair.mp hc).1
    have hcb : c ≠ b := (mem_Rpair.mp hc).2
    have hda : d ≠ a := (mem_Rpair.mp hd).1
    have hdb : d ≠ b := (mem_Rpair.mp hd).2
    rw [xiEdge_four_eq t htsym hne hca.symm hda.symm hcb.symm hdb.symm hcd]
    unfold x y
    ring
  have hinner : (∑ c ∈ R, ∑ d ∈ R,
      if c ≠ d then (xiEdge t (insert a (insert b {c, d}))) ^ 2 else 0)
      = ∑ c ∈ R, ∑ d ∈ R, if c ≠ d then (x + y c + y d + t c d) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd => ?_
    by_cases hcd : c ≠ d
    · rw [hxi c d hc hd hcd]
    · simp [hcd]
  rw [hinner]
  have hY1 : (∑ c ∈ R, y c) = -6 - 2 * x := by
    unfold y
    rw [Finset.sum_add_distrib,
      sum_R_t_row_left t hdiag hrow a b hne,
      sum_R_t_row_right t htsym hdiag hrow a b hne]
    unfold x
    ring
  have hY2 : (∑ c ∈ R, (y c) ^ 2) = 30 - 2 * x ^ 2 + 4 * x := by
    have hsqexp : ∀ c : Fin 8, (y c) ^ 2 = (t a c) ^ 2 + (t b c) ^ 2 + 2 * (t a c * t b c) := by
      intro c; unfold y; ring
    simp_rw [hsqexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_R_t_row_sq_left t hdiag hself a b hne,
      sum_R_t_row_sq_right t htsym hdiag hself a b hne,
      sum_R_t_cross t htsym hdiag hsq a b hne]
    unfold x
    ring
  have hlin : (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then t c d else 0) = -12 + 2 * x := by
    rw [sum_R_double_t t htsym hdiag hrow a b hne]
  have hsq2 : (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then (t c d) ^ 2 else 0)
      = 60 + 2 * x ^ 2 := by
    rw [sum_R_double_t_sq t htsym hdiag hself a b hne]
  let C : ℝ := ∑ c ∈ R, ∑ d ∈ R, if c ≠ d then y c * t c d else 0
  have hC : C = -3 * (∑ c ∈ R, y c) - ∑ c ∈ R, (y c) ^ 2 := by
    calc
      C = ∑ c ∈ R, y c * (∑ d ∈ R, if c ≠ d then t c d else 0) := by
            unfold C
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd => ?_
            by_cases hcd : c ≠ d <;> simp [hcd]
      _ = ∑ c ∈ R, y c * (-3 - y c) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [sum_R_t_offdiag_row t htsym hdiag hrow a b c hne hc]
      _ = ∑ c ∈ R, (-3 * y c - (y c) ^ 2) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            ring
      _ = -3 * (∑ c ∈ R, y c) - ∑ c ∈ R, (y c) ^ 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  let C' : ℝ := ∑ c ∈ R, ∑ d ∈ R, if c ≠ d then y d * t c d else 0
  have hC' : C' = C := by
    calc
      C' = ∑ d ∈ R, ∑ c ∈ R, if c ≠ d then y d * t c d else 0 := by
            unfold C'
            rw [Finset.sum_comm]
      _ = ∑ d ∈ R, ∑ c ∈ R, if d ≠ c then y d * t d c else 0 := by
            refine Finset.sum_congr rfl fun d hd => ?_
            refine Finset.sum_congr rfl fun c hc => ?_
            by_cases hcd : c = d
            · simp [hcd]
            · have hdc : d ≠ c := fun hh => hcd hh.symm
              simp [hcd, hdc, htsym c d]
      _ = C := by unfold C; rfl
  have hpoint : ∀ c d : Fin 8,
      (x + y c + y d + t c d) ^ 2
        = x ^ 2 + (y c) ^ 2 + (y d) ^ 2 + (t c d) ^ 2
          + 2 * x * y c + 2 * x * y d + 2 * x * t c d
          + 2 * y c * y d + 2 * y c * t c d + 2 * y d * t c d := by
    intro c d; ring
  have hsplit : ∀ c d : Fin 8,
      (if c ≠ d then
        (x ^ 2 + (y c) ^ 2 + (y d) ^ 2 + (t c d) ^ 2
          + 2 * x * y c + 2 * x * y d + 2 * x * t c d
          + 2 * y c * y d + 2 * y c * t c d + 2 * y d * t c d) else 0)
      = (if c ≠ d then x ^ 2 else 0)
        + (if c ≠ d then (y c) ^ 2 else 0)
        + (if c ≠ d then (y d) ^ 2 else 0)
        + (if c ≠ d then (t c d) ^ 2 else 0)
        + (if c ≠ d then 2 * x * y c else 0)
        + (if c ≠ d then 2 * x * y d else 0)
        + (if c ≠ d then 2 * x * t c d else 0)
        + (if c ≠ d then 2 * y c * y d else 0)
        + (if c ≠ d then 2 * y c * t c d else 0)
        + (if c ≠ d then 2 * y d * t c d else 0) := by
    intro c d
    by_cases hcd : c ≠ d <;> simp [hcd]
  have t1 : (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then x ^ 2 else 0) = x ^ 2 * 30 := by
    rw [← sum_R_offdiag_const a b hne]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd => ?_
    by_cases hcd : c ≠ d <;> simp [hcd]
  have t2 : (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then (y c) ^ 2 else 0)
      = 5 * (∑ c ∈ R, (y c) ^ 2) :=
    sum_R_offdiag_left a b hne (fun c => (y c) ^ 2)
  have t3 : (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then (y d) ^ 2 else 0)
      = 5 * (∑ c ∈ R, (y c) ^ 2) :=
    sum_R_offdiag_right a b hne (fun c => (y c) ^ 2)
  have t4 : (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then (t c d) ^ 2 else 0)
      = 60 + 2 * x ^ 2 := hsq2
  have t5 : (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * x * y c else 0)
      = 10 * x * (∑ c ∈ R, y c) := by
    have h := sum_R_offdiag_left a b hne (fun c => 2 * x * y c)
    have hsum : (∑ c ∈ R, 2 * x * y c) = 2 * x * (∑ c ∈ R, y c) := by
      rw [Finset.mul_sum]
    calc
      (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * x * y c else 0)
          = 5 * ∑ c ∈ R, 2 * x * y c := h
      _ = 5 * (2 * x * (∑ c ∈ R, y c)) := by rw [hsum]
      _ = 10 * x * (∑ c ∈ R, y c) := by ring
  have t6 : (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * x * y d else 0)
      = 10 * x * (∑ c ∈ R, y c) := by
    have h := sum_R_offdiag_right a b hne (fun c => 2 * x * y c)
    have hsum : (∑ c ∈ R, 2 * x * y c) = 2 * x * (∑ c ∈ R, y c) := by
      rw [Finset.mul_sum]
    calc
      (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * x * y d else 0)
          = 5 * ∑ c ∈ R, 2 * x * y c := h
      _ = 5 * (2 * x * (∑ c ∈ R, y c)) := by rw [hsum]
      _ = 10 * x * (∑ c ∈ R, y c) := by ring
  have t7 : (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * x * t c d else 0)
      = 2 * x * (-12 + 2 * x) := by
    rw [← hlin]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd => ?_
    by_cases hcd : c ≠ d <;> simp [hcd]
  have t8 : (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * y c * y d else 0)
      = 2 * ((∑ c ∈ R, y c) ^ 2 - ∑ c ∈ R, (y c) ^ 2) := by
    have h := sum_R_offdiag_prod a b hne y
    calc
      (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * y c * y d else 0)
          = 2 * (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then y c * y d else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd => ?_
            by_cases hcd : c ≠ d
            · simp [hcd]; ring
            · simp [hcd]
      _ = 2 * ((∑ c ∈ R, y c) ^ 2 - ∑ c ∈ R, (y c) ^ 2) := by rw [h]
  have t9 : (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * y c * t c d else 0) = 2 * C := by
    unfold C
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    by_cases hcd : c ≠ d
    · simp [hcd]; ring
    · simp [hcd]
  have t10 : (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * y d * t c d else 0) = 2 * C := by
    have h := congrArg (fun z : ℝ => 2 * z) hC'
    -- C' = C so 2*C'=2*C; rewrite LHS as 2*C'
    have hL : (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * y d * t c d else 0) = 2 * C' := by
      unfold C'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      by_cases hcd : c ≠ d
      · simp [hcd]; ring
      · simp [hcd]
    rw [hL, hC']
  have hO : (∑ c ∈ R, ∑ d ∈ R,
      if c ≠ d then (x + y c + y d + t c d) ^ 2 else 0) = 324 - 56 * x - 4 * x ^ 2 := by
    have hsum_eq :
        (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then (x + y c + y d + t c d) ^ 2 else 0)
          = (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then x ^ 2 else 0)
            + (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then (y c) ^ 2 else 0)
            + (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then (y d) ^ 2 else 0)
            + (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then (t c d) ^ 2 else 0)
            + (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * x * y c else 0)
            + (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * x * y d else 0)
            + (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * x * t c d else 0)
            + (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * y c * y d else 0)
            + (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * y c * t c d else 0)
            + (∑ c ∈ R, ∑ d ∈ R, if c ≠ d then 2 * y d * t c d else 0) := by
      simp_rw [hpoint]
      simp_rw [hsplit]
      simp_rw [Finset.sum_add_distrib]
    rw [hsum_eq, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10,
      hC, hY1, hY2]
    ring
  rw [hO]
  unfold x
  ring
private lemma edge_sum_t (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 3) (hrow : ∀ i, ∑ j, t i j = 0) :
    (∑ p ∈ edgeSet, t p.1 p.2) = -12 := by
  have h := sum_offdiag_eq_two_edge t htsym
  have htot := total_offdiag_t t htsym hdiag hrow
  linarith

private lemma edge_sq_t (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 3) (hself : ∀ i, ∑ j, (t i j) ^ 2 = 24) :
    (∑ p ∈ edgeSet, (t p.1 p.2) ^ 2) = 60 := by
  have h := sum_offdiag_eq_two_edge (fun i j => (t i j) ^ 2) (by
    intro i j; rw [htsym i j])
  have htot := total_offdiag_t_sq t hself hdiag
  linarith

private lemma sum_xiEdge_cube (t : Fin 8 → Fin 8 → ℝ) (htsym : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 3) (hrow : ∀ i, ∑ j, t i j = 0)
    (hsq : ∀ i j, ∑ k, t i k * t k j = 8 * t i j)
    (hself : ∀ i, ∑ j, (t i j) ^ 2 = 24) :
    (∑ I ∈ fourSubsets, (xiEdge t I) ^ 3)
      = -3624 - 2 * (∑ p ∈ edgeSet, (t p.1 p.2) ^ 3) := by
  classical
  have hE1 := edge_sum_t t htsym hdiag hrow
  have hE2 := edge_sq_t t htsym hdiag hself
  calc
    (∑ I ∈ fourSubsets, (xiEdge t I) ^ 3)
        = ∑ I ∈ fourSubsets, ∑ p ∈ edgeSet,
            (if p.1 ∈ I ∧ p.2 ∈ I then t p.1 p.2 else 0) * (xiEdge t I) ^ 2 := by
          refine Finset.sum_congr rfl fun I _ => ?_
          have hxi : xiEdge t I
              = ∑ p ∈ edgeSet, if p.1 ∈ I ∧ p.2 ∈ I then t p.1 p.2 else 0 := rfl
          rw [show (xiEdge t I) ^ 3 = xiEdge t I * (xiEdge t I) ^ 2 by ring, hxi,
            Finset.sum_mul]
    _ = ∑ p ∈ edgeSet, ∑ I ∈ fourSubsets,
            (if p.1 ∈ I ∧ p.2 ∈ I then t p.1 p.2 else 0) * (xiEdge t I) ^ 2 := by
          rw [Finset.sum_comm]
    _ = ∑ p ∈ edgeSet, t p.1 p.2 *
            (∑ I ∈ fourSubsets, if p.1 ∈ I ∧ p.2 ∈ I then (xiEdge t I) ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases h : p.1 ∈ I ∧ p.2 ∈ I <;> simp [h]
    _ = ∑ p ∈ edgeSet, t p.1 p.2 *
            (162 - 28 * t p.1 p.2 - 2 * (t p.1 p.2) ^ 2) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          rw [sum_xiEdge_sq_containing_pair t htsym hdiag hrow hsq hself p.1 p.2 hp']
    _ = 162 * (∑ p ∈ edgeSet, t p.1 p.2)
          - 28 * (∑ p ∈ edgeSet, (t p.1 p.2) ^ 2)
          - 2 * (∑ p ∈ edgeSet, (t p.1 p.2) ^ 3) := by
          have hpt : ∀ p : Fin 8 × Fin 8,
              t p.1 p.2 * (162 - 28 * t p.1 p.2 - 2 * (t p.1 p.2) ^ 2)
                = 162 * t p.1 p.2 - 28 * (t p.1 p.2) ^ 2 - 2 * (t p.1 p.2) ^ 3 := by
            intro p; ring
          simp_rw [hpt]
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = -3624 - 2 * (∑ p ∈ edgeSet, (t p.1 p.2) ^ 3) := by
          rw [hE1, hE2]
          ring
private lemma fourSubsets_card : fourSubsets.card = 70 := by
  unfold fourSubsets
  rw [Finset.card_powersetCard]
  norm_num [Nat.choose]

private lemma moment_eq_edge (X : Points 8) :
    moment X 3 = ∑ p ∈ edgeSet, (dGram X p.1 p.2) ^ 3 := by
  unfold moment Energy dot dGram
  have hfilter : ∀ i : Fin 8,
      (∑ j ∈ Finset.univ.filter (fun j => i < j), (⟪X i, X j⟫) ^ 3)
        = ∑ j : Fin 8, if i < j then (⟪X i, X j⟫) ^ 3 else 0 := by
    intro i
    rw [Finset.sum_filter]
  simp_rw [hfilter]
  rw [sum_lt_eq_edgeSet (fun i j => (⟪X i, X j⟫) ^ 3)]

private lemma t_cube_sum_eq (X : Points 8) :
    (∑ p ∈ edgeSet, ((fun i j => 3 * dGram X i j) p.1 p.2) ^ 3)
      = 27 * moment X 3 := by
  rw [moment_eq_edge X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  ring

private lemma fourMoment_three_eq (hM334 : M334) (hM301 : M301)
    (X : Points 8) (hX : design8 X) :
    fourMoment X 3 = 789 / 128 - 27 * moment X 3 / 512 := by
  classical
  let t : Fin 8 → Fin 8 → ℝ := fun i j => 3 * dGram X i j
  obtain ⟨htsym, hdiag, hrow, hsq, hself⟩ := t_props_of_design8 hM301 X hX
  have hunit : UnitPoints X := hX.1.2
  have hH (I : Finset (Fin 8)) (hI : I ∈ fourSubsets) :
      fourHeight X I = 3 / 4 + xiEdge t I / 8 := by
    have hcardI : I.card = 4 := by simpa [fourSubsets] using hI
    exact fourHeight_eq_xiEdge X hunit I hcardI
  have hcard4 : fourSubsets.card = 70 := fourSubsets_card
  have hm1 : fourMoment X 1 = 15 := (hM334 X hX).1
  have hm2 : fourMoment X 2 = 9 := (hM334 X hX).2.1
  have hsumH : (∑ I ∈ fourSubsets, fourHeight X I) = 30 := by
    unfold fourMoment at hm1
    simp only [pow_one] at hm1
    linarith
  have hsumH2 : (∑ I ∈ fourSubsets, fourHeight X I ^ 2) = 18 := by
    unfold fourMoment at hm2
    linarith
  have hxi1 : (∑ I ∈ fourSubsets, xiEdge t I) = -180 := by
    have hcalc : (∑ I ∈ fourSubsets, fourHeight X I)
        = (fourSubsets.card : ℝ) * (3 / 4 : ℝ)
          + (∑ I ∈ fourSubsets, xiEdge t I) / 8 := by
      calc
        (∑ I ∈ fourSubsets, fourHeight X I)
            = ∑ I ∈ fourSubsets, (3 / 4 + xiEdge t I / 8) := by
              refine Finset.sum_congr rfl fun I hI => hH I hI
        _ = (∑ I ∈ fourSubsets, (3 / 4 : ℝ))
              + (∑ I ∈ fourSubsets, xiEdge t I / 8) := by
              rw [Finset.sum_add_distrib]
        _ = (fourSubsets.card : ℝ) * (3 / 4 : ℝ)
              + (∑ I ∈ fourSubsets, xiEdge t I) / 8 := by
              have hconst : (∑ I ∈ fourSubsets, (3 / 4 : ℝ))
                  = (fourSubsets.card : ℝ) * (3 / 4 : ℝ) := by simp
              have hdiv : (∑ I ∈ fourSubsets, xiEdge t I / 8)
                  = (∑ I ∈ fourSubsets, xiEdge t I) / 8 := by
                rw [← Finset.sum_div]
              rw [hconst, hdiv]
    rw [hsumH, hcard4] at hcalc
    norm_num at hcalc
    linarith
  have hxi2 : (∑ I ∈ fourSubsets, (xiEdge t I) ^ 2) = 792 := by
    have hcalc : (∑ I ∈ fourSubsets, fourHeight X I ^ 2)
        = (fourSubsets.card : ℝ) * ((3 / 4 : ℝ) ^ 2)
          + (3 / 16) * (∑ I ∈ fourSubsets, xiEdge t I)
          + (1 / 64) * (∑ I ∈ fourSubsets, (xiEdge t I) ^ 2) := by
      calc
        (∑ I ∈ fourSubsets, fourHeight X I ^ 2)
            = ∑ I ∈ fourSubsets,
                ((3 / 4 : ℝ) ^ 2 + (3 / 16) * xiEdge t I
                  + (1 / 64) * (xiEdge t I) ^ 2) := by
              refine Finset.sum_congr rfl fun I hI => ?_
              rw [hH I hI]
              ring
        _ = (∑ I ∈ fourSubsets, ((3 / 4 : ℝ) ^ 2))
              + (3 / 16) * (∑ I ∈ fourSubsets, xiEdge t I)
              + (1 / 64) * (∑ I ∈ fourSubsets, (xiEdge t I) ^ 2) := by
              simp_rw [Finset.sum_add_distrib]
              simp_rw [← Finset.mul_sum]
        _ = (fourSubsets.card : ℝ) * ((3 / 4 : ℝ) ^ 2)
              + (3 / 16) * (∑ I ∈ fourSubsets, xiEdge t I)
              + (1 / 64) * (∑ I ∈ fourSubsets, (xiEdge t I) ^ 2) := by
              have hconst : (∑ I ∈ fourSubsets, ((3 / 4 : ℝ) ^ 2))
                  = (fourSubsets.card : ℝ) * ((3 / 4 : ℝ) ^ 2) := by simp
              rw [hconst]
    rw [hsumH2, hcard4, hxi1] at hcalc
    norm_num at hcalc
    linarith
  have hxi3 := sum_xiEdge_cube t htsym hdiag hrow hsq hself
  have hcube_t := t_cube_sum_eq X
  have hsumH3 : (∑ I ∈ fourSubsets, fourHeight X I ^ 3)
      = (fourSubsets.card : ℝ) * ((3 / 4 : ℝ) ^ 3)
        + (27 / 128) * (∑ I ∈ fourSubsets, xiEdge t I)
        + (9 / 256) * (∑ I ∈ fourSubsets, (xiEdge t I) ^ 2)
        + (1 / 512) * (∑ I ∈ fourSubsets, (xiEdge t I) ^ 3) := by
    calc
      (∑ I ∈ fourSubsets, fourHeight X I ^ 3)
          = ∑ I ∈ fourSubsets,
              ((3 / 4 : ℝ) ^ 3 + (27 / 128) * xiEdge t I
                + (9 / 256) * (xiEdge t I) ^ 2
                + (1 / 512) * (xiEdge t I) ^ 3) := by
            refine Finset.sum_congr rfl fun I hI => ?_
            rw [hH I hI]
            ring
      _ = (∑ I ∈ fourSubsets, ((3 / 4 : ℝ) ^ 3))
            + (27 / 128) * (∑ I ∈ fourSubsets, xiEdge t I)
            + (9 / 256) * (∑ I ∈ fourSubsets, (xiEdge t I) ^ 2)
            + (1 / 512) * (∑ I ∈ fourSubsets, (xiEdge t I) ^ 3) := by
            simp_rw [Finset.sum_add_distrib]
            simp_rw [← Finset.mul_sum]
      _ = (fourSubsets.card : ℝ) * ((3 / 4 : ℝ) ^ 3)
            + (27 / 128) * (∑ I ∈ fourSubsets, xiEdge t I)
            + (9 / 256) * (∑ I ∈ fourSubsets, (xiEdge t I) ^ 2)
            + (1 / 512) * (∑ I ∈ fourSubsets, (xiEdge t I) ^ 3) := by
            have hconst : (∑ I ∈ fourSubsets, ((3 / 4 : ℝ) ^ 3))
                = (fourSubsets.card : ℝ) * ((3 / 4 : ℝ) ^ 3) := by simp
            rw [hconst]
  have hfour3 : fourMoment X 3 = (∑ I ∈ fourSubsets, fourHeight X I ^ 3) / 2 := by
    unfold fourMoment
    rfl
  have hcube_t' : (∑ p ∈ edgeSet, (t p.1 p.2) ^ 3) = 27 * moment X 3 := by
    simpa [t] using t_cube_sum_eq X
  rw [hfour3, hsumH3, hxi1, hxi2, hxi3, hcard4, hcube_t']
  norm_num
  ring
private lemma edgeSet_card : edgeSet.card = 28 := by
  unfold edgeSet
  decide

private lemma fourMoment_three_lower (hM334 : M334) (hM301 : M301)
    (X : Points 8) (hX : capped8 X) :
    (63 / 10 : ℝ) ≤ fourMoment X 3 := by
  classical
  have hX8 : design8 X := hX.1
  have hcap : MaxLe X (1 / 3) := hX.2
  let t : Fin 8 → Fin 8 → ℝ := fun i j => 3 * dGram X i j
  obtain ⟨htsym, hdiag, hrow, hsq, hself⟩ := t_props_of_design8 hM301 X hX8
  have hE1 : (∑ p ∈ edgeSet, t p.1 p.2) = -12 := edge_sum_t t htsym hdiag hrow
  have hE2 : (∑ p ∈ edgeSet, (t p.1 p.2) ^ 2) = 60 := edge_sq_t t htsym hdiag hself
  have hE3 : (∑ p ∈ edgeSet, (t p.1 p.2) ^ 3) = 27 * moment X 3 := by
    simpa [t] using t_cube_sum_eq X
  have hsum_formula :
      (∑ p ∈ edgeSet, (1 - t p.1 p.2) * (t p.1 p.2 + 9 / 5) ^ 2)
        = -(27 * moment X 3) - (13 / 5) * 60 + (9 / 25) * (-12)
            + (edgeSet.card : ℝ) * (81 / 25) := by
    calc
      (∑ p ∈ edgeSet, (1 - t p.1 p.2) * (t p.1 p.2 + 9 / 5) ^ 2)
          = ∑ p ∈ edgeSet,
              (-(t p.1 p.2) ^ 3 - (13 / 5) * (t p.1 p.2) ^ 2
                + (9 / 25) * t p.1 p.2 + 81 / 25) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            ring
      _ = -(∑ p ∈ edgeSet, (t p.1 p.2) ^ 3)
            - (13 / 5) * (∑ p ∈ edgeSet, (t p.1 p.2) ^ 2)
            + (9 / 25) * (∑ p ∈ edgeSet, t p.1 p.2)
            + (edgeSet.card : ℝ) * (81 / 25) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            rw [Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = -(27 * moment X 3) - (13 / 5) * 60 + (9 / 25) * (-12)
            + (edgeSet.card : ℝ) * (81 / 25) := by
            rw [hE1, hE2, hE3]
  have hsum_formula' :
      (∑ p ∈ edgeSet, (1 - t p.1 p.2) * (t p.1 p.2 + 9 / 5) ^ 2)
        = -27 * moment X 3 - 348 / 5 := by
    rw [hsum_formula, edgeSet_card]
    ring
  have hnonneg_sum :
      0 ≤ ∑ p ∈ edgeSet, (1 - t p.1 p.2) * (t p.1 p.2 + 9 / 5) ^ 2 := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hle : dGram X p.1 p.2 ≤ 1 / 3 := hcap p.1 p.2 hp'
    have hle1 : t p.1 p.2 ≤ 1 := by
      unfold t
      nlinarith
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hrewrite :
      fourMoment X 3
        = 63 / 10 + (1 / 512) *
            (∑ p ∈ edgeSet, (1 - t p.1 p.2) * (t p.1 p.2 + 9 / 5) ^ 2) := by
    rw [fourMoment_three_eq hM334 hM301 X hX8, hsum_formula']
    ring
  have hnonneg_scaled : 0 ≤ (1 / 512) *
      (∑ p ∈ edgeSet, (1 - t p.1 p.2) * (t p.1 p.2 + 9 / 5) ^ 2) :=
    mul_nonneg (by norm_num) hnonneg_sum
  linarith

private lemma bestHeight_lower (hM334 : M334) (hM301 : M301)
    (X : Points 8) (hX : capped8 X) (h : ℝ) (hb : bestHeight X h) :
    (3 / 4 : ℝ) ≤ h := by
  classical
  have hX8 : design8 X := hX.1
  have hcard4 : fourSubsets.card = 70 := fourSubsets_card
  have hm1 : fourMoment X 1 = 15 := (hM334 X hX8).1
  have hm2 : fourMoment X 2 = 9 := (hM334 X hX8).2.1
  have hsumH : (∑ I ∈ fourSubsets, fourHeight X I) = 30 := by
    unfold fourMoment at hm1
    simp only [pow_one] at hm1
    linarith
  have hsumH2 : (∑ I ∈ fourSubsets, fourHeight X I ^ 2) = 18 := by
    unfold fourMoment at hm2
    linarith
  have hsumH3 : (∑ I ∈ fourSubsets, fourHeight X I ^ 3) = 2 * fourMoment X 3 := by
    unfold fourMoment
    ring
  have hnonneg : 0 ≤ ∑ I ∈ fourSubsets, (h - fourHeight X I) * (fourHeight X I - 1 / 5) ^ 2 := by
    refine Finset.sum_nonneg fun I hI => ?_
    exact mul_nonneg (sub_nonneg.mpr (hb.2 I hI)) (sq_nonneg _)
  have hexp : (∑ I ∈ fourSubsets, (h - fourHeight X I) * (fourHeight X I - 1 / 5) ^ 2)
      = (44 / 5) * h - (∑ I ∈ fourSubsets, fourHeight X I ^ 3) + 6 := by
    have hpoint : ∀ H : ℝ, (h - H) * (H - 1 / 5) ^ 2
        = h * H ^ 2 - (2 / 5) * h * H + (1 / 25) * h
          - H ^ 3 + (2 / 5) * H ^ 2 - (1 / 25) * H := by
      intro H; ring
    calc
      (∑ I ∈ fourSubsets, (h - fourHeight X I) * (fourHeight X I - 1 / 5) ^ 2)
          = ∑ I ∈ fourSubsets,
              (h * fourHeight X I ^ 2 - (2 / 5) * h * fourHeight X I
                + (1 / 25) * h - fourHeight X I ^ 3
                + (2 / 5) * fourHeight X I ^ 2
                - (1 / 25) * fourHeight X I) := by
            refine Finset.sum_congr rfl fun I hI => ?_
            rw [hpoint]
      _ = h * (∑ I ∈ fourSubsets, fourHeight X I ^ 2)
            - (2 / 5) * h * (∑ I ∈ fourSubsets, fourHeight X I)
            + (1 / 25) * h * (fourSubsets.card : ℝ)
            - (∑ I ∈ fourSubsets, fourHeight X I ^ 3)
            + (2 / 5) * (∑ I ∈ fourSubsets, fourHeight X I ^ 2)
            - (1 / 25) * (∑ I ∈ fourSubsets, fourHeight X I) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_add_distrib, Finset.sum_sub_distrib]
            rw [Finset.sum_const, nsmul_eq_mul]
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
            ring
      _ = (44 / 5) * h - (∑ I ∈ fourSubsets, fourHeight X I ^ 3) + 6 := by
            rw [hsumH, hsumH2, hcard4]
            ring
  have hlow := fourMoment_three_lower hM334 hM301 X hX
  rw [hexp, hsumH3] at hnonneg
  linarith
theorem verifiedM335 (hM334 : M334) (hM301 : M301) : M335 := by
  intro X hX
  have hX8 : design8 X := hX.1
  refine ⟨fourMoment_three_eq hM334 hM301 X hX8, ?_, ?_⟩
  · exact fourMoment_three_lower hM334 hM301 X hX
  · intro h hb
    exact bestHeight_lower hM334 hM301 X hX h hb

end Sphere.Proofs
