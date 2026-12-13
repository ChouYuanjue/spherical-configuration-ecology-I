import SphereTasks.Part1TamGraph

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped BigOperators

namespace M160Work

private lemma ncard_equiv_congr {α β : Type*} [Finite α] [Finite β]
    {s : Set α} {t : Set β} (e : α ≃ β) (h : ∀ a, a ∈ s ↔ e a ∈ t) :
    s.ncard = t.ncard :=
  Set.ncard_congr (fun a _ => e a)
    (fun a ha => (h a).mp ha)
    (fun _ _ _ _ heq => e.injective heq)
    (fun b hb => ⟨e.symm b, (h (e.symm b)).mpr (by simpa using hb), e.apply_symm_apply b⟩)

private lemma valency_relabel {n : ℕ} (G : Fin n → Fin n → Prop)
    (p : Equiv.Perm (Fin n)) (v : Fin n) :
    valency (relabel G p) v = valency G (p v) :=
  ncard_equiv_congr p fun _ => Iff.rfl

private lemma marked_relabel {n : ℕ} (G : Fin n → Fin n → Prop)
    (p : Equiv.Perm (Fin n)) (v i j : Fin n) :
    marked (relabel G p) v i j ↔ marked G (p v) (p i) (p j) := by
  simp only [marked, relabel, p.injective.ne_iff]
  constructor
  · rintro ⟨hij, hvi, hvj, hij' | ⟨z, hzv, hnvz, hiz, hjz⟩⟩
    · exact ⟨hij, hvi, hvj, Or.inl hij'⟩
    · exact ⟨hij, hvi, hvj, Or.inr ⟨p z, p.injective.ne hzv, hnvz, hiz, hjz⟩⟩
  · rintro ⟨hij, hvi, hvj, hij' | ⟨z, hzv, hnvz, hiz, hjz⟩⟩
    · exact ⟨hij, hvi, hvj, Or.inl hij'⟩
    · refine ⟨hij, hvi, hvj, Or.inr ⟨p.symm z, ?_, ?_, ?_, ?_⟩⟩
      · intro hz
        apply hzv
        simpa using congrArg p hz
      · simpa using hnvz
      · simpa using hiz
      · simpa using hjz

private lemma eligible_relabel {n : ℕ} (G : Fin n → Fin n → Prop)
    (hG : Eligible G) (p : Equiv.Perm (Fin n)) :
    Eligible (relabel G p) where
  loopless i := hG.loopless (p i)
  symmetric i j := hG.symmetric (p i) (p j)
  edge := by
    obtain ⟨i, j, hij⟩ := hG.edge
    exact ⟨p.symm i, p.symm j, by simpa [relabel] using hij⟩
  degrees i := by
    rw [valency_relabel]
    exact hG.degrees (p i)
  common i j hij := by
    rw [ncard_equiv_congr p (s := {z | relabel G p i z ∧ relabel G p j z})
      (t := {z | G (p i) z ∧ G (p j) z}) fun _ => Iff.rfl]
    exact hG.common (p i) (p j) (p.injective.ne hij)
  triangles v := by
    have htri := hG.triangles (p v)
    rw [valency_relabel]
    rw [ncard_equiv_congr (Equiv.prodCongr p p)
      (s := {e : Fin n × Fin n | relabel G p v e.1 ∧ relabel G p v e.2 ∧ relabel G p e.1 e.2})
      (t := {e : Fin n × Fin n | G (p v) e.1 ∧ G (p v) e.2 ∧ G e.1 e.2})
      fun _ => Iff.rfl]
    exact htri
  partners v i := by
    rw [ncard_equiv_congr p (s := {j | marked (relabel G p) v i j})
      (t := {j | marked G (p v) (p i) j}) fun j => marked_relabel G p v i j]
    exact hG.partners (p v) (p i)
  noTriple v hv i j l hij hjl hli := by
    rw [valency_relabel] at hv
    rw [marked_relabel] at hij hjl hli
    exact hG.noTriple (p v) hv (p i) (p j) (p l) hij hjl hli

end M160Work
open M160Work

theorem verifiedM160 : M160 := by
  intro n _hn G hG
  classical
  let S4 : Finset (Fin n) := Finset.univ.filter fun i => valency G i = 4
  let S3 : Finset (Fin n) := Finset.univ.filter fun i => valency G i = 3
  let S0 : Finset (Fin n) := Finset.univ.filter fun i => valency G i = 0
  let f : ℕ := S4.card
  let m3 : ℕ := S3.card
  let k : ℕ := f + m3
  have hpart_univ : S4 ∪ S3 ∪ S0 = Finset.univ := by
    ext i
    simp only [S4, S3, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hG.degrees i with h | h | h <;> simp [h]
  have hd43 : Disjoint S4 S3 :=
    Finset.disjoint_filter.mpr fun _ _ h4 h3 => by omega
  have hd430 : Disjoint (S4 ∪ S3) S0 :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ h4 h0 => by omega,
       Finset.disjoint_filter.mpr fun _ _ h3 h0 => by omega⟩
  have hk_eq : (S4 ∪ S3).card = k := by
    rw [Finset.card_union_of_disjoint hd43]
  have hn_eq : k + S0.card = n := by
    calc
      k + S0.card = (S4 ∪ S3).card + S0.card := by rw [hk_eq]
      _ = (S4 ∪ S3 ∪ S0).card := (Finset.card_union_of_disjoint hd430).symm
      _ = (Finset.univ : Finset (Fin n)).card := by rw [hpart_univ]
      _ = n := Fintype.card_fin n
  have hk_le : k ≤ n := by omega
  have hf_le : f ≤ k := Nat.le_add_right f m3
  have hval_card (v : Fin n) : valency G v = (Finset.univ.filter fun j => G v j).card := by
    unfold valency
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext j
    simp
  have hk_ge4 : 4 ≤ k := by
    obtain ⟨u, v, huv⟩ := hG.edge
    have hvu : 0 < valency G u := by
      rw [hval_card]
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩⟩
    have hu_deg : 3 ≤ valency G u := by
      rcases hG.degrees u with h | h | h <;> omega
    let N : Finset (Fin n) := Finset.univ.filter fun j => G u j
    have hN_card : N.card = valency G u := (hval_card u).symm
    have hu_nmem : u ∉ N := by
      intro hmem
      exact hG.loopless u (Finset.mem_filter.mp hmem).2
    have hsub : insert u N ⊆ S4 ∪ S3 := by
      intro w hw
      rw [Finset.mem_insert] at hw
      have hpos : valency G w ≠ 0 := by
        rcases hw with rfl | hw
        · omega
        · have hgw : G u w := (Finset.mem_filter.mp hw).2
          have hgwu : G w u := hG.symmetric u w hgw
          rw [hval_card]
          exact (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hgwu⟩⟩).ne'
      simp only [Finset.mem_union, S4, S3, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hG.degrees w with h | h | h <;> omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_nmem, hN_card, hk_eq] at hle
    omega
  have hparity : (k - f) % 2 = 0 := by
    have hsum_deg : ∑ i : Fin n, valency G i = 4 * f + 3 * m3 := by
      have hsplit : ∑ i : Fin n, valency G i =
          (∑ i ∈ S4, valency G i + ∑ i ∈ S3, valency G i) + ∑ i ∈ S0, valency G i := by
        rw [← Finset.sum_union hd43, ← Finset.sum_union hd430, hpart_univ]
      have h4 : ∑ i ∈ S4, valency G i = 4 * f := by
        calc
          ∑ i ∈ S4, valency G i = ∑ _i ∈ S4, 4 :=
            Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = 4 * f := by simp [f, mul_comm]
      have h3 : ∑ i ∈ S3, valency G i = 3 * m3 := by
        calc
          ∑ i ∈ S3, valency G i = ∑ _i ∈ S3, 3 :=
            Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = 3 * m3 := by simp [m3, mul_comm]
      have h0 : ∑ i ∈ S0, valency G i = 0 :=
        Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
      rw [hsplit, h4, h3, h0, add_zero]
    have hsum_edges :
        ∑ i : Fin n, valency G i = (Finset.univ.filter fun e : Fin n × Fin n => G e.1 e.2).card := by
      calc
        ∑ i : Fin n, valency G i
            = ∑ i : Fin n, (Finset.univ.filter fun j : Fin n => G i j).card :=
              Finset.sum_congr rfl fun i _ => hval_card i
        _ = ∑ i : Fin n, ∑ j : Fin n, (if G i j then 1 else 0) :=
              Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
        _ = ∑ e : Fin n × Fin n, (if G e.1 e.2 then 1 else 0) :=
              (Fintype.sum_prod_type fun e : Fin n × Fin n => if G e.1 e.2 then 1 else 0).symm
        _ = (Finset.univ.filter fun e : Fin n × Fin n => G e.1 e.2).card :=
              (Finset.card_filter _ _).symm
    let Eall := Finset.univ.filter fun e : Fin n × Fin n => G e.1 e.2
    let Elt := Finset.univ.filter fun e : Fin n × Fin n => G e.1 e.2 ∧ e.1 < e.2
    let Egt := Finset.univ.filter fun e : Fin n × Fin n => G e.1 e.2 ∧ e.2 < e.1
    have hE_union : Elt ∪ Egt = Eall := by
      ext e
      simp only [Elt, Egt, Eall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne : e.1 ≠ e.2 := fun heq => hG.loopless e.1 (heq ▸ h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
    have hE_disj : Disjoint Elt Egt :=
      Finset.disjoint_filter.mpr fun e _ ⟨_, h1⟩ ⟨_, h2⟩ => lt_asymm h1 h2
    have hE_eq : Elt.card = Egt.card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro e he
        simp only [Elt, Egt, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨hG.symmetric e.1 e.2 he.1, he.2⟩
      · intro e₁ _ e₂ _ heq
        ext <;> simp_all
      · intro e he
        simp only [Elt, Egt, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨(e.2, e.1), ⟨hG.symmetric e.1 e.2 he.1, he.2⟩, rfl⟩
    have hcard_even : Eall.card = 2 * Elt.card := by
      calc
        Eall.card = (Elt ∪ Egt).card := by rw [hE_union]
        _ = Elt.card + Egt.card := Finset.card_union_of_disjoint hE_disj
        _ = 2 * Elt.card := by omega
    have hpar : 4 * f + 3 * m3 = 2 * Elt.card :=
      hsum_deg.symm.trans (hsum_edges.trans hcard_even)
    have hksub : k - f = m3 := Nat.add_sub_cancel_left f m3
    rw [hksub]
    omega
  let e4 : Fin f ≃ S4 := (S4.orderIsoOfFin rfl).toEquiv
  let e3 : Fin m3 ≃ S3 := (S3.orderIsoOfFin rfl).toEquiv
  let e0 : Fin S0.card ≃ S0 := (S0.orderIsoOfFin rfl).toEquiv
  let fn : Fin n → Fin n := fun idx =>
    if h1 : idx.val < f then (e4 ⟨idx.val, h1⟩).1
    else if h2 : idx.val < k then (e3 ⟨idx.val - f, by omega⟩).1
    else (e0 ⟨idx.val - k, by omega⟩).1
  have hfn_inj : Function.Injective fn := by
    intro a b hab
    dsimp only [fn] at hab
    by_cases ha1 : a.val < f <;> by_cases hb1 : b.val < f
    · simp only [ha1, hb1, ↓reduceDIte] at hab
      have hidx := e4.injective (Subtype.ext hab)
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    · by_cases hb2 : b.val < k
      · simp only [ha1, hb1, hb2, ↓reduceDIte] at hab
        have hmem4 := (e4 ⟨a.val, ha1⟩).2
        have hmem3 := (e3 ⟨b.val - f, by omega⟩).2
        rw [hab] at hmem4
        have hv4 : valency G (e3 ⟨b.val - f, by omega⟩).1 = 4 := (Finset.mem_filter.mp hmem4).2
        have hv3 : valency G (e3 ⟨b.val - f, by omega⟩).1 = 3 := (Finset.mem_filter.mp hmem3).2
        omega
      · simp only [ha1, hb1, hb2, ↓reduceDIte] at hab
        have hmem4 := (e4 ⟨a.val, ha1⟩).2
        have hmem0 := (e0 ⟨b.val - k, by omega⟩).2
        rw [hab] at hmem4
        have hv4 : valency G (e0 ⟨b.val - k, by omega⟩).1 = 4 := (Finset.mem_filter.mp hmem4).2
        have hv0 : valency G (e0 ⟨b.val - k, by omega⟩).1 = 0 := (Finset.mem_filter.mp hmem0).2
        omega
    · by_cases ha2 : a.val < k
      · simp only [ha1, hb1, ha2, ↓reduceDIte] at hab
        have hmem3 := (e3 ⟨a.val - f, by omega⟩).2
        have hmem4 := (e4 ⟨b.val, hb1⟩).2
        rw [hab] at hmem3
        have hv3 : valency G (e4 ⟨b.val, hb1⟩).1 = 3 := (Finset.mem_filter.mp hmem3).2
        have hv4 : valency G (e4 ⟨b.val, hb1⟩).1 = 4 := (Finset.mem_filter.mp hmem4).2
        omega
      · simp only [ha1, hb1, ha2, ↓reduceDIte] at hab
        have hmem0 := (e0 ⟨a.val - k, by omega⟩).2
        have hmem4 := (e4 ⟨b.val, hb1⟩).2
        rw [hab] at hmem0
        have hv0 : valency G (e4 ⟨b.val, hb1⟩).1 = 0 := (Finset.mem_filter.mp hmem0).2
        have hv4 : valency G (e4 ⟨b.val, hb1⟩).1 = 4 := (Finset.mem_filter.mp hmem4).2
        omega
    · by_cases ha2 : a.val < k <;> by_cases hb2 : b.val < k
      · simp only [ha1, hb1, ha2, hb2, ↓reduceDIte] at hab
        have hidx := e3.injective (Subtype.ext hab)
        have hval := congrArg Fin.val hidx
        dsimp only at hval
        exact Fin.ext (by omega)
      · simp only [ha1, hb1, ha2, hb2, ↓reduceDIte] at hab
        have hmem3 := (e3 ⟨a.val - f, by omega⟩).2
        have hmem0 := (e0 ⟨b.val - k, by omega⟩).2
        rw [hab] at hmem3
        have hv3 : valency G (e0 ⟨b.val - k, by omega⟩).1 = 3 := (Finset.mem_filter.mp hmem3).2
        have hv0 : valency G (e0 ⟨b.val - k, by omega⟩).1 = 0 := (Finset.mem_filter.mp hmem0).2
        omega
      · simp only [ha1, hb1, ha2, hb2, ↓reduceDIte] at hab
        have hmem0 := (e0 ⟨a.val - k, by omega⟩).2
        have hmem3 := (e3 ⟨b.val - f, by omega⟩).2
        rw [hab] at hmem0
        have hv0 : valency G (e3 ⟨b.val - f, by omega⟩).1 = 0 := (Finset.mem_filter.mp hmem0).2
        have hv3 : valency G (e3 ⟨b.val - f, by omega⟩).1 = 3 := (Finset.mem_filter.mp hmem3).2
        omega
      · simp only [ha1, hb1, ha2, hb2, ↓reduceDIte] at hab
        have hidx := e0.injective (Subtype.ext hab)
        have hval := congrArg Fin.val hidx
        dsimp only at hval
        exact Fin.ext (by omega)
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj)
  refine ⟨k, f, hk_ge4, hk_le, hf_le, hparity, p, eligible_relabel G hG p, ?_⟩
  intro i
  rw [valency_relabel]
  simp only [p, Equiv.ofBijective_apply, requiredDegree, fn]
  split_ifs with h1 h2
  · exact (Finset.mem_filter.mp (e4 ⟨i.val, h1⟩).2).2
  · exact (Finset.mem_filter.mp (e3 ⟨i.val - f, by omega⟩).2).2
  · exact (Finset.mem_filter.mp (e0 ⟨i.val - k, by omega⟩).2).2

end Sphere.Proofs
