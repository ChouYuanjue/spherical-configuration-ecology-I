import SphereWork.M860.Support

/-!
# Incidences of repeated edges and ranks of rows

Every vertex has at least two neighbours. If the possible stress rows at
a vertex span at least two dimensions, the vertex has at least four neighbours.
-/

namespace Sphere.Proofs.M860
open Sphere.Tasks Module Classical
noncomputable section

private def incident (X : V) (i : I) : Finset C :=
  (repeatedEdges X).toFinset.filter fun e => i = e.val.1 ∨ i = e.val.2

def neighbors (X : V) (i : I) : Finset I :=
  (incident X i).image fun e => if i = e.val.1 then e.val.2 else e.val.1

private theorem left_mem {X : V} {e : C} (he : e ∈ repeatedEdges X) :
    e.val.2 ∈ neighbors X e.val.1 := by
  refine Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr
    ⟨Set.mem_toFinset.mpr he,Or.inl rfl⟩,?_⟩
  simp

private theorem right_mem {X : V} {e : C} (he : e ∈ repeatedEdges X) :
    e.val.1 ∈ neighbors X e.val.2 := by
  refine Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr
    ⟨Set.mem_toFinset.mpr he,Or.inr rfl⟩,?_⟩
  exact ite_eq_right e.property.ne.symm

private theorem delete_one {X : V} (hc : noCutVertex X) {i k : I} (hk : k ≠ i) :
    ∃ j ∈ neighbors X i, j ≠ k ∧ j ≠ i := by
  have hex : ∃ j : I, j ≠ k ∧ j ∉ ({i} : Set I) := by
    have hall : ∀ i k : I, ∃ j : I, j ≠ k ∧ j ≠ i := by decide
    exact hall i k
  obtain ⟨e,he,h₁,h₂,h|h⟩ :=
    hc k {i} (by simpa using hk) (Set.singleton_nonempty i) hex
  · have hi : e.val.1 = i := h.1
    exact ⟨e.val.2,hi ▸ left_mem he,h₂,h.2⟩
  · have hi : e.val.2 = i := h.1
    exact ⟨e.val.1,hi ▸ right_mem he,h₁,h.2⟩

theorem degree_two {X : V} (hc : noCutVertex X) (i : I) : 2 ≤ (neighbors X i).card := by
  obtain ⟨k,hk⟩ := exists_ne i
  obtain ⟨j,hj,_,hji⟩ := delete_one hc hk
  obtain ⟨l,hl,hlj,_⟩ := delete_one hc hji
  exact Finset.one_lt_card.mpr ⟨l,hl,j,hj,hlj⟩

theorem handshake (X : V) :
    ∑ i, (neighbors X i).card ≤ 2 * (repeatedEdges X).ncard := by
  let R := (repeatedEdges X).toFinset
  have both (i : I) (e : C) :
      (if i = e.val.1 ∨ i = e.val.2 then 1 else 0 : ℕ) =
        (if i = e.val.1 then 1 else 0) + (if i = e.val.2 then 1 else 0) := by
    have h := e.property.ne
    by_cases hi : i = e.val.1
    · simp [hi,h]
    · simp [hi]
  calc
    _ ≤ ∑ i, (incident X i).card :=
      Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = ∑ e ∈ R, ∑ i : I, (if i = e.val.1 ∨ i = e.val.2 then 1 else 0 : ℕ) := by
      simp only [incident,Finset.card_filter]
      exact Finset.sum_comm
    _ = _ := by
      simp only [both,Finset.sum_add_distrib]
      rw [Set.ncard_eq_toFinset_card']
      simp [R,two_mul]

def rows (X : V) (i : I) : Submodule ℝ W :=
  (family X).map (LinearMap.applyₗ (one i))

theorem row_mem {X : V} {M : Op} (h : M ∈ family X) (i : I) : M (one i) ∈ rows X i :=
  ⟨M,h,rfl⟩

theorem row_support {X : V} {M : Op} (hm : M ∈ family X)
    {i j : I} (hne : j ≠ i) (h : M (one i) j ≠ 0) : j ∈ neighbors X i := by
  obtain ⟨a,ha,rfl⟩ := family_mem hm
  rcases lt_or_gt_of_ne hne with hji|hij
  · let e : C := ⟨(j,i),hji⟩
    have he : a e ≠ 0 := (entry X a e).symm.trans_ne h
    exact right_mem (repeated_of_nonzero ha he)
  · let e : C := ⟨(i,j),hij⟩
    have he : a e ≠ 0 := (entry X a e).symm.trans_ne
      ((flip (stress_sym X a) j i).trans_ne h)
    exact left_mem (repeated_of_nonzero ha he)

def high (X : V) : Finset I := Finset.univ.filter fun i => 2 ≤ finrank ℝ (rows X i)

theorem low_rank {X : V} {i : I} (hi : i ∉ high X) : finrank ℝ (rows X i) ≤ 1 := by
  simp only [high, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  omega

private theorem degree_four (hM : M855) {X : V} (hx : smallSeven X)
    {i : I} (hi : i ∈ high X) : 4 ≤ (neighbors X i).card := by
  have hr (w) (hw : w ∈ rows X i) : relation X w := by
    obtain ⟨M,hm,rfl⟩ := hw
    exact family_relation hx hm _
  have hs (w) (hw : w ∈ rows X i) (j) (hj : j ∉ insert i (neighbors X i)) : w j = 0 := by
    obtain ⟨M,hm,rfl⟩ := hw
    simp only [Finset.mem_insert,not_or] at hj
    by_contra hh
    exact hj.2 (row_support hm hj.1 hh)
  have h := support_five hM hx (rows X i) (Finset.mem_filter.mp hi).2 hr hs
  have hh := Finset.card_insert_le i (neighbors X i)
  omega

private def baseline (X : V) (i : I) : ℕ := 2 + 2 * (if i ∈ high X then 1 else 0)

private theorem budget (hM : M855) {X : V} (hx : smallSeven X) (hc : noCutVertex X) :
    (∑ i, baseline X i) = 14 + 2 * (high X).card ∧
      ∀ i, baseline X i ≤ (neighbors X i).card := by
  constructor
  · simp [baseline, Finset.sum_add_distrib,mul_comm]
  intro i
  by_cases hi : i ∈ high X
  · simpa [baseline,hi] using degree_four hM hx hi
  · simpa [baseline,hi] using degree_two hc i

theorem high_bound (hM : M855) {X : V} (hx : smallSeven X) (hc : noCutVertex X)
    (hsmall : (repeatedEdges X).ncard ≤ 10) : (high X).card ≤ 3 := by
  obtain ⟨hs,hb⟩ := budget hM hx hc
  have h := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)).trans (handshake X)
  omega

theorem low_degree_bound (hM : M855) {X : V} (hx : smallSeven X) (hc : noCutVertex X)
    (hsmall : (repeatedEdges X).ncard ≤ 10) (hs : 3 ≤ (high X).card)
    {i : I} (hi : i ∉ high X) : (neighbors X i).card ≤ 2 := by
  obtain ⟨he,hb⟩ := budget hM hx hc
  by_contra! h
  have hb' : baseline X i < (neighbors X i).card := by simpa [baseline,hi] using h
  have hlt := (Finset.sum_lt_sum (fun j _ => hb j)
    ⟨i,Finset.mem_univ _,hb'⟩).trans_le (handshake X)
  omega

end
end Sphere.Proofs.M860
