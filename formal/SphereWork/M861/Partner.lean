import SphereWork.M861.Classes

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks

namespace SphereWork.M861

variable {X : Points 7}

/-- The class (fiber) of an edge under equality of Gram values. -/
def gramFiber (X : Points 7) (e : ChordIndex 7) : Finset (ChordIndex 7) :=
  Finset.univ.filter (fun h => gramEdges X h = gramEdges X e)

lemma mem_gramFiber {e h : ChordIndex 7} :
    h ∈ gramFiber X e ↔ gramEdges X h = gramEdges X e := by
  simp [gramFiber]

lemma card_gramFiber_le_two_of_no_triple
    (hno : ¬ ∃ t : ℝ, 3 ≤ {e : ChordIndex 7 | gramEdges X e = t}.ncard) :
    ∀ e, (gramFiber X e).card ≤ 2 := by
  intro e
  have hlt : ¬ 3 ≤ ({h : ChordIndex 7 | gramEdges X h = gramEdges X e}.ncard) := by
    intro h
    exact hno ⟨gramEdges X e, by
      have hset : {h : ChordIndex 7 | gramEdges X h = gramEdges X e} =
          {h : ChordIndex 7 | gramEdges X e = gramEdges X h} := by
        ext h; simp only [Set.mem_ofPred_eq]; exact eq_comm
      simpa [hset] using h⟩
  classical
  have hle : ({h : ChordIndex 7 | gramEdges X h = gramEdges X e}.ncard) ≤ 2 := by omega
  rw [Set.ncard_eq_toFinset_card'] at hle
  simpa [gramFiber, Set.toFinset_ofPred] using hle

/-- Among three elements in a set of cardinality at most two, two coincide. -/
lemma eq_of_mem_of_card_le_two {α : Type*} [DecidableEq α] {C : Finset α}
    (hC : C.card ≤ 2) {a b c : α} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  by_contra hbc
  have hsub : ({a, b, c} : Finset α) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa [eq_comm] using hbc
    · simp [hab, hac]
  have : ({a, b, c} : Finset α).card ≤ C.card := Finset.card_le_card hsub
  omega

/-- For an edge in a class of size at most two, the unique partner in its class (itself if singleton). -/
noncomputable def partner (X : Points 7) (e : ChordIndex 7) : ChordIndex 7 :=
  if h : ∃ h : ChordIndex 7, h ≠ e ∧ gramEdges X h = gramEdges X e then Classical.choose h else e

lemma partner_eq_of_exists (he : ∃ h : ChordIndex 7, h ≠ e ∧ gramEdges X h = gramEdges X e) :
    partner X e ≠ e ∧ gramEdges X (partner X e) = gramEdges X e := by
  have hspec := Classical.choose_spec he
  simp [partner, he, hspec]

lemma partner_eq_self_of_not_exists
    (he : ¬ ∃ h : ChordIndex 7, h ≠ e ∧ gramEdges X h = gramEdges X e) :
    partner X e = e := by
  simp [partner, he]

lemma partner_same (e : ChordIndex 7) :
    gramEdges X (partner X e) = gramEdges X e := by
  by_cases he : ∃ h : ChordIndex 7, h ≠ e ∧ gramEdges X h = gramEdges X e
  · exact (partner_eq_of_exists he).2
  · rw [partner_eq_self_of_not_exists he]

lemma partner_eq_of_same_ne (hcard : ∀ e, (gramFiber X e).card ≤ 2)
    {e h : ChordIndex 7} (hne : h ≠ e) (hsame : gramEdges X h = gramEdges X e) :
    partner X e = h := by
  have he : ∃ z : ChordIndex 7, z ≠ e ∧ gramEdges X z = gramEdges X e := ⟨h, hne, hsame⟩
  obtain ⟨hwe, hwsame⟩ := partner_eq_of_exists he
  have hwC : partner X e ∈ gramFiber X e := mem_gramFiber.2 hwsame
  have hhC : h ∈ gramFiber X e := mem_gramFiber.2 hsame
  have heC : e ∈ gramFiber X e := mem_gramFiber.2 rfl
  exact (eq_of_mem_of_card_le_two (hcard e) heC hhC hwC hne.symm hwe.symm).symm

lemma partner_involutive (hcard : ∀ e, (gramFiber X e).card ≤ 2) (e : ChordIndex 7) :
    partner X (partner X e) = e := by
  by_cases he : ∃ h : ChordIndex 7, h ≠ e ∧ gramEdges X h = gramEdges X e
  · obtain ⟨hne, hsame⟩ := partner_eq_of_exists he
    exact partner_eq_of_same_ne hcard hne.symm hsame.symm
  · rw [partner_eq_self_of_not_exists he, partner_eq_self_of_not_exists he]

noncomputable def edgePerm (X : Points 7) (hcard : ∀ e, (gramFiber X e).card ≤ 2) :
    Equiv.Perm (ChordIndex 7) where
  toFun := partner X
  invFun := partner X
  left_inv := partner_involutive hcard
  right_inv := partner_involutive hcard

lemma edgePerm_apply (hcard) (e : ChordIndex 7) :
    edgePerm X hcard e = partner X e := rfl

lemma gramEdges_edgePerm (hcard) (e : ChordIndex 7) :
    gramEdges X (edgePerm X hcard e) = gramEdges X e :=
  partner_same e

lemma edgePerm_involutive (hcard) (e : ChordIndex 7) :
    edgePerm X hcard (edgePerm X hcard e) = e :=
  partner_involutive hcard e

lemma edgePerm_same_or_self (hcard) {e h : ChordIndex 7}
    (heh : gramEdges X e = gramEdges X h) :
    h = e ∨ h = edgePerm X hcard e := by
  by_cases hne : h = e
  · exact Or.inl hne
  · right
    exact (partner_eq_of_same_ne hcard hne heh.symm).symm

/-- Coordinate permutation induced by the class partner. -/
noncomputable def swapOp (hcard : ∀ e, (gramFiber X e).card ≤ 2) :
    EdgeSpace 7 →ₗ[ℝ] EdgeSpace 7 where
  toFun b := fun e => b (edgePerm X hcard e)
  map_add' x y := by ext e; rfl
  map_smul' c x := by ext e; rfl

@[simp] lemma swapOp_apply (hcard) (b : EdgeSpace 7) (e : ChordIndex 7) :
    swapOp (X := X) hcard b e = b (edgePerm X hcard e) := rfl

lemma swapOp_involutive (hcard) (b : EdgeSpace 7) :
    swapOp (X := X) hcard (swapOp (X := X) hcard b) = b := by
  ext e
  simp [edgePerm_involutive hcard]

lemma swapOp_mem_edgeClasses (hcard) {b : EdgeSpace 7} (hb : b ∈ edgeClasses X) :
    swapOp (X := X) hcard b ∈ edgeClasses X := by
  rw [mem_edgeClasses_iff] at hb ⊢
  intro e h heh
  simp only [swapOp_apply]
  apply hb
  rw [gramEdges_edgePerm, gramEdges_edgePerm, heh]

/-- Averages over partner orbits are class-constant. -/
lemma avg_swap_mem_edgeClasses (hcard) (b : EdgeSpace 7) :
    (1 / 2 : ℝ) • (b + swapOp (X := X) hcard b) ∈ edgeClasses X := by
  rw [mem_edgeClasses_iff]
  intro e h heh
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, swapOp_apply]
  have hor := edgePerm_same_or_self hcard heh
  have hor' := edgePerm_same_or_self hcard heh.symm
  rcases hor with rfl | hEq
  · rfl
  · rw [hEq, edgePerm_involutive hcard e]
    ring

/-- The difference from its symmetry average is orthogonal to class-constant functions. -/
lemma sub_swap_orth_edgeClasses (hcard) (b c : EdgeSpace 7)
    (hc : c ∈ edgeClasses X) :
    edgeScalar (b - swapOp (X := X) hcard b) c = 0 := by
  rw [mem_edgeClasses_iff] at hc
  let p := edgePerm X hcard
  have hcperm : ∀ e, c (p e) = c e := by
    intro e
    exact hc (p e) e (gramEdges_edgePerm hcard e)
  have hsum : ∑ e : ChordIndex 7, b (p e) * c e = ∑ e : ChordIndex 7, b e * c e := by
    have h := Equiv.sum_comp p (fun z : ChordIndex 7 => b z * c (p z))
    -- h : ∑ i, b (p i) * c (p (p i)) = ∑ i, b i * c (p i)
    have hp2 : ∀ i, p (p i) = i := fun i => edgePerm_involutive hcard i
    simpa [p, hp2, hcperm] using h
  have hsplit := Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun e : ChordIndex 7 => b e * c e)
      (g := fun e : ChordIndex 7 => b (p e) * c e)
  have hgoal : ∑ e : ChordIndex 7, (b e - b (p e)) * c e = 0 := by
    calc
      ∑ e, (b e - b (p e)) * c e
          = ∑ e, (b e * c e - b (p e) * c e) := by
            apply Finset.sum_congr rfl
            intro e _
            ring
      _ = ∑ e, b e * c e - ∑ e, b (p e) * c e := by
            simpa using hsplit
      _ = 0 := by rw [hsum, sub_self]
  simpa [edgeScalar, Pi.sub_apply, swapOp_apply] using hgoal

/-- The orthogonal projection onto class-constant functions is the partner average. -/
lemma proj_edgeClasses_eq_avg (hcard) (b : EdgeSpace 7) :
    proj (edgeClasses X) b = (1 / 2 : ℝ) • (b + swapOp (X := X) hcard b) := by
  apply eq_proj_of_mem_orth
  · exact avg_swap_mem_edgeClasses hcard b
  · intro y hy
    have hsub := sub_swap_orth_edgeClasses hcard b y hy
    have hdiff : b - (1 / 2 : ℝ) • (b + swapOp (X := X) hcard b)
        = (1 / 2 : ℝ) • (b - swapOp (X := X) hcard b) := by
      ext e
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hdiff]
    have : edgeScalar ((1 / 2 : ℝ) • (b - swapOp (X := X) hcard b)) y
        = (1 / 2 : ℝ) * edgeScalar (b - swapOp (X := X) hcard b) y := by
      simp only [edgeScalar, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [this, hsub, mul_zero]

/-- Under the no-triple assumption, the reflection `2 P_S - I` is the partner coordinate swap. -/
lemma refl_edgeClasses_eq_swap (hcard) (b : EdgeSpace 7) :
    refl (edgeClasses X) b = swapOp (X := X) hcard b := by
  rw [refl_apply, proj_edgeClasses_eq_avg hcard b]
  ext e
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, swapOp_apply, smul_eq_mul]
  ring

end SphereWork.M861
