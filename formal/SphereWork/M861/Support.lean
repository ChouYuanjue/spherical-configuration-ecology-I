import SphereWork.M861.StressCore

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

namespace SphereWork.M861

/-- Basic consequences of the hypotheses of M855. -/
abbrev InnerLower (X : Points 7) : Prop :=
  ∀ t ∈ InnerValues X, -499/500 < t

abbrev FourFullRank (X : Points 7) : Prop :=
  ∀ i : Fin 4 → Fin 7, Function.Injective i → FullRank (X ∘ i)

lemma pair_linearIndependent {X : Points 7} (hconf : Configuration X)
    (hinner : InnerLower X) {i j : Fin 7} (hij : i ≠ j) :
    LinearIndependent ℝ ![X i, X j] := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  -- component equations from the sum over Fin 2
  have h0 : c 0 • X i + c 1 • X j = 0 := by
    simpa [Fin.sum_univ_two] using hsum
  have hXi_ne : X i ≠ 0 := by
    intro h
    have := hconf.2 i
    simp [h] at this
  have hXj_ne : X j ≠ 0 := by
    intro h
    have := hconf.2 j
    simp [h] at this
  have hc0_or : c 0 = 0 ∨ c 1 = 0 ∨ (c 0 ≠ 0 ∧ c 1 ≠ 0) := by
    by_cases h0' : c 0 = 0
    · exact Or.inl h0'
    · by_cases h1' : c 1 = 0
      · exact Or.inr (Or.inl h1')
      · exact Or.inr (Or.inr ⟨h0', h1'⟩)
  rcases hc0_or with hc0 | hc1 | ⟨hc0, hc1⟩
  · have : c 1 • X j = 0 := by simpa [hc0] using h0
    have hc1zero : c 1 = 0 := by
      rcases smul_eq_zero.mp this with h | h
      · exact h
      · exact (hXj_ne h).elim
    intro k
    fin_cases k <;> simp [hc0, hc1zero]
  · have : c 0 • X i = 0 := by simpa [hc1] using h0
    have hc0zero : c 0 = 0 := by
      rcases smul_eq_zero.mp this with h | h
      · exact h
      · exact (hXi_ne h).elim
    intro k
    fin_cases k <;> simp [hc0zero, hc1]
  · -- both nonzero: X i is a scalar multiple of X j
    have hci : c 0 ≠ 0 := hc0
    let r : ℝ := -(c 1 / c 0)
    have hXi_eq : X i = r • X j := by
      have h := h0
      have hc0' : c 0 • X i = -(c 1 • X j) := eq_neg_of_add_eq_zero_left h
      calc
        X i = (c 0)⁻¹ • (c 0 • X i) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
        _ = (c 0)⁻¹ • (-(c 1 • X j)) := by rw [hc0']
        _ = r • X j := by
          simp [r, smul_smul]
          ring_nf
    have hrnorm : ‖r‖ = 1 := by
      have h1 : ‖X i‖ = ‖r • X j‖ := by rw [hXi_eq]
      rw [norm_smul, hconf.2 i, hconf.2 j, mul_one] at h1
      exact h1.symm
    have hr_sq : r ^ 2 = 1 := by
      have := congrArg (fun x : ℝ => x ^ 2) hrnorm
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hr_cases : r = 1 ∨ r = -1 := by
      have hmul : (r - 1) * (r + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hmul with h | h
      · left; linarith
      · right; linarith
    have hinner_bound : -499/500 < ⟪X i, X j⟫ := by
      have hval : ⟪X i, X j⟫ ∈ InnerValues X := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact ⟨i, j, hlt, rfl⟩
        · exact ⟨j, i, hgt, (real_inner_comm (X i) (X j)).symm⟩
      exact hinner _ hval
    rcases hr_cases with hr | hr
    · have : X i = X j := by simpa [hr] using hXi_eq
      exact (hij (hconf.1 this)).elim
    · have : ⟪X i, X j⟫ = -1 := by
        rw [hXi_eq, hr]
        simp [hconf.2 j]
      linarith

/-- Canonical stress from a linear relation `∑ c_i X_i = 0`. -/
def relationStress (c : Fin 7 → ℝ) : EdgeSpace 7 :=
  edgeOfSym (fun i j => if i = j then 0 else c i * c j)

lemma relationStress_apply (c : Fin 7 → ℝ) (e : ChordIndex 7) :
    relationStress c e = c e.val.1 * c e.val.2 := by
  simp [relationStress, edgeOfSym, ne_of_lt e.property]

lemma relationStress_normalStress (X : Points 7) (c : Fin 7 → ℝ)
    (hrel : ∑ i : Fin 7, c i • X i = 0) :
    NormalStress X (relationStress c) := by
  classical
  apply normalStress_of_rowParallel
  intro i
  refine ⟨-(c i ^ 2), ?_⟩
  have hsym : ∀ a b : Fin 7,
      (fun a b : Fin 7 => if a = b then (0 : ℝ) else c a * c b) a b =
      (fun a b : Fin 7 => if a = b then (0 : ℝ) else c a * c b) b a := by
    intro a b
    by_cases h : a = b
    · subst h; simp
    · have hba : b ≠ a := Ne.symm h
      simp [h, hba, mul_comm]
  have hdiag : ∀ a : Fin 7,
      (fun a b : Fin 7 => if a = b then (0 : ℝ) else c a * c b) a a = 0 := by
    intro a; simp
  have hcoeff : ∀ j : Fin 7, symCoeff (relationStress c) i j =
      (if i = j then (0 : ℝ) else c i * c j) := by
    intro j
    simpa [relationStress] using symCoeff_edgeOfSym hsym hdiag i j
  unfold rowVec
  have hfirst :
      (∑ j : Fin 7, symCoeff (relationStress c) i j • X j) =
      ∑ j : Fin 7, (if j = i then (0 : ℝ) else c i * c j) • X j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hcoeff j]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hfirst]
  have herase :
      (∑ j : Fin 7, (if j = i then (0 : ℝ) else c i * c j) • X j) =
      ∑ j ∈ Finset.univ.erase i, (c i * c j) • X j := by
    rw [← Finset.sum_erase_add (s := Finset.univ)
      (f := fun j : Fin 7 => (if j = i then (0 : ℝ) else c i * c j) • X j)
      (Finset.mem_univ i)]
    have hi : (if i = i then (0 : ℝ) else c i * c i) • X i = 0 := by simp
    rw [hi, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hji]
  rw [herase]
  have hsplit := Finset.add_sum_erase (s := Finset.univ)
    (f := fun j : Fin 7 => (c i * c j) • X j) (a := i) (Finset.mem_univ i)
  have hfull : (∑ j : Fin 7, (c i * c j) • X j) = 0 := by
    calc
      (∑ j : Fin 7, (c i * c j) • X j) = c i • (∑ j : Fin 7, c j • X j) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [smul_smul]
      _ = 0 := by rw [hrel, smul_zero]
  have hsumzero : (c i * c i) • X i +
      (∑ j ∈ Finset.univ.erase i, (c i * c j) • X j) = 0 := by
    simpa [hfull] using hsplit
  have hneg : (∑ j ∈ Finset.univ.erase i, (c i * c j) • X j) =
      -((c i * c i) • X i) := by
    have h' : (∑ j ∈ Finset.univ.erase i, (c i * c j) • X j) +
        (c i * c i) • X i = 0 := by
      rw [add_comm]; exact hsumzero
    exact eq_neg_of_add_eq_zero_left h'
  rw [hneg, ← neg_smul]
  congr 1
  ring



/-- Support (nonzero edge coordinates) of an edge vector. -/
def supp (a : EdgeSpace 7) : Finset (ChordIndex 7) :=
  Finset.univ.filter (fun e => a e ≠ 0)

lemma mem_supp {a : EdgeSpace 7} {e : ChordIndex 7} : e ∈ supp a ↔ a e ≠ 0 := by
  simp [supp]

/-- All unordered edges whose endpoints lie in a vertex set `S`. -/
def completeEdgeSet (S : Finset (Fin 7)) : Finset (ChordIndex 7) :=
  Finset.univ.filter (fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S)

lemma mem_completeEdgeSet {S : Finset (Fin 7)} {e : ChordIndex 7} :
    e ∈ completeEdgeSet S ↔ e.val.1 ∈ S ∧ e.val.2 ∈ S := by
  simp [completeEdgeSet]

lemma relationStress_supp_eq_completeEdgeSet (c : Fin 7 → ℝ) :
    supp (relationStress c) = completeEdgeSet (Finset.univ.filter (fun i => c i ≠ 0)) := by
  ext e
  simp only [mem_supp, mem_completeEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [relationStress_apply]
  constructor
  · intro h
    have h1 : c e.val.1 ≠ 0 := left_ne_zero_of_mul h
    have h2 : c e.val.2 ≠ 0 := right_ne_zero_of_mul h
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact mul_ne_zero h1 h2

/-- Inclusion-minimal nonzero normal stress. -/
def MinimalSupport (X : Points 7) (a : EdgeSpace 7) : Prop :=
  NormalStress X a ∧ a ≠ 0 ∧
    ∀ b : EdgeSpace 7, NormalStress X b → b ≠ 0 → ¬ supp b ⊂ supp a

section SupportGraph

/-- Vertices joined to `i` by an edge with nonzero stress coefficient. -/
def nbrs (a : EdgeSpace 7) (i : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter (fun j => symCoeff a i j ≠ 0)

def deg (a : EdgeSpace 7) (i : Fin 7) : ℕ := (nbrs a i).card

lemma mem_nbrs {a : EdgeSpace 7} {i j : Fin 7} :
    j ∈ nbrs a i ↔ symCoeff a i j ≠ 0 := by
  simp [nbrs]

lemma ne_self_of_mem_nbrs {a : EdgeSpace 7} {i j : Fin 7} (h : j ∈ nbrs a i) : j ≠ i := by
  intro hji
  exact (mem_nbrs.mp h) (by simpa [hji] using (symCoeff_self a i))

lemma rowVec_eq_sum_nbrs (X : Points 7) (a : EdgeSpace 7) (i : Fin 7) :
    rowVec X a i = ∑ j ∈ nbrs a i, symCoeff a i j • X j := by
  unfold rowVec
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hzero : symCoeff a i j = 0 := by
    by_contra h
    exact hj (by simp [nbrs, h])
  simp [hzero]

lemma rowVec_eq_singleton (X : Points 7) (a : EdgeSpace 7) {i j : Fin 7}
    (h : nbrs a i = {j}) :
    rowVec X a i = symCoeff a i j • X j := by
  rw [rowVec_eq_sum_nbrs, h, Finset.sum_singleton]

lemma rowVec_eq_pair (X : Points 7) (a : EdgeSpace 7) {i j k : Fin 7}
    (hjk : j ≠ k) (h : nbrs a i = {j, k}) :
    rowVec X a i = symCoeff a i j • X j + symCoeff a i k • X k := by
  rw [rowVec_eq_sum_nbrs, h, Finset.sum_pair hjk]

/-- A degree-one vertex cannot occur for a normal stress under pair independence. -/
lemma not_deg_one {X : Points 7} (hconf : Configuration X) (hinner : InnerLower X)
    {a : EdgeSpace 7} (ha : NormalStress X a) {i : Fin 7}
    (hcard : deg a i = 1) : False := by
  classical
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  have hjmem : j ∈ nbrs a i := by simp [hj]
  have hji : j ≠ i := ne_self_of_mem_nbrs hjmem
  have hcoeff : symCoeff a i j ≠ 0 := mem_nbrs.mp hjmem
  have hrow : rowVec X a i = symCoeff a i j • X j := rowVec_eq_singleton X a hj
  have hpar := (normalStress_iff_rowParallel X a hconf.2).1 ha i
  obtain ⟨c, hc⟩ := hpar
  have hrel : (-c) • X i + symCoeff a i j • X j = 0 := by
    rw [neg_smul, ← hc, hrow]
    exact neg_add_cancel _
  let coeff : Fin 2 → ℝ := ![(-c), symCoeff a i j]
  have hsum : ∑ k : Fin 2, coeff k • ![X i, X j] k = 0 := by
    simpa [coeff, Fin.sum_univ_two] using hrel
  have hLI := pair_linearIndependent hconf hinner hji.symm
  have hzero := (Fintype.linearIndependent_iff.mp hLI) coeff hsum 1
  exact hcoeff (by simpa [coeff] using hzero)

/-- A degree-two vertex yields a nonzero linear relation among its three points. -/
lemma exists_relation_deg_two {X : Points 7} (hconf : Configuration X) (hinner : InnerLower X)
    {a : EdgeSpace 7} (ha : NormalStress X a) {i j k : Fin 7}
    (hjk : j ≠ k) (hcard : nbrs a i = {j, k}) :
    ∃ c : Fin 7 → ℝ, (∑ v : Fin 7, c v • X v = 0) ∧
      c i ≠ 0 ∧ c j ≠ 0 ∧ c k ≠ 0 ∧
      (∀ v, v ≠ i → v ≠ j → v ≠ k → c v = 0) := by
  classical
  have hjmem : j ∈ nbrs a i := by simp [hcard]
  have hkmem : k ∈ nbrs a i := by simp [hcard]
  have hij_ne : i ≠ j := (ne_self_of_mem_nbrs hjmem).symm
  have hik_ne : i ≠ k := (ne_self_of_mem_nbrs hkmem).symm
  have hcoeffj : symCoeff a i j ≠ 0 := mem_nbrs.mp hjmem
  have hcoeffk : symCoeff a i k ≠ 0 := mem_nbrs.mp hkmem
  have hrow := rowVec_eq_pair X a hjk hcard
  have hpar := (normalStress_iff_rowParallel X a hconf.2).1 ha i
  obtain ⟨lam, hlam⟩ := hpar
  -- relation coefficient on X i is -lam, on X j is coeffj, on X k is coeffk
  let c : Fin 7 → ℝ := fun v =>
    if v = i then -lam else if v = j then symCoeff a i j else if v = k then symCoeff a i k else 0
  have hci : c i = -lam := by simp [c]
  have hcj : c j = symCoeff a i j := by simp [c, hij_ne.symm]
  have hck : c k = symCoeff a i k := by simp [c, hik_ne.symm, hjk.symm]
  have hsum : ∑ v : Fin 7, c v • X v = 0 := by
    have hpair : (-lam) • X i + (symCoeff a i j • X j + symCoeff a i k • X k) = 0 := by
      have hsum' : symCoeff a i j • X j + symCoeff a i k • X k = lam • X i := by
        rw [← hrow, hlam]
      rw [hsum', neg_smul]
      exact neg_add_cancel _
    have hsum_sub : ∑ v : Fin 7, c v • X v = ∑ v ∈ ({i, j, k} : Finset (Fin 7)), c v • X v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      have hvi : v ≠ i := fun h => hv (Or.inl h)
      have hvj : v ≠ j := fun h => hv (Or.inr (Or.inl h))
      have hvk : v ≠ k := fun h => hv (Or.inr (Or.inr h))
      simp [c, hvi, hvj, hvk]
    rw [hsum_sub, Finset.sum_insert (by simp [hij_ne, hik_ne]),
      Finset.sum_insert (by simp [hjk]), Finset.sum_singleton, hci, hcj, hck]
    exact hpair
  refine ⟨c, hsum, ?_, ?_, ?_, ?_⟩
  · have hlam_ne : lam ≠ 0 := by
      intro hlam0
      have hXrel : symCoeff a i j • X j + symCoeff a i k • X k = 0 := by
        rw [← hrow, hlam, hlam0, zero_smul]
      have hLI := pair_linearIndependent hconf hinner hjk
      let coeff : Fin 2 → ℝ := ![symCoeff a i j, symCoeff a i k]
      have hsum2 : ∑ t : Fin 2, coeff t • ![X j, X k] t = 0 := by
        simpa [coeff, Fin.sum_univ_two] using hXrel
      have hzj := (Fintype.linearIndependent_iff.mp hLI) coeff hsum2 0
      exact hcoeffj (by simpa [coeff] using hzj)
    rw [hci]
    exact neg_ne_zero.mpr hlam_ne
  · rw [hcj]
    exact hcoeffj
  · rw [hck]
    exact hcoeffk
  · intro v hvi hvj hvk
    simp [c, hvi, hvj, hvk]

end SupportGraph
end SphereWork.M861
