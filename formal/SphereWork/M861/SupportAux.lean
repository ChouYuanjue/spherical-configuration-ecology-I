import SphereWork.M861.Geom

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

namespace Sphere.Proofs.M861

def supp (a : EdgeSpace 7) : Finset (ChordIndex 7) :=
  Finset.univ.filter (fun e => a e ≠ 0)

@[simp] lemma mem_supp (a : EdgeSpace 7) (e : ChordIndex 7) : e ∈ supp a ↔ a e ≠ 0 := by
  simp [supp]

def IsMinStress (X : Points 7) (a : EdgeSpace 7) : Prop :=
  Stress X a ∧ a ≠ 0 ∧ ∀ b, Stress X b → b ≠ 0 → supp b ⊆ supp a → supp b = supp a

def IsMinSupport (X : Points 7) (S : Finset (ChordIndex 7)) : Prop :=
  ∃ a, IsMinStress X a ∧ supp a = S

def nbrs (a : EdgeSpace 7) (i : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter (fun j => aSym a i j ≠ 0)

@[simp] lemma mem_nbrs (a : EdgeSpace 7) (i j : Fin 7) : j ∈ nbrs a i ↔ aSym a i j ≠ 0 := by
  simp [nbrs]

lemma mem_nbrs_symm (a : EdgeSpace 7) {i j : Fin 7} : j ∈ nbrs a i ↔ i ∈ nbrs a j := by
  simp [aSym_symm]

def deg (a : EdgeSpace 7) (i : Fin 7) : ℕ := (nbrs a i).card

lemma degree_one_false {X : Points 7} (hG : GoodConfig X) {a : EdgeSpace 7}
    (hs : Stress X a) {i : Fin 7} (hdeg : deg a i = 1) : False := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hdeg
  have hne : aSym a i j ≠ 0 := by
    have : j ∈ nbrs a i := by rw [hj]; simp
    exact (mem_nbrs a i j).mp this
  have hij : i ≠ j := by
    intro h; subst h; exact hne (aSym_self a i)
  have hrow := (stress_iff_row X (fullRank_of_goodConfig hG) a).mp hs i
  obtain ⟨lam, hlam⟩ := hrow
  have hsum : (∑ k, aSym a i k • X k) = aSym a i j • X j := by
    symm
    rw [Finset.sum_eq_single j]
    · intro k hk hkj
      have hknot : k ∉ nbrs a i := by rw [hj]; simp [hkj]
      have : aSym a i k = 0 := by simpa [mem_nbrs] using hknot
      simp [this]
    · intro hjmem; simp at hjmem
  rw [hsum] at hlam
  have hXj : X j = (lam / aSym a i j) • X i := by
    calc
      X j = (aSym a i j)⁻¹ • (aSym a i j • X j) := by
        rw [inv_smul_smul₀ hne]
      _ = (aSym a i j)⁻¹ • (lam • X i) := by rw [hlam]
      _ = ((aSym a i j)⁻¹ * lam) • X i := by rw [smul_smul]
      _ = (lam / aSym a i j) • X i := by rw [div_eq_inv_mul, mul_comm]
  let c : ℝ := lam / aSym a i j
  have hrel : (-c) • X i + (1 : ℝ) • X j = 0 := by
    rw [hXj]
    simp only [c, one_smul]
    rw [← add_smul]
    ring_nf
    simp
  have hp := (LinearIndependent.pair_iff.mp (pair_linearIndependent hG hij)) (-c) 1 hrel
  exact one_ne_zero hp.2

def CoplanarTriple (X : Points 7) (i j k : Fin 7) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ¬ LinearIndependent ℝ ![X i, X j, X k]

lemma degree_two_coplanar {X : Points 7} (hG : GoodConfig X) {a : EdgeSpace 7}
    (hs : Stress X a) {i j k : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij_ne : aSym a i j ≠ 0) (hik_ne : aSym a i k ≠ 0)
    (honly : ∀ l, l ≠ j → l ≠ k → aSym a i l = 0) :
    CoplanarTriple X i j k := by
  refine ⟨hij, hik, hjk, ?_⟩
  have hrow := (stress_iff_row X (fullRank_of_goodConfig hG) a).mp hs i
  obtain ⟨lam, hlam⟩ := hrow
  have hsum : (∑ l, aSym a i l • X l) =
      aSym a i j • X j + aSym a i k • X k := by
    symm
    rw [← Finset.sum_subset (s₁ := ({j, k} : Finset (Fin 7))) (s₂ := Finset.univ)
      (Finset.subset_univ _)]
    · rw [Finset.sum_pair hjk]
    · intro l hl hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
      push_neg at hnot
      simp [honly l hnot.1 hnot.2]
  rw [hsum] at hlam
  let c : Fin 3 → ℝ := fun t => if t = 0 then lam else if t = 1 then -aSym a i j else -aSym a i k
  have hc0 : c 0 = lam := by simp [c]
  have hc1 : c 1 = -aSym a i j := by simp [c]
  have hc2 : c 2 = -aSym a i k := by simp [c]
  have hrel : ∑ t : Fin 3, c t • ![X i, X j, X k] t = 0 := by
    rw [show (∑ t : Fin 3, c t • ![X i, X j, X k] t) =
        c 0 • X i + c 1 • X j + c 2 • X k by simp [Fin.sum_univ_succ, add_assoc]]
    rw [hc0, hc1, hc2, neg_smul, neg_smul]
    have h' : lam • X i - aSym a i j • X j - aSym a i k • X k = 0 := by
      rw [← hlam]; abel
    simpa [sub_eq_add_neg, add_assoc] using h'
  intro hli
  have hzero := (Fintype.linearIndependent_iff.mp hli) c hrel 1
  rw [hc1] at hzero
  exact hij_ne (neg_eq_zero.mp hzero)

lemma fullRank_of_goodConfig' {X : Points 7} (hG : GoodConfig X) : FullRank X :=
  fullRank_of_goodConfig hG

/-! Rank-one stresses from linear relations. -/

def relStress (z : Fin 7 → ℝ) : EdgeSpace 7 :=
  fun e => z e.1.1 * z e.1.2

lemma aSym_relStress (z : Fin 7 → ℝ) (i j : Fin 7) :
    aSym (relStress z) i j = if i = j then 0 else z i * z j := by
  by_cases h : i = j
  · subst h; simp [aSym]
  · have hij : i ≠ j := h
    simp only [aSym, h, ↓reduceIte]
    unfold edgeOfNe relStress
    by_cases hlt : i < j
    · simp [hlt]
    · simp [hlt, mul_comm]

lemma relStress_stress {X : Points 7} (hG : GoodConfig X) {z : Fin 7 → ℝ}
    (hz : ∑ i, z i • X i = 0) : Stress X (relStress z) := by
  rw [stress_iff_row X (fullRank_of_goodConfig hG)]
  intro i
  refine ⟨-(z i * z i), ?_⟩
  have hterm : ∀ j : Fin 7, aSym (relStress z) i j • X j =
      z i • (z j • X j) - (if j = i then (z i * z i) • X i else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [aSym_relStress, ↓reduceIte, zero_smul]
      rw [smul_smul, sub_self]
    · have hij : i ≠ j := Ne.symm hji
      simp only [aSym_relStress, hji, hij, ↓reduceIte, zero_smul, sub_zero]
      rw [smul_smul]
  calc
    (∑ j, aSym (relStress z) i j • X j) =
        ∑ j, (z i • (z j • X j) - (if j = i then (z i * z i) • X i else 0)) := by
      exact Finset.sum_congr rfl (fun j hj => hterm j)
    _ = (∑ j, z i • (z j • X j)) - (∑ j, if j = i then (z i * z i) • X i else 0) := by
      rw [Finset.sum_sub_distrib]
    _ = z i • (∑ j, z j • X j) - (z i * z i) • X i := by
      rw [Finset.smul_sum]
      congr 1
      rw [Finset.sum_ite_eq']
      simp
    _ = (-(z i * z i)) • X i := by
      rw [hz, smul_zero, zero_sub, neg_smul]

lemma relStress_ne_zero {z : Fin 7 → ℝ} {i j : Fin 7} (hij : i ≠ j)
    (hi : z i ≠ 0) (hj : z j ≠ 0) : relStress z ≠ 0 := by
  have hval : relStress z (edgeOfNe i j hij) ≠ 0 := by
    unfold relStress edgeOfNe
    by_cases hlt : i < j <;> simp [hlt, hi, hj]
  intro h
  apply hval
  rw [h]
  rfl

end Sphere.Proofs.M861
