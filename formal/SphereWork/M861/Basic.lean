import SphereTasks.Part8C
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

namespace Sphere.Proofs.M861

/-! Auxiliary definitions and lemmas for M861. -/

abbrev EE (n : ℕ) := EuclideanSpace ℝ (ChordIndex n)

noncomputable def toEE (n : ℕ) : EdgeSpace n ≃ₗ[ℝ] EE n :=
  (WithLp.linearEquiv 2 ℝ (ChordIndex n → ℝ)).symm

lemma inner_toEE (n : ℕ) (x y : EdgeSpace n) :
    inner ℝ (toEE n x) (toEE n y) = edgeScalar x y := by
  simp [toEE, edgeScalar, PiLp.inner_apply, mul_comm]

/-! Edge helpers. -/

def edgeOfNe (i j : Fin 7) (h : i ≠ j) : ChordIndex 7 :=
  if hij : i < j then ⟨(i, j), hij⟩ else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm h)⟩

lemma edgeOfNe_of_lt (i j : Fin 7) (h : i < j) : edgeOfNe i j (ne_of_lt h) = ⟨(i,j), h⟩ := by
  simp [edgeOfNe, h]

lemma edgeOfNe_symm (i j : Fin 7) (h : i ≠ j) : edgeOfNe i j h = edgeOfNe j i h.symm := by
  unfold edgeOfNe
  by_cases hij : i < j
  · have hji : ¬ j < i := not_lt_of_gt hij
    simp [hij, hji]
  · have hji : j < i := by omega
    simp [hij, hji]

def aSym (a : EdgeSpace 7) (i j : Fin 7) : ℝ :=
  if h : i = j then 0 else a (edgeOfNe i j h)

@[simp] lemma aSym_self (a : EdgeSpace 7) (i : Fin 7) : aSym a i i = 0 := by simp [aSym]
lemma aSym_symm (a : EdgeSpace 7) (i j : Fin 7) : aSym a i j = aSym a j i := by
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [aSym, h, h', edgeOfNe_symm i j h]

@[simp] lemma aSym_edge (a : EdgeSpace 7) (e : ChordIndex 7) :
    aSym a e.1.1 e.1.2 = a e := by
  have h : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  have he : edgeOfNe e.1.1 e.1.2 h = e := by
    apply Subtype.ext
    simp [edgeOfNe, e.2]
  simp [aSym, h, he]

lemma aSym_edge_symm (a : EdgeSpace 7) (e : ChordIndex 7) :
    aSym a e.1.2 e.1.1 = a e := by
  rw [aSym_symm, aSym_edge]

noncomputable def ordTo (x : ChordIndex 7 × Bool) : {p : Fin 7 × Fin 7 // p.1 ≠ p.2} :=
  if x.2 then ⟨(x.1.1.2, x.1.1.1), ne_of_gt x.1.2⟩
  else ⟨(x.1.1.1, x.1.1.2), ne_of_lt x.1.2⟩

noncomputable def ordInv (p : {p : Fin 7 × Fin 7 // p.1 ≠ p.2}) : ChordIndex 7 × Bool :=
  if h : p.1.1 < p.1.2 then (⟨(p.1.1, p.1.2), h⟩, false)
  else (⟨(p.1.2, p.1.1), lt_of_le_of_ne (le_of_not_gt h) (Ne.symm p.2)⟩, true)

lemma ord_left_inv (x : ChordIndex 7 × Bool) : ordInv (ordTo x) = x := by
  rcases x with ⟨⟨⟨i,j⟩, hij⟩, b⟩
  dsimp only at hij ⊢
  have hji : ¬ j < i := not_lt_of_gt hij
  cases b <;> simp [ordTo, ordInv, hij, hji]

lemma ord_right_inv (p : {p : Fin 7 × Fin 7 // p.1 ≠ p.2}) : ordTo (ordInv p) = p := by
  rcases p with ⟨⟨i,j⟩, hne⟩
  dsimp only at hne ⊢
  by_cases hij : i < j
  · have hji : ¬ j < i := not_lt_of_gt hij
    simp [ordTo, ordInv, hij, hji]
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm hne)
    simp [ordTo, ordInv, hij, hji]

noncomputable def orderedEquiv : (ChordIndex 7 × Bool) ≃ {p : Fin 7 × Fin 7 // p.1 ≠ p.2} where
  toFun := ordTo
  invFun := ordInv
  left_inv := ord_left_inv
  right_inv := ord_right_inv

@[simp] lemma orderedEquiv_false (e : ChordIndex 7) :
    orderedEquiv (e, false) = ⟨(e.1.1, e.1.2), ne_of_lt e.2⟩ := by
  simp [orderedEquiv, ordTo]

@[simp] lemma orderedEquiv_true (e : ChordIndex 7) :
    orderedEquiv (e, true) = ⟨(e.1.2, e.1.1), ne_of_gt e.2⟩ := by
  simp [orderedEquiv, ordTo]

lemma sum_aSym (a : EdgeSpace 7) (F : Fin 7 → Fin 7 → ℝ) :
    (∑ i, ∑ j, aSym a i j * F i j) =
      ∑ e : ChordIndex 7, a e * (F e.1.1 e.1.2 + F e.1.2 e.1.1) := by
  rw [← Fintype.sum_prod_type (fun p : Fin 7 × Fin 7 => aSym a p.1 p.2 * F p.1 p.2)]
  have hdiag : (∑ p : {p : Fin 7 × Fin 7 // ¬ p.1 ≠ p.2}, aSym a p.1.1 p.1.2 * F p.1.1 p.1.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hpp : p.1.1 = p.1.2 := not_not.mp p.2
    rw [← hpp, aSym_self, zero_mul]
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun p : Fin 7 × Fin 7 => p.1 ≠ p.2)
    (fun p : Fin 7 × Fin 7 => aSym a p.1 p.2 * F p.1 p.2)
  rw [← hsplit, hdiag, add_zero]
  rw [← Equiv.sum_comp orderedEquiv (fun p : {p : Fin 7 × Fin 7 // p.1 ≠ p.2} =>
      aSym a p.1.1 p.1.2 * F p.1.1 p.1.2)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, orderedEquiv_false, orderedEquiv_true]
  apply Finset.sum_congr rfl
  intro e he
  simp only [aSym_edge, aSym_symm]
  ring

/-! Stress space. -/

def Stress (X : Points 7) (a : EdgeSpace 7) : Prop :=
  ∀ v, Tangent X v → edgeScalar a (edgeVelocity X v) = 0

lemma stress_edgeScalar_eq_sum (X : Points 7) (a : EdgeSpace 7) (v : Points 7) :
    edgeScalar a (edgeVelocity X v) =
      ∑ i, ∑ j, aSym a i j * ⟪v i, X j⟫ := by
  rw [sum_aSym a (fun i j => ⟪v i, X j⟫)]
  unfold edgeScalar edgeVelocity edgeD
  apply Finset.sum_congr rfl
  intro e he
  rw [real_inner_comm (X e.1.1) (v e.1.2)]

lemma stress_iff_row (X : Points 7) (hfull : FullRank X) (a : EdgeSpace 7) :
    Stress X a ↔ ∀ i, ∃ lam : ℝ, ∑ j, aSym a i j • X j = lam • X i := by
  constructor
  · intro hs i
    let s : E := ∑ j, aSym a i j • X j
    have hs_mem : s ∈ (Submodule.span ℝ {X i})ᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      -- w is orthogonal to X i
      have hwXi : ⟪X i, w⟫ = 0 := by
        have := (Submodule.mem_orthogonal_singleton_iff_inner_right (u := X i) (v := w)).mp hw
        exact this
      let v : Points 7 := fun k => if k = i then w else 0
      have hv : Tangent X v := by
        intro k
        by_cases hk : k = i
        · subst hk
          simp [v, hwXi]
        · simp [v, hk]
      have hzero := hs v hv
      rw [stress_edgeScalar_eq_sum] at hzero
      -- only i row survives
      have hsum : (∑ k, ∑ j, aSym a k j * ⟪v k, X j⟫) =
          ∑ j, aSym a i j * ⟪w, X j⟫ := by
        rw [Finset.sum_eq_single i]
        · simp [v]
        · intro k hk hki
          simp [v, hki]
        · intro hi
          simp at hi
      rw [hsum] at hzero
      -- convert to inner w s = 0
      calc
        ⟪w, s⟫ = ∑ j, aSym a i j * ⟪w, X j⟫ := by
          simp only [s]
          rw [inner_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [inner_smul_right]
        _ = 0 := hzero
    have hsK : s ∈ Submodule.span ℝ {X i} := by
      have := Submodule.orthogonal_orthogonal (K := Submodule.span ℝ {X i}) (E := E)
      rwa [this] at hs_mem
    obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hsK
    exact ⟨lam, hlam.symm⟩
  · intro hrow v hv
    rw [stress_edgeScalar_eq_sum]
    have hinner : ∀ i, (∑ j, aSym a i j * ⟪v i, X j⟫) =
        ⟪v i, ∑ j, aSym a i j • X j⟫ := by
      intro i
      simp only [inner_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [inner_smul_right]
    simp_rw [hinner]
    choose lam hlam using hrow
    simp_rw [hlam]
    have : ∀ i, ⟪v i, lam i • X i⟫ = 0 := by
      intro i
      rw [inner_smul_right]
      have hvi := hv i
      rw [← real_inner_comm (v i) (X i), hvi, mul_zero]
    simp [this]

end Sphere.Proofs.M861
